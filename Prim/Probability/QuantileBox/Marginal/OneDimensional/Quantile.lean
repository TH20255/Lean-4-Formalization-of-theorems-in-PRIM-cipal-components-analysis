import Prim.Probability.QuantileBox.Marginal.OneDimensional.CDF
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.OrderIso

/-!
Generalized-inverse quantile candidates for the one-dimensional CDF boundary.

This leaf fixes the canonical cutoff value
`sInf {x | alpha <= cdf nu x}` and the reflected upper-tail analogue.  The
substantive real-line theorem that these candidates satisfy the requested CDF
inequality is intentionally exposed as an explicit witness/attainment boundary:
future upstream work can prove that boundary from right-continuity and endpoint
conditions without changing the downstream quantile handoff API.
-/

namespace Prim.Probability

open MeasureTheory

/-- Lower-tail CDF cutoff set used by the generalized-inverse candidate. -/
def lowerCDFQuantileCutoffSet (nu : Measure Real) (alpha : Real) : Set Real :=
  {cutoff | DistributionLowerCDFCutoffAssumption nu alpha cutoff}

/-- Canonical lower-tail generalized-inverse CDF cutoff candidate. -/
noncomputable def lowerCDFQuantileCutoff (nu : Measure Real) (alpha : Real) : Real :=
  sInf (lowerCDFQuantileCutoffSet nu alpha)

/--
Attainment boundary for the lower-tail generalized-inverse candidate.

This is the exact remaining theorem below the CDF layer: the candidate selected
by `sInf` must itself satisfy the lower CDF cutoff inequality.
-/
def DistributionLowerCDFQuantileAttained (nu : Measure Real) (alpha : Real) : Prop :=
  DistributionLowerCDFCutoffAssumption nu alpha (lowerCDFQuantileCutoff nu alpha)

/--
Packaged lower-tail quantile witness: a cutoff equal to the canonical
generalized-inverse candidate and satisfying the lower CDF cutoff inequality.
-/
structure DistributionLowerCDFQuantileWitness (nu : Measure Real) (alpha : Real) where
  cutoff : Real
  cutoff_eq : cutoff = lowerCDFQuantileCutoff nu alpha
  cutoff_cdf : DistributionLowerCDFCutoffAssumption nu alpha cutoff

/-- Reflected lower-tail CDF cutoff set used by the upper-tail quantile candidate. -/
def upperCDFQuantileReflectedCutoffSet (nu : Measure Real) (alpha : Real) : Set Real :=
  lowerCDFQuantileCutoffSet (Measure.map Neg.neg nu) alpha

/--
Upper-tail cutoff set induced by the reflected lower-tail CDF cutoff set.

The upper cutoff itself is the negative of a lower-tail quantile for the
reflected law.  This keeps the canonical candidate finite-valued on the real
line instead of taking `sInf` of a lower-closed upper-tail cutoff set.
-/
def upperCDFQuantileCutoffSet (nu : Measure Real) (alpha : Real) : Set Real :=
  {cutoff | -cutoff ∈ upperCDFQuantileReflectedCutoffSet nu alpha}

/-- Canonical upper-tail cutoff candidate: the negative reflected lower quantile. -/
noncomputable def upperCDFQuantileCutoff (nu : Measure Real) (alpha : Real) : Real :=
  - lowerCDFQuantileCutoff (Measure.map Neg.neg nu) alpha

/--
One-dimensional upper-tail CDF quantile scaling target.

For a reference law `nu`, this states that the canonical upper CDF quantile of
the scaled law `x |-> scale * x` is `scale * radius`.
-/
def DistributionUpperCDFQuantileScaleNormalization
    (nu : Measure Real) (alpha radius scale : Real) : Prop :=
  upperCDFQuantileCutoff (Measure.map (fun x : Real => scale * x) nu) alpha =
    scale * radius

/--
One-dimensional lower-tail CDF quantile scaling target.

This is the lower-tail sibling of
`DistributionUpperCDFQuantileScaleNormalization`: the lower CDF quantile of the
scaled law is the negative principal radius at that scale.
-/
def DistributionLowerCDFQuantileScaleNormalization
    (nu : Measure Real) (alpha radius scale : Real) : Prop :=
  lowerCDFQuantileCutoff (Measure.map (fun x : Real => scale * x) nu) alpha =
    -(scale * radius)

/--
Upper-tail scaled-law quantile theorem target for every nonnegative real scale.

This is the one-dimensional theorem shape needed by the principal-coordinate
handoff: once a reference law has upper quantile radius `radius`, every
nonnegative scaling of that law has upper quantile `scale * radius`.
-/
def DistributionUpperCDFQuantileScalesFromRadius
    (nu : Measure Real) (alpha radius : Real) : Prop :=
  forall scale : Real, 0 <= scale ->
    DistributionUpperCDFQuantileScaleNormalization nu alpha radius scale

/--
Lower-tail scaled-law quantile theorem target for every nonnegative real scale.

This is the lower-tail sibling of
`DistributionUpperCDFQuantileScalesFromRadius`: the canonical lower quantile of
the scaled law is `-(scale * radius)`.
-/
def DistributionLowerCDFQuantileScalesFromRadius
    (nu : Measure Real) (alpha radius : Real) : Prop :=
  forall scale : Real, 0 <= scale ->
    DistributionLowerCDFQuantileScaleNormalization nu alpha radius scale

/--
Two-sided scaled-law quantile theorem target for a one-dimensional reference
law.

This packages the exact remaining one-dimensional CDF scaling theorem below the
current quantile/source handoff.  Future upstream work should prove this from
the CDF generalized inverse and nonnegative real scaling, or keep it as the
explicit paper-level quantile input.
-/
structure DistributionCDFQuantileScaleSource
    (nu : Measure Real) (alpha radius : Real) where
  upper_scales : DistributionUpperCDFQuantileScalesFromRadius nu alpha radius
  lower_scales : DistributionLowerCDFQuantileScalesFromRadius nu alpha radius

namespace DistributionCDFQuantileScaleSource

variable {nu : Measure Real} {alpha radius scale : Real}

/-- Forget the two-sided source to the upper scaled-law normalization. -/
theorem upperScale (S : DistributionCDFQuantileScaleSource nu alpha radius)
    (hscale : 0 <= scale) :
    DistributionUpperCDFQuantileScaleNormalization nu alpha radius scale :=
  S.upper_scales scale hscale

/-- Forget the two-sided source to the lower scaled-law normalization. -/
theorem lowerScale (S : DistributionCDFQuantileScaleSource nu alpha radius)
    (hscale : 0 <= scale) :
    DistributionLowerCDFQuantileScaleNormalization nu alpha radius scale :=
  S.lower_scales scale hscale

end DistributionCDFQuantileScaleSource

/--
Positive multiplication commutes with `sInf` on nonempty, lower-bounded real
sets.

This is the order-theoretic part of scaled-law quantile normalization.  The
matching probabilistic part is `cdf_map_mul_left_of_pos`, which identifies the
scaled CDF cutoff set for probability laws and positive scales.
-/
theorem sInf_image_mul_left_of_pos
    {s : Set Real} {scale : Real}
    (hscale : 0 < scale) (hne : s.Nonempty) (hbdd : BddBelow s) :
    sInf ((fun x : Real => scale * x) '' s) = scale * sInf s := by
  simpa using ((OrderIso.mulLeft₀ scale hscale).map_csInf' hne hbdd).symm

/--
Lower-tail cutoff-set scaling target for a positive scaled law.

For positive `scale`, this is the CDF-set part of the theorem
`lowerCDFQuantileCutoff (map (scale * ·) nu) = scale *
lowerCDFQuantileCutoff nu`.  Once this set equality is known, the `sInf`
algebra is handled by `lowerCDFQuantileCutoff_eq_smul_of_cutoffSetScales`.
-/
def DistributionLowerCDFQuantileCutoffSetScales
    (nu : Measure Real) (alpha scale : Real) : Prop :=
  lowerCDFQuantileCutoffSet (Measure.map (fun x : Real => scale * x) nu) alpha =
    (fun x : Real => scale * x) '' lowerCDFQuantileCutoffSet nu alpha

/--
Reflected upper-tail cutoff-set scaling target for a positive scaled law.

The upper quantile is defined through the lower quantile of the reflected law,
so this records the needed set equality directly at the reflected cutoff-set
level.
-/
def DistributionUpperCDFQuantileReflectedCutoffSetScales
    (nu : Measure Real) (alpha scale : Real) : Prop :=
  upperCDFQuantileReflectedCutoffSet
      (Measure.map (fun x : Real => scale * x) nu) alpha =
    (fun x : Real => scale * x) '' upperCDFQuantileReflectedCutoffSet nu alpha

/--
CDF of a positive scalar image law.

For `0 < scale`, the lower ray `{x | scale * x <= y}` is exactly
`Iic (y / scale)`, so the CDF of the image law is the original CDF evaluated at
`y / scale`.
-/
theorem cdf_map_mul_left_of_pos
    {nu : Measure Real} [IsProbabilityMeasure nu]
    {scale y : Real} (hscale : 0 < scale) :
    ProbabilityTheory.cdf (Measure.map (fun x : Real => scale * x) nu) y =
      ProbabilityTheory.cdf nu (y / scale) := by
  have hmeas : Measurable (fun x : Real => scale * x) :=
    measurable_const.mul measurable_id
  haveI : IsProbabilityMeasure (Measure.map (fun x : Real => scale * x) nu) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
  rw [map_measureReal_apply]
  · congr 1
    ext x
    simp [Set.mem_preimage, le_div_iff₀ hscale, mul_comm]
  · exact hmeas
  · exact measurableSet_Iic

namespace DistributionLowerCDFQuantileCutoffSetScales

variable {nu : Measure Real} [IsProbabilityMeasure nu] {alpha scale : Real}

/-- Lower cutoff-set scaling for positive scalar images of probability laws. -/
theorem of_probabilityMeasure (hscale : 0 < scale) :
    DistributionLowerCDFQuantileCutoffSetScales nu alpha scale := by
  unfold DistributionLowerCDFQuantileCutoffSetScales lowerCDFQuantileCutoffSet
    DistributionLowerCDFCutoffAssumption
  ext y
  constructor
  · intro hy
    refine ⟨y / scale, ?_, ?_⟩
    · simpa [cdf_map_mul_left_of_pos (nu := nu) (scale := scale) (y := y)
        hscale] using hy
    · field_simp [hscale.ne']
  · rintro ⟨x, hx, rfl⟩
    simpa [cdf_map_mul_left_of_pos (nu := nu) (scale := scale) (y := scale * x)
      hscale, hscale.ne'] using hx

end DistributionLowerCDFQuantileCutoffSetScales

/-- Reflection commutes with positive scalar image laws on the real line. -/
theorem map_neg_map_mul_left_eq_map_mul_left_map_neg
    (nu : Measure Real) (scale : Real) :
    Measure.map Neg.neg (Measure.map (fun x : Real => scale * x) nu) =
      Measure.map (fun x : Real => scale * x) (Measure.map Neg.neg nu) := by
  rw [Measure.map_map, Measure.map_map]
  · congr 1
    funext x
    simp [mul_neg]
  · exact measurable_const.mul measurable_id
  · exact measurable_neg
  · exact measurable_neg
  · exact measurable_const.mul measurable_id

namespace DistributionUpperCDFQuantileReflectedCutoffSetScales

variable {nu : Measure Real} [IsProbabilityMeasure nu] {alpha scale : Real}

/-- Reflected upper cutoff-set scaling for positive scalar images of probability laws. -/
theorem of_probabilityMeasure (hscale : 0 < scale) :
    DistributionUpperCDFQuantileReflectedCutoffSetScales nu alpha scale := by
  unfold DistributionUpperCDFQuantileReflectedCutoffSetScales
    upperCDFQuantileReflectedCutoffSet
  rw [map_neg_map_mul_left_eq_map_mul_left_map_neg]
  haveI : IsProbabilityMeasure (Measure.map Neg.neg nu) :=
    Measure.isProbabilityMeasure_map measurable_neg.aemeasurable
  exact DistributionLowerCDFQuantileCutoffSetScales.of_probabilityMeasure
    (nu := Measure.map Neg.neg nu) (alpha := alpha) hscale

end DistributionUpperCDFQuantileReflectedCutoffSetScales

/-- Nonemptiness of the lower CDF quantile cutoff set at levels below `1`. -/
theorem lowerCDFQuantileCutoffSet_nonempty_of_lt_one
    {nu : Measure Real} {alpha : Real} (hlt : alpha < 1) :
    (lowerCDFQuantileCutoffSet nu alpha).Nonempty := by
  simpa [lowerCDFQuantileCutoffSet] using
    (DistributionLowerCDFCutoffAssumption.exists_of_lt_one (nu := nu) hlt)

/--
Lower boundedness of the lower CDF quantile cutoff set at positive levels.

The CDF tends to `0` at `-infty`; hence for `0 < alpha`, some point has CDF
strictly below `alpha`, and monotonicity makes it a lower bound for the cutoff
set.
-/
theorem lowerCDFQuantileCutoffSet_bddBelow_of_pos
    {nu : Measure Real} {alpha : Real} (hpos : 0 < alpha) :
    BddBelow (lowerCDFQuantileCutoffSet nu alpha) := by
  have hT := ProbabilityTheory.tendsto_cdf_atBot nu
  have hEv : ∀ᶠ cutoff in Filter.atBot,
      ProbabilityTheory.cdf nu cutoff < alpha := by
    exact hT.eventually (isOpen_Iio.mem_nhds hpos)
  rcases hEv.exists with ⟨lowerBound, hlt⟩
  refine ⟨lowerBound, ?_⟩
  intro x hx
  by_contra hxge
  have hxlt : x < lowerBound := lt_of_not_ge hxge
  unfold lowerCDFQuantileCutoffSet DistributionLowerCDFCutoffAssumption at hx
  have hcdf_lt : ProbabilityTheory.cdf nu x < alpha :=
    lt_of_le_of_lt (ProbabilityTheory.monotone_cdf nu hxlt.le) hlt
  exact (not_lt_of_ge hx) hcdf_lt

/-- A point whose CDF reaches `alpha` bounds the canonical lower cutoff above. -/
theorem lowerCDFQuantileCutoff_le_of_cdf
    {nu : Measure Real} {alpha x : Real}
    (hpos : 0 < alpha)
    (hx : alpha <= ProbabilityTheory.cdf nu x) :
    lowerCDFQuantileCutoff nu alpha <= x := by
  apply csInf_le (lowerCDFQuantileCutoffSet_bddBelow_of_pos hpos)
  exact hx

/--
The strict lower tail below the canonical lower CDF cutoff has mass at most
the requested level.  Using the open tail is essential when the law has an
atom at the cutoff.
-/
theorem measure_Iio_lowerCDFQuantileCutoff_le
    (nu : Measure Real) [IsProbabilityMeasure nu]
    {alpha : Real} (hpos : 0 < alpha) :
    nu (Set.Iio (lowerCDFQuantileCutoff nu alpha)) <= ENNReal.ofReal alpha := by
  let q := lowerCDFQuantileCutoff nu alpha
  let f : Nat -> Real := fun n => q - 1 / ((n : Real) + 1)
  have hf_lt (n : Nat) : f n < q := by
    dsimp [f]
    exact sub_lt_self q (by positivity)
  have hf_mono : Monotone f := by
    intro m n hmn
    dsimp [f]
    gcongr
  have hf_lim : Filter.Tendsto f Filter.atTop (nhds q) := by
    simpa [f] using
      (tendsto_const_nhds.sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := Real)))
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto hf_lt hf_lim,
    hf_mono.Iic.measure_iUnion]
  refine iSup_le fun n => ?_
  rw [← ProbabilityTheory.ofReal_cdf nu (f n)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_lt
  by_contra hnot
  have hlevel : alpha <= ProbabilityTheory.cdf nu (f n) := le_of_not_gt hnot
  exact (not_le_of_gt (hf_lt n)) (lowerCDFQuantileCutoff_le_of_cdf hpos hlevel)

/--
The strict upper tail above the canonical reflected upper CDF cutoff has mass
at most the requested level.
-/
theorem measure_Ioi_upperCDFQuantileCutoff_le
    (nu : Measure Real) [IsProbabilityMeasure nu]
    {alpha : Real} (hpos : 0 < alpha) :
    nu (Set.Ioi (upperCDFQuantileCutoff nu alpha)) <= ENNReal.ofReal alpha := by
  let reflected := Measure.map Neg.neg nu
  letI : IsProbabilityMeasure reflected :=
    Measure.isProbabilityMeasure_map measurable_neg.aemeasurable
  have h := measure_Iio_lowerCDFQuantileCutoff_le reflected hpos
  rw [Measure.map_apply measurable_neg measurableSet_Iio] at h
  have hpre :
      Neg.neg ⁻¹' Set.Iio (lowerCDFQuantileCutoff reflected alpha) =
        Set.Ioi (-lowerCDFQuantileCutoff reflected alpha) := by
    ext x
    simp
  rw [hpre] at h
  simpa [reflected, upperCDFQuantileCutoff] using h

/-- A reflection-invariant probability law places at least half its mass at or below zero. -/
theorem half_le_cdf_zero_of_negInvariant
    (nu : Measure Real) [IsProbabilityMeasure nu]
    (hneg : Measure.map Neg.neg nu = nu) :
    (1 / 2 : Real) <= ProbabilityTheory.cdf nu 0 := by
  have hmap := Measure.map_apply (μ := nu) measurable_neg
    (measurableSet_Ici : MeasurableSet (Set.Ici (0 : Real)))
  have hpre : Neg.neg ⁻¹' Set.Ici (0 : Real) = Set.Iic 0 := by
    ext x
    simp
  rw [hneg, hpre] at hmap
  have hreal : nu.real (Set.Ici (0 : Real)) = nu.real (Set.Iic 0) := by
    simpa [Measure.real] using congrArg ENNReal.toReal hmap
  have hunion := measureReal_union_le (μ := nu) (Set.Iic (0 : Real)) (Set.Ici 0)
  rw [Set.Iic_union_Ici, probReal_univ, hreal] at hunion
  rw [ProbabilityTheory.cdf_eq_real]
  linarith

/-- The canonical upper cutoff of a symmetric law is nonnegative at central levels. -/
theorem upperCDFQuantileCutoff_nonneg_of_negInvariant
    (nu : Measure Real) [IsProbabilityMeasure nu]
    {alpha : Real} (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (hneg : Measure.map Neg.neg nu = nu) :
    0 <= upperCDFQuantileCutoff nu alpha := by
  rw [upperCDFQuantileCutoff, hneg, neg_nonneg]
  apply lowerCDFQuantileCutoff_le_of_cdf hpos
  exact hhalf.trans (half_le_cdf_zero_of_negInvariant nu hneg)

/-- Nonemptiness of the reflected upper CDF quantile cutoff set below `1`. -/
theorem upperCDFQuantileReflectedCutoffSet_nonempty_of_lt_one
    {nu : Measure Real} {alpha : Real} (hlt : alpha < 1) :
    (upperCDFQuantileReflectedCutoffSet nu alpha).Nonempty := by
  simpa [upperCDFQuantileReflectedCutoffSet] using
    lowerCDFQuantileCutoffSet_nonempty_of_lt_one
      (nu := Measure.map Neg.neg nu) hlt

/-- Lower boundedness of the reflected upper CDF quantile cutoff set. -/
theorem upperCDFQuantileReflectedCutoffSet_bddBelow_of_pos
    {nu : Measure Real} {alpha : Real} (hpos : 0 < alpha) :
    BddBelow (upperCDFQuantileReflectedCutoffSet nu alpha) := by
  simpa [upperCDFQuantileReflectedCutoffSet] using
    lowerCDFQuantileCutoffSet_bddBelow_of_pos
      (nu := Measure.map Neg.neg nu) hpos

/-- CDF of the law collapsed to zero. -/
theorem cdf_map_zero_eq_indicator
    {nu : Measure Real} [IsProbabilityMeasure nu] (y : Real) :
    ProbabilityTheory.cdf (Measure.map (fun _ : Real => (0 : Real)) nu) y =
      if 0 <= y then 1 else 0 := by
  have hmeas : Measurable (fun _ : Real => (0 : Real)) := measurable_const
  haveI : IsProbabilityMeasure (Measure.map (fun _ : Real => (0 : Real)) nu) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  rw [ProbabilityTheory.cdf_eq_real]
  rw [map_measureReal_apply]
  · by_cases hy : 0 <= y
    · have hpre :
        (fun _ : Real => (0 : Real)) ⁻¹' Set.Iic y = Set.univ := by
        ext x
        simp [hy]
      simp [hpre, hy]
    · have hpre :
        (fun _ : Real => (0 : Real)) ⁻¹' Set.Iic y = (∅ : Set Real) := by
        ext x
        simp [Set.mem_Iic, hy]
      simp [hpre, hy]
  · exact hmeas
  · exact measurableSet_Iic

/-- Lower CDF quantile cutoff set of the zero-scale law. -/
theorem lowerCDFQuantileCutoffSet_zeroScale_eq_Ici
    {nu : Measure Real} [IsProbabilityMeasure nu]
    {alpha : Real} (hpos : 0 < alpha) (hle : alpha <= 1) :
    lowerCDFQuantileCutoffSet
        (Measure.map (fun _ : Real => (0 : Real)) nu) alpha =
      Set.Ici 0 := by
  unfold lowerCDFQuantileCutoffSet DistributionLowerCDFCutoffAssumption
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_Ici]
  rw [cdf_map_zero_eq_indicator (nu := nu) y]
  by_cases hy : 0 <= y
  · simp [hy, hle]
  · have hnot : ¬ alpha <= 0 := not_le.mpr hpos
    simp [hy, hnot]

/-- Lower CDF quantile cutoff of the zero-scale law. -/
theorem lowerCDFQuantileCutoff_zeroScale
    {nu : Measure Real} [IsProbabilityMeasure nu]
    {alpha : Real} (hpos : 0 < alpha) (hle : alpha <= 1) :
    lowerCDFQuantileCutoff
        (Measure.map (fun _ : Real => (0 : Real)) nu) alpha = 0 := by
  unfold lowerCDFQuantileCutoff
  rw [lowerCDFQuantileCutoffSet_zeroScale_eq_Ici (nu := nu) hpos hle]
  exact csInf_Ici

/-- Upper CDF quantile cutoff of the zero-scale law. -/
theorem upperCDFQuantileCutoff_zeroScale
    {nu : Measure Real} [IsProbabilityMeasure nu]
    {alpha : Real} (hpos : 0 < alpha) (hle : alpha <= 1) :
    upperCDFQuantileCutoff
        (Measure.map (fun _ : Real => (0 : Real)) nu) alpha = 0 := by
  unfold upperCDFQuantileCutoff
  have hmap :
      Measure.map Neg.neg (Measure.map (fun _ : Real => (0 : Real)) nu) =
        Measure.map (fun _ : Real => (0 : Real)) (Measure.map Neg.neg nu) := by
    rw [Measure.map_map measurable_const measurable_neg]
    rw [Measure.map_map measurable_neg measurable_const]
    exact congrArg (fun f : Real -> Real => Measure.map f nu)
      (funext (by intro x; simp))
  rw [hmap]
  haveI : IsProbabilityMeasure (Measure.map Neg.neg nu) :=
    Measure.isProbabilityMeasure_map measurable_neg.aemeasurable
  rw [lowerCDFQuantileCutoff_zeroScale
    (nu := Measure.map Neg.neg nu) hpos hle]
  ring

/--
Lower-tail quantile scaling from positive cutoff-set scaling plus the
order-theoretic `sInf` step.
-/
theorem lowerCDFQuantileCutoff_eq_smul_of_cutoffSetScales
    {nu : Measure Real} {alpha scale : Real}
    (hscale : 0 < scale)
    (hne : (lowerCDFQuantileCutoffSet nu alpha).Nonempty)
    (hbdd : BddBelow (lowerCDFQuantileCutoffSet nu alpha))
    (hset : DistributionLowerCDFQuantileCutoffSetScales nu alpha scale) :
    lowerCDFQuantileCutoff (Measure.map (fun x : Real => scale * x) nu) alpha =
      scale * lowerCDFQuantileCutoff nu alpha := by
  unfold lowerCDFQuantileCutoff
  rw [hset]
  exact sInf_image_mul_left_of_pos hscale hne hbdd

/--
Upper-tail quantile scaling from positive reflected cutoff-set scaling plus the
order-theoretic `sInf` step.
-/
theorem upperCDFQuantileCutoff_eq_smul_of_reflectedCutoffSetScales
    {nu : Measure Real} {alpha scale : Real}
    (hscale : 0 < scale)
    (hne : (upperCDFQuantileReflectedCutoffSet nu alpha).Nonempty)
    (hbdd : BddBelow (upperCDFQuantileReflectedCutoffSet nu alpha))
    (hset : DistributionUpperCDFQuantileReflectedCutoffSetScales nu alpha scale) :
    upperCDFQuantileCutoff (Measure.map (fun x : Real => scale * x) nu) alpha =
      scale * upperCDFQuantileCutoff nu alpha := by
  change
    -sInf (upperCDFQuantileReflectedCutoffSet
      (Measure.map (fun x : Real => scale * x) nu) alpha) =
      scale * -sInf (upperCDFQuantileReflectedCutoffSet nu alpha)
  rw [hset]
  rw [sInf_image_mul_left_of_pos hscale hne hbdd]
  ring

namespace DistributionLowerCDFQuantileScaleNormalization

variable {nu : Measure Real} {alpha radius scale : Real}

/--
Construct lower scaled-law quantile normalization from positive cutoff-set
scaling and the reference cutoff value.
-/
theorem of_cutoffSetScales
    (hscale : 0 < scale)
    (hne : (lowerCDFQuantileCutoffSet nu alpha).Nonempty)
    (hbdd : BddBelow (lowerCDFQuantileCutoffSet nu alpha))
    (hreference : lowerCDFQuantileCutoff nu alpha = -radius)
    (hset : DistributionLowerCDFQuantileCutoffSetScales nu alpha scale) :
    DistributionLowerCDFQuantileScaleNormalization nu alpha radius scale := by
  unfold DistributionLowerCDFQuantileScaleNormalization
  rw [lowerCDFQuantileCutoff_eq_smul_of_cutoffSetScales hscale hne hbdd hset]
  rw [hreference]
  ring

/-- Lower scaled-law quantile normalization at zero scale. -/
theorem zeroScale [IsProbabilityMeasure nu]
    {alpha radius : Real} (hpos : 0 < alpha) (hle : alpha <= 1) :
    DistributionLowerCDFQuantileScaleNormalization nu alpha radius 0 := by
  unfold DistributionLowerCDFQuantileScaleNormalization
  rw [show Measure.map (fun x : Real => (0 : Real) * x) nu =
      Measure.map (fun _ : Real => (0 : Real)) nu by simp]
  rw [lowerCDFQuantileCutoff_zeroScale (nu := nu) hpos hle]
  ring

end DistributionLowerCDFQuantileScaleNormalization

namespace DistributionUpperCDFQuantileScaleNormalization

variable {nu : Measure Real} {alpha radius scale : Real}

/--
Construct upper scaled-law quantile normalization from positive reflected
cutoff-set scaling and the reference cutoff value.
-/
theorem of_reflectedCutoffSetScales
    (hscale : 0 < scale)
    (hne : (upperCDFQuantileReflectedCutoffSet nu alpha).Nonempty)
    (hbdd : BddBelow (upperCDFQuantileReflectedCutoffSet nu alpha))
    (hreference : upperCDFQuantileCutoff nu alpha = radius)
    (hset : DistributionUpperCDFQuantileReflectedCutoffSetScales nu alpha scale) :
    DistributionUpperCDFQuantileScaleNormalization nu alpha radius scale := by
  unfold DistributionUpperCDFQuantileScaleNormalization
  rw [upperCDFQuantileCutoff_eq_smul_of_reflectedCutoffSetScales
    hscale hne hbdd hset]
  rw [hreference]

/-- Upper scaled-law quantile normalization at zero scale. -/
theorem zeroScale [IsProbabilityMeasure nu]
    {alpha radius : Real} (hpos : 0 < alpha) (hle : alpha <= 1) :
    DistributionUpperCDFQuantileScaleNormalization nu alpha radius 0 := by
  unfold DistributionUpperCDFQuantileScaleNormalization
  rw [show Measure.map (fun x : Real => (0 : Real) * x) nu =
      Measure.map (fun _ : Real => (0 : Real)) nu by simp]
  rw [upperCDFQuantileCutoff_zeroScale (nu := nu) hpos hle]
  ring

end DistributionUpperCDFQuantileScaleNormalization

/--
The remaining one-dimensional reference-radius datum for CDF quantile scaling.

For `0 < alpha < 1`, probability laws supply nonemptiness, lower boundedness,
zero-scale normalization, and positive-scale transport.  The substantive
paper-level input left at this layer is that the reference law has upper cutoff
`radius` and lower cutoff `-radius`.
-/
structure DistributionCDFQuantileReferenceRadiusSource
    (nu : Measure Real) (alpha radius : Real) where
  upper_reference : upperCDFQuantileCutoff nu alpha = radius
  lower_reference : lowerCDFQuantileCutoff nu alpha = -radius

/--
Cutoff-set-level source for the two-sided scaled-law CDF quantile theorem.

This lowers the old nonnegative-scale source by proving all positive scales
from cutoff-set transport and `sInf` algebra.  The zero-scale normalization is
kept explicit because the generalized-inverse cutoff of the collapsed law has
endpoint side conditions that are independent of the positive-scale order
isomorphism.
-/
structure DistributionCDFQuantileCutoffSetScaleSource
    (nu : Measure Real) (alpha radius : Real) where
  upper_reflected_nonempty :
    (upperCDFQuantileReflectedCutoffSet nu alpha).Nonempty
  upper_reflected_bddBelow :
    BddBelow (upperCDFQuantileReflectedCutoffSet nu alpha)
  lower_nonempty :
    (lowerCDFQuantileCutoffSet nu alpha).Nonempty
  lower_bddBelow :
    BddBelow (lowerCDFQuantileCutoffSet nu alpha)
  upper_reference : upperCDFQuantileCutoff nu alpha = radius
  lower_reference : lowerCDFQuantileCutoff nu alpha = -radius
  upper_zero : DistributionUpperCDFQuantileScaleNormalization nu alpha radius 0
  lower_zero : DistributionLowerCDFQuantileScaleNormalization nu alpha radius 0
  upper_positive_cutoffSet_scales :
    forall scale : Real, 0 < scale ->
      DistributionUpperCDFQuantileReflectedCutoffSetScales nu alpha scale
  lower_positive_cutoffSet_scales :
    forall scale : Real, 0 < scale ->
      DistributionLowerCDFQuantileCutoffSetScales nu alpha scale

namespace DistributionCDFQuantileCutoffSetScaleSource

variable {nu : Measure Real} {alpha radius : Real}

/--
Construct a cutoff-set scale source for a probability law.

The positive cutoff-set scaling fields are supplied by
`DistributionLowerCDFQuantileCutoffSetScales.of_probabilityMeasure` and
`DistributionUpperCDFQuantileReflectedCutoffSetScales.of_probabilityMeasure`;
the caller provides only the remaining endpoint/reference/boundedness data.
-/
def of_probabilityMeasure [IsProbabilityMeasure nu]
    (upper_reflected_nonempty :
      (upperCDFQuantileReflectedCutoffSet nu alpha).Nonempty)
    (upper_reflected_bddBelow :
      BddBelow (upperCDFQuantileReflectedCutoffSet nu alpha))
    (lower_nonempty :
      (lowerCDFQuantileCutoffSet nu alpha).Nonempty)
    (lower_bddBelow :
      BddBelow (lowerCDFQuantileCutoffSet nu alpha))
    (upper_reference : upperCDFQuantileCutoff nu alpha = radius)
    (lower_reference : lowerCDFQuantileCutoff nu alpha = -radius)
    (upper_zero : DistributionUpperCDFQuantileScaleNormalization nu alpha radius 0)
    (lower_zero : DistributionLowerCDFQuantileScaleNormalization nu alpha radius 0) :
    DistributionCDFQuantileCutoffSetScaleSource nu alpha radius where
  upper_reflected_nonempty := upper_reflected_nonempty
  upper_reflected_bddBelow := upper_reflected_bddBelow
  lower_nonempty := lower_nonempty
  lower_bddBelow := lower_bddBelow
  upper_reference := upper_reference
  lower_reference := lower_reference
  upper_zero := upper_zero
  lower_zero := lower_zero
  upper_positive_cutoffSet_scales := fun _ hscale =>
    DistributionUpperCDFQuantileReflectedCutoffSetScales.of_probabilityMeasure hscale
  lower_positive_cutoffSet_scales := fun _ hscale =>
    DistributionLowerCDFQuantileCutoffSetScales.of_probabilityMeasure hscale

/--
Construct the cutoff-set scale source from the minimal reference-radius source
at a level `0 < alpha < 1`.
-/
def ofReferenceRadiusSource [IsProbabilityMeasure nu]
    (hpos : 0 < alpha) (hlt : alpha < 1)
    (S : DistributionCDFQuantileReferenceRadiusSource nu alpha radius) :
    DistributionCDFQuantileCutoffSetScaleSource nu alpha radius :=
  of_probabilityMeasure
    (upperCDFQuantileReflectedCutoffSet_nonempty_of_lt_one (nu := nu) hlt)
    (upperCDFQuantileReflectedCutoffSet_bddBelow_of_pos (nu := nu) hpos)
    (lowerCDFQuantileCutoffSet_nonempty_of_lt_one (nu := nu) hlt)
    (lowerCDFQuantileCutoffSet_bddBelow_of_pos (nu := nu) hpos)
    S.upper_reference S.lower_reference
    (DistributionUpperCDFQuantileScaleNormalization.zeroScale
      (nu := nu) hpos (le_of_lt hlt))
    (DistributionLowerCDFQuantileScaleNormalization.zeroScale
      (nu := nu) hpos (le_of_lt hlt))

/-- Upper nonnegative-scale normalization from a cutoff-set scale source. -/
theorem upperScale
    (S : DistributionCDFQuantileCutoffSetScaleSource nu alpha radius)
    {scale : Real} (hscale : 0 <= scale) :
    DistributionUpperCDFQuantileScaleNormalization nu alpha radius scale := by
  by_cases hzero : scale = 0
  · simpa [hzero] using S.upper_zero
  · have hpos : 0 < scale := lt_of_le_of_ne hscale (Ne.symm hzero)
    exact DistributionUpperCDFQuantileScaleNormalization.of_reflectedCutoffSetScales
      hpos S.upper_reflected_nonempty S.upper_reflected_bddBelow S.upper_reference
      (S.upper_positive_cutoffSet_scales scale hpos)

/-- Lower nonnegative-scale normalization from a cutoff-set scale source. -/
theorem lowerScale
    (S : DistributionCDFQuantileCutoffSetScaleSource nu alpha radius)
    {scale : Real} (hscale : 0 <= scale) :
    DistributionLowerCDFQuantileScaleNormalization nu alpha radius scale := by
  by_cases hzero : scale = 0
  · simpa [hzero] using S.lower_zero
  · have hpos : 0 < scale := lt_of_le_of_ne hscale (Ne.symm hzero)
    exact DistributionLowerCDFQuantileScaleNormalization.of_cutoffSetScales
      hpos S.lower_nonempty S.lower_bddBelow S.lower_reference
      (S.lower_positive_cutoffSet_scales scale hpos)

/-- Forget a cutoff-set scale source to the older scaled-law source. -/
def toScaleSource
    (S : DistributionCDFQuantileCutoffSetScaleSource nu alpha radius) :
    DistributionCDFQuantileScaleSource nu alpha radius where
  upper_scales := fun _ hscale => S.upperScale hscale
  lower_scales := fun _ hscale => S.lowerScale hscale

end DistributionCDFQuantileCutoffSetScaleSource

namespace DistributionCDFQuantileReferenceRadiusSource

variable {nu : Measure Real} {alpha radius : Real}

/--
For a law invariant under `x ↦ -x`, the lower CDF quantile cutoff is the
negative of the upper CDF quantile cutoff.
-/
theorem lowerCDFQuantileCutoff_eq_neg_upperCDFQuantileCutoff_of_negInvariant
    (hneg : Measure.map Neg.neg nu = nu) :
    lowerCDFQuantileCutoff nu alpha = - upperCDFQuantileCutoff nu alpha := by
  rw [upperCDFQuantileCutoff]
  rw [hneg]
  ring

/--
For a law invariant under `x ↦ -x`, the upper CDF quantile cutoff is the
negative of the lower CDF quantile cutoff.
-/
theorem upperCDFQuantileCutoff_eq_neg_lowerCDFQuantileCutoff_of_negInvariant
    (hneg : Measure.map Neg.neg nu = nu) :
    upperCDFQuantileCutoff nu alpha = - lowerCDFQuantileCutoff nu alpha := by
  rw [upperCDFQuantileCutoff]
  rw [hneg]

/--
Build the two-sided reference-radius source from the upper reference cutoff
and symmetry of the reference law under `x ↦ -x`.
-/
def ofUpperReferenceAndNegInvariant
    (hneg : Measure.map Neg.neg nu = nu)
    (hupper : upperCDFQuantileCutoff nu alpha = radius) :
    DistributionCDFQuantileReferenceRadiusSource nu alpha radius where
  upper_reference := hupper
  lower_reference := by
    rw [upperCDFQuantileCutoff] at hupper
    rw [hneg] at hupper
    linarith

/--
Build the two-sided reference-radius source from the lower reference cutoff
and symmetry of the reference law under `x ↦ -x`.
-/
def ofLowerReferenceAndNegInvariant
    (hneg : Measure.map Neg.neg nu = nu)
    (hlower : lowerCDFQuantileCutoff nu alpha = -radius) :
    DistributionCDFQuantileReferenceRadiusSource nu alpha radius where
  lower_reference := hlower
  upper_reference := by
    rw [upperCDFQuantileCutoff]
    rw [hneg]
    linarith

/-- Convert the minimal reference-radius source to the older scale source. -/
def toScaleSource [IsProbabilityMeasure nu]
    (hpos : 0 < alpha) (hlt : alpha < 1)
    (S : DistributionCDFQuantileReferenceRadiusSource nu alpha radius) :
    DistributionCDFQuantileScaleSource nu alpha radius :=
  (DistributionCDFQuantileCutoffSetScaleSource.ofReferenceRadiusSource
    (nu := nu) hpos hlt S).toScaleSource

end DistributionCDFQuantileReferenceRadiusSource

/--
Attainment boundary for the reflected upper-tail generalized-inverse candidate.
-/
def DistributionUpperCDFQuantileAttained (nu : Measure Real) (alpha : Real) : Prop :=
  DistributionUpperCDFCutoffAssumption nu alpha (upperCDFQuantileCutoff nu alpha)

/--
Packaged upper-tail quantile witness: a cutoff equal to the canonical reflected
generalized-inverse candidate and satisfying the upper CDF cutoff inequality.
-/
structure DistributionUpperCDFQuantileWitness (nu : Measure Real) (alpha : Real) where
  cutoff : Real
  cutoff_eq : cutoff = upperCDFQuantileCutoff nu alpha
  cutoff_cdf : DistributionUpperCDFCutoffAssumption nu alpha cutoff

namespace DistributionLowerCDFQuantileAttained

variable {nu : Measure Real} {alpha : Real}

/--
Prove lower-tail quantile attainment from right-neighborhood approximation by
points that already satisfy the CDF cutoff inequality.

For the canonical `sInf` cutoff this is the analytic core: every point strictly
to the right of the candidate has a cutoff-set point below it, and the CDF is a
right-continuous Stieltjes function.
-/
theorem of_forall_gt_exists_lt
    (hnear : forall y : Real, lowerCDFQuantileCutoff nu alpha < y ->
      exists x : Real, lowerCDFQuantileCutoffSet nu alpha x ∧ x < y) :
    DistributionLowerCDFQuantileAttained nu alpha := by
  unfold DistributionLowerCDFQuantileAttained DistributionLowerCDFCutoffAssumption
  have hgt : forall y : Set.Ioi (lowerCDFQuantileCutoff nu alpha),
      alpha <= ProbabilityTheory.cdf nu y := by
    intro y
    rcases hnear y y.property with ⟨x, hx, hxy⟩
    unfold lowerCDFQuantileCutoffSet DistributionLowerCDFCutoffAssumption at hx
    exact le_trans hx (ProbabilityTheory.monotone_cdf nu hxy.le)
  have hinf :
      alpha <= ⨅ y : Set.Ioi (lowerCDFQuantileCutoff nu alpha), ProbabilityTheory.cdf nu y := by
    exact le_ciInf hgt
  have hEq :
      (⨅ y : Set.Ioi (lowerCDFQuantileCutoff nu alpha), ProbabilityTheory.cdf nu y) =
        ProbabilityTheory.cdf nu (lowerCDFQuantileCutoff nu alpha) := by
    exact StieltjesFunction.iInf_Ioi_eq
      (ProbabilityTheory.cdf nu) (lowerCDFQuantileCutoff nu alpha)
  simpa using hEq ▸ hinf

/--
If the lower-tail CDF cutoff set is nonempty, its `sInf` candidate satisfies the
CDF cutoff inequality.
-/
theorem of_cutoffSet_nonempty
    (hne : (lowerCDFQuantileCutoffSet nu alpha).Nonempty) :
    DistributionLowerCDFQuantileAttained nu alpha := by
  refine of_forall_gt_exists_lt ?_
  intro y hy
  have hy' : sInf (lowerCDFQuantileCutoffSet nu alpha) < y := by
    simpa [lowerCDFQuantileCutoff] using hy
  simpa using exists_lt_of_csInf_lt hne hy'

/--
Existential CDF cutoff form of lower-tail quantile attainment.

This is often the most convenient theorem statement: it asks only for some
real cutoff satisfying the CDF inequality, then selects the canonical
generalized-inverse cutoff.
-/
theorem of_exists_cdf_cutoff
    (h : exists cutoff : Real, DistributionLowerCDFCutoffAssumption nu alpha cutoff) :
    DistributionLowerCDFQuantileAttained nu alpha :=
  of_cutoffSet_nonempty h

/--
Endpoint constructor for lower-tail quantile attainment: levels below `1`
have a finite CDF cutoff, hence the canonical generalized-inverse cutoff
attains the CDF inequality.
-/
theorem of_lt_one (hα : alpha < 1) :
    DistributionLowerCDFQuantileAttained nu alpha :=
  of_exists_cdf_cutoff (DistributionLowerCDFCutoffAssumption.exists_of_lt_one hα)

end DistributionLowerCDFQuantileAttained

namespace DistributionUpperCDFQuantileAttained

variable {nu : Measure Real} {alpha : Real}

/--
An attained lower-tail quantile for the reflected law gives the attained
upper-tail quantile for the original law.
-/
theorem of_reflectedLower
    (h : DistributionLowerCDFQuantileAttained (Measure.map Neg.neg nu) alpha) :
    DistributionUpperCDFQuantileAttained nu alpha := by
  simpa [DistributionUpperCDFQuantileAttained, DistributionUpperCDFCutoffAssumption,
    upperCDFQuantileCutoff, DistributionLowerCDFQuantileAttained] using h

/--
If the reflected lower-tail CDF cutoff set is nonempty, the upper-tail
generalized-inverse candidate satisfies the reflected CDF cutoff inequality.
-/
theorem of_reflectedCutoffSet_nonempty
    (hne : (upperCDFQuantileReflectedCutoffSet nu alpha).Nonempty) :
    DistributionUpperCDFQuantileAttained nu alpha :=
  of_reflectedLower (DistributionLowerCDFQuantileAttained.of_cutoffSet_nonempty hne)

/--
Existential reflected-CDF cutoff form of upper-tail quantile attainment.

Any selected upper CDF cutoff gives a reflected lower-tail cutoff for `-X`,
whose canonical lower quantile then yields the canonical upper cutoff.
-/
theorem of_exists_cdf_cutoff
    (h : exists cutoff : Real, DistributionUpperCDFCutoffAssumption nu alpha cutoff) :
    DistributionUpperCDFQuantileAttained nu alpha := by
  apply of_reflectedCutoffSet_nonempty
  rcases h with ⟨cutoff, hcutoff⟩
  refine ⟨-cutoff, ?_⟩
  simpa [upperCDFQuantileReflectedCutoffSet, lowerCDFQuantileCutoffSet,
    DistributionUpperCDFCutoffAssumption, DistributionLowerCDFCutoffAssumption]
    using hcutoff

/--
Endpoint constructor for upper-tail quantile attainment, via the reflected law.
-/
theorem of_lt_one (hα : alpha < 1) :
    DistributionUpperCDFQuantileAttained nu alpha :=
  of_exists_cdf_cutoff (DistributionUpperCDFCutoffAssumption.exists_of_lt_one hα)

end DistributionUpperCDFQuantileAttained

namespace DistributionLowerCDFQuantileWitness

variable {nu : Measure Real} {alpha : Real}

/-- Package an attained lower-tail generalized-inverse candidate as a witness. -/
noncomputable def ofAttained
    (h : DistributionLowerCDFQuantileAttained nu alpha) :
    DistributionLowerCDFQuantileWitness nu alpha where
  cutoff := lowerCDFQuantileCutoff nu alpha
  cutoff_eq := rfl
  cutoff_cdf := h

/-- Package the canonical lower-tail quantile witness for any level below `1`. -/
noncomputable def ofLtOne
    (hα : alpha < 1) :
    DistributionLowerCDFQuantileWitness nu alpha :=
  ofAttained (DistributionLowerCDFQuantileAttained.of_lt_one hα)

/-- Forget the quantile packaging to the selected-cutoff CDF witness. -/
theorem toCDFCutoffAssumption
    (h : DistributionLowerCDFQuantileWitness nu alpha) :
    DistributionLowerCDFCutoffAssumption nu alpha h.cutoff :=
  h.cutoff_cdf

/-- A lower quantile witness supplies the lower-tail cutoff assumption. -/
theorem toTailCutoffAssumption [IsProbabilityMeasure nu]
    (h : DistributionLowerCDFQuantileWitness nu alpha) :
    DistributionLowerTailCutoffAssumption nu alpha h.cutoff :=
  h.cutoff_cdf.toTailCutoffAssumption

/-- A lower quantile witness supplies the distribution-level lower-tail target. -/
theorem toExists [IsProbabilityMeasure nu]
    (h : DistributionLowerCDFQuantileWitness nu alpha) :
    DistributionLowerTailCutoffExists nu alpha :=
  h.cutoff_cdf.toExists

end DistributionLowerCDFQuantileWitness

namespace DistributionUpperCDFQuantileWitness

variable {nu : Measure Real} {alpha : Real}

/-- Package an attained upper-tail reflected generalized-inverse candidate as a witness. -/
noncomputable def ofAttained
    (h : DistributionUpperCDFQuantileAttained nu alpha) :
    DistributionUpperCDFQuantileWitness nu alpha where
  cutoff := upperCDFQuantileCutoff nu alpha
  cutoff_eq := rfl
  cutoff_cdf := h

/-- Package the canonical upper-tail quantile witness for any level below `1`. -/
noncomputable def ofLtOne
    (hα : alpha < 1) :
    DistributionUpperCDFQuantileWitness nu alpha :=
  ofAttained (DistributionUpperCDFQuantileAttained.of_lt_one hα)

/-- Forget the quantile packaging to the selected-cutoff reflected CDF witness. -/
theorem toCDFCutoffAssumption
    (h : DistributionUpperCDFQuantileWitness nu alpha) :
    DistributionUpperCDFCutoffAssumption nu alpha h.cutoff :=
  h.cutoff_cdf

/-- An upper quantile witness supplies the upper-tail cutoff assumption. -/
theorem toTailCutoffAssumption [IsProbabilityMeasure nu]
    (h : DistributionUpperCDFQuantileWitness nu alpha) :
    DistributionUpperTailCutoffAssumption nu alpha h.cutoff :=
  h.cutoff_cdf.toTailCutoffAssumption

/-- An upper quantile witness supplies the distribution-level upper-tail target. -/
theorem toExists [IsProbabilityMeasure nu]
    (h : DistributionUpperCDFQuantileWitness nu alpha) :
    DistributionUpperTailCutoffExists nu alpha :=
  h.cutoff_cdf.toExists

end DistributionUpperCDFQuantileWitness

namespace ScalarLowerTailCutoffSource

variable {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
  [IsProbabilityMeasure mu] {Z : Omega -> Real}

/--
Build the scalar lower-tail source from a generalized-inverse CDF quantile
witness for the law of `Z`.
-/
noncomputable def ofDistributionCDFQuantileWitness (alpha : Real) (hZ : Measurable Z)
    (h : DistributionLowerCDFQuantileWitness (Measure.map Z mu) alpha) :
    ScalarLowerTailCutoffSource mu Z :=
  ofDistributionCDFCutoff alpha h.cutoff hZ h.cutoff_cdf

/--
Build the scalar lower-tail source from the canonical CDF quantile witness at
any level below `1`.
-/
noncomputable def ofDistributionCDFQuantileLtOne (alpha : Real) (hZ : Measurable Z)
    (hα : alpha < 1) :
    ScalarLowerTailCutoffSource mu Z :=
  ofDistributionCDFQuantileWitness alpha hZ
    (DistributionLowerCDFQuantileWitness.ofLtOne
      (nu := Measure.map Z mu) hα)

end ScalarLowerTailCutoffSource

namespace ScalarUpperTailCutoffSource

variable {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
  [IsProbabilityMeasure mu] {Z : Omega -> Real}

/--
Build the scalar upper-tail source from a reflected generalized-inverse CDF
quantile witness for the law of `Z`.
-/
noncomputable def ofDistributionCDFQuantileWitness (alpha : Real) (hZ : Measurable Z)
    (h : DistributionUpperCDFQuantileWitness (Measure.map Z mu) alpha) :
    ScalarUpperTailCutoffSource mu Z :=
  ofDistributionCDFCutoff alpha h.cutoff hZ h.cutoff_cdf

/--
Build the scalar upper-tail source from the canonical reflected CDF quantile
witness at any level below `1`.
-/
noncomputable def ofDistributionCDFQuantileLtOne (alpha : Real) (hZ : Measurable Z)
    (hα : alpha < 1) :
    ScalarUpperTailCutoffSource mu Z :=
  ofDistributionCDFQuantileWitness alpha hZ
    (DistributionUpperCDFQuantileWitness.ofLtOne
      (nu := Measure.map Z mu) hα)

end ScalarUpperTailCutoffSource

namespace CoordinateLowerTailCutoffSource

variable {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
  [IsProbabilityMeasure mu] {d : Nat} {X : Omega -> Prim.Vec d}

/--
Assemble coordinate lower-tail sources from generalized-inverse CDF quantile
witnesses for the coordinate laws.
-/
noncomputable def ofDistributionCDFQuantileWitness (alpha : Real)
    (hX : forall i : Fin d, Measurable (fun omega => X omega i))
    (h : forall i : Fin d,
      DistributionLowerCDFQuantileWitness
        (Measure.map (fun omega => X omega i) mu) alpha) :
    CoordinateLowerTailCutoffSource d mu X :=
  ofDistributionCDFCutoff alpha (fun i => (h i).cutoff) hX fun i =>
    (h i).cutoff_cdf

/--
Assemble coordinate lower-tail sources from canonical CDF quantile witnesses at
any level below `1`.
-/
noncomputable def ofDistributionCDFQuantileLtOne (alpha : Real)
    (hX : forall i : Fin d, Measurable (fun omega => X omega i))
    (hα : alpha < 1) :
    CoordinateLowerTailCutoffSource d mu X :=
  ofDistributionCDFQuantileWitness alpha hX fun i =>
    DistributionLowerCDFQuantileWitness.ofLtOne
      (nu := Measure.map (fun omega => X omega i) mu) hα

end CoordinateLowerTailCutoffSource

namespace CoordinateUpperTailCutoffSource

variable {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
  [IsProbabilityMeasure mu] {d : Nat} {X : Omega -> Prim.Vec d}

/--
Assemble coordinate upper-tail sources from reflected generalized-inverse CDF
quantile witnesses for the coordinate laws.
-/
noncomputable def ofDistributionCDFQuantileWitness (alpha : Real)
    (hX : forall i : Fin d, Measurable (fun omega => X omega i))
    (h : forall i : Fin d,
      DistributionUpperCDFQuantileWitness
        (Measure.map (fun omega => X omega i) mu) alpha) :
    CoordinateUpperTailCutoffSource d mu X :=
  ofDistributionCDFCutoff alpha (fun i => (h i).cutoff) hX fun i =>
    (h i).cutoff_cdf

/--
Assemble coordinate upper-tail sources from canonical reflected CDF quantile
witnesses at any level below `1`.
-/
noncomputable def ofDistributionCDFQuantileLtOne (alpha : Real)
    (hX : forall i : Fin d, Measurable (fun omega => X omega i))
    (hα : alpha < 1) :
    CoordinateUpperTailCutoffSource d mu X :=
  ofDistributionCDFQuantileWitness alpha hX fun i =>
    DistributionUpperCDFQuantileWitness.ofLtOne
      (nu := Measure.map (fun omega => X omega i) mu) hα

end CoordinateUpperTailCutoffSource

end Prim.Probability
