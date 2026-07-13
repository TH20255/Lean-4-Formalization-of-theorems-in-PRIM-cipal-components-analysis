import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Map
import Prim.Probability.QuantileBox.Marginal.Scalar

namespace Prim.Probability

open MeasureTheory

/--
One-dimensional upper-tail cutoff theorem target.

This is the lower theorem-shaped boundary below `ScalarUpperTailCutoffSource`:
future quantile theory only needs to produce a cutoff with the requested upper
tail mass.
-/
def UpperTailCutoffExists {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) (Z : Omega -> Real) (alpha : Real) : Prop :=
  exists cutoff : Real, ENNReal.ofReal alpha <= mu {omega | cutoff <= Z omega}

/--
One-dimensional lower-tail cutoff theorem target.

This is the lower-tail sibling of `UpperTailCutoffExists`.
-/
def LowerTailCutoffExists {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) (Z : Omega -> Real) (alpha : Real) : Prop :=
  exists cutoff : Real, ENNReal.ofReal alpha <= mu {omega | Z omega <= cutoff}

/--
Distribution-level upper-tail cutoff theorem target.

This is the same one-dimensional cutoff statement after pushing the measure
forward to the real line.
-/
def DistributionUpperTailCutoffExists (nu : Measure Real) (alpha : Real) : Prop :=
  exists cutoff : Real, ENNReal.ofReal alpha <= nu (Set.Ici cutoff)

/--
Distribution-level lower-tail cutoff theorem target.

This is the lower-tail sibling of `DistributionUpperTailCutoffExists`.
-/
def DistributionLowerTailCutoffExists (nu : Measure Real) (alpha : Real) : Prop :=
  exists cutoff : Real, ENNReal.ofReal alpha <= nu (Set.Iic cutoff)

/--
Distribution-level upper-tail cutoff assumption at a chosen real cutoff.

This is the theorem-ready form of a concrete real-line quantile/CDF input: at
the selected cutoff, the upper tail of the real distribution already has the
requested mass.
-/
def DistributionUpperTailCutoffAssumption
    (nu : Measure Real) (alpha cutoff : Real) : Prop :=
  ENNReal.ofReal alpha <= nu (Set.Ici cutoff)

/--
Distribution-level lower-tail cutoff assumption at a chosen real cutoff.

This is the lower-tail sibling of `DistributionUpperTailCutoffAssumption`.
-/
def DistributionLowerTailCutoffAssumption
    (nu : Measure Real) (alpha cutoff : Real) : Prop :=
  ENNReal.ofReal alpha <= nu (Set.Iic cutoff)

namespace DistributionUpperTailCutoffAssumption

variable {nu : Measure Real} {alpha cutoff : Real}

/-- A chosen upper-tail cutoff assumption supplies the existential target. -/
theorem toExists
    (h : DistributionUpperTailCutoffAssumption nu alpha cutoff) :
    DistributionUpperTailCutoffExists nu alpha :=
  ⟨cutoff, h⟩

end DistributionUpperTailCutoffAssumption

namespace DistributionLowerTailCutoffAssumption

variable {nu : Measure Real} {alpha cutoff : Real}

/-- A chosen lower-tail cutoff assumption supplies the existential target. -/
theorem toExists
    (h : DistributionLowerTailCutoffAssumption nu alpha cutoff) :
    DistributionLowerTailCutoffExists nu alpha :=
  ⟨cutoff, h⟩

end DistributionLowerTailCutoffAssumption

namespace DistributionUpperTailCutoffExists

variable {nu : Measure Real} {alpha : Real}

/-- The cutoff selected by a distribution-level upper-tail theorem. -/
noncomputable def cutoff (h : DistributionUpperTailCutoffExists nu alpha) : Real :=
  Classical.choose h

/-- The packaged distribution-level upper-tail mass bound at the selected cutoff. -/
theorem tail_mass_at_cutoff (h : DistributionUpperTailCutoffExists nu alpha) :
    ENNReal.ofReal alpha <= nu (Set.Ici h.cutoff) := by
  simpa [cutoff] using Classical.choose_spec h

end DistributionUpperTailCutoffExists

namespace DistributionLowerTailCutoffExists

variable {nu : Measure Real} {alpha : Real}

/-- The cutoff selected by a distribution-level lower-tail theorem. -/
noncomputable def cutoff (h : DistributionLowerTailCutoffExists nu alpha) : Real :=
  Classical.choose h

/-- The packaged distribution-level lower-tail mass bound at the selected cutoff. -/
theorem tail_mass_at_cutoff (h : DistributionLowerTailCutoffExists nu alpha) :
    ENNReal.ofReal alpha <= nu (Set.Iic h.cutoff) := by
  simpa [cutoff] using Classical.choose_spec h

end DistributionLowerTailCutoffExists

namespace UpperTailCutoffExists

variable {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
  {Z : Omega -> Real} {alpha : Real}

/-- Package an existential one-dimensional upper-tail theorem as a scalar source. -/
noncomputable def toScalarUpperTailCutoffSource
    (h : UpperTailCutoffExists mu Z alpha) :
    ScalarUpperTailCutoffSource mu Z where
  alpha := alpha
  cutoff := Classical.choose h
  upper_tail_mass := Classical.choose_spec h

@[simp] theorem toScalarUpperTailCutoffSource_alpha
    (h : UpperTailCutoffExists mu Z alpha) :
    h.toScalarUpperTailCutoffSource.alpha = alpha := rfl

@[simp] theorem toScalarUpperTailCutoffSource_cutoff
    (h : UpperTailCutoffExists mu Z alpha) :
    h.toScalarUpperTailCutoffSource.cutoff = Classical.choose h := rfl

/--
A support-bound upper-tail theorem: if a cutoff is an almost-everywhere lower
bound for `Z` and the requested mass is at most the total mass, then the upper
tail at that cutoff has the requested mass.
-/
theorem ofAELowerBound (alpha cutoff : Real)
    (hmass : ENNReal.ofReal alpha <= mu Set.univ)
    (hbound : ∀ᵐ omega ∂mu, cutoff <= Z omega) :
    UpperTailCutoffExists mu Z alpha := by
  refine ⟨cutoff, ?_⟩
  have hset : {omega | cutoff <= Z omega} =ᵐ[mu] Set.univ := by
    filter_upwards [hbound] with omega homega
    apply propext
    constructor
    · intro _h
      trivial
    · intro _h
      exact homega
  rw [hset.measure_eq]
  exact hmass

/--
Pull a distribution-level upper-tail cutoff theorem back along a measurable
real-valued random variable.
-/
theorem ofDistributionTail (hZ : Measurable Z)
    (h : DistributionUpperTailCutoffExists (Measure.map Z mu) alpha) :
    UpperTailCutoffExists mu Z alpha := by
  refine ⟨h.cutoff, ?_⟩
  have htail := h.tail_mass_at_cutoff
  rw [Measure.map_apply hZ measurableSet_Ici] at htail
  simpa [DistributionUpperTailCutoffExists.cutoff, Set.preimage, Set.mem_Ici] using htail

end UpperTailCutoffExists

namespace LowerTailCutoffExists

variable {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
  {Z : Omega -> Real} {alpha : Real}

/-- Package an existential one-dimensional lower-tail theorem as a scalar source. -/
noncomputable def toScalarLowerTailCutoffSource
    (h : LowerTailCutoffExists mu Z alpha) :
    ScalarLowerTailCutoffSource mu Z where
  alpha := alpha
  cutoff := Classical.choose h
  lower_tail_mass := Classical.choose_spec h

@[simp] theorem toScalarLowerTailCutoffSource_alpha
    (h : LowerTailCutoffExists mu Z alpha) :
    h.toScalarLowerTailCutoffSource.alpha = alpha := rfl

@[simp] theorem toScalarLowerTailCutoffSource_cutoff
    (h : LowerTailCutoffExists mu Z alpha) :
    h.toScalarLowerTailCutoffSource.cutoff = Classical.choose h := rfl

/--
A support-bound lower-tail theorem: if a cutoff is an almost-everywhere upper
bound for `Z` and the requested mass is at most the total mass, then the lower
tail at that cutoff has the requested mass.
-/
theorem ofAEUpperBound (alpha cutoff : Real)
    (hmass : ENNReal.ofReal alpha <= mu Set.univ)
    (hbound : ∀ᵐ omega ∂mu, Z omega <= cutoff) :
    LowerTailCutoffExists mu Z alpha := by
  refine ⟨cutoff, ?_⟩
  have hset : {omega | Z omega <= cutoff} =ᵐ[mu] Set.univ := by
    filter_upwards [hbound] with omega homega
    apply propext
    constructor
    · intro _h
      trivial
    · intro _h
      exact homega
  rw [hset.measure_eq]
  exact hmass

/--
Pull a distribution-level lower-tail cutoff theorem back along a measurable
real-valued random variable.
-/
theorem ofDistributionTail (hZ : Measurable Z)
    (h : DistributionLowerTailCutoffExists (Measure.map Z mu) alpha) :
    LowerTailCutoffExists mu Z alpha := by
  refine ⟨h.cutoff, ?_⟩
  have htail := h.tail_mass_at_cutoff
  rw [Measure.map_apply hZ measurableSet_Iic] at htail
  simpa [DistributionLowerTailCutoffExists.cutoff, Set.preimage, Set.mem_Iic] using htail

end LowerTailCutoffExists

namespace ScalarUpperTailCutoffSource

variable {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
  {Z : Omega -> Real}

/-- Build the scalar upper-tail source from an existential one-dimensional theorem. -/
noncomputable def ofExistsTailMass (alpha : Real)
    (h : UpperTailCutoffExists mu Z alpha) :
    ScalarUpperTailCutoffSource mu Z :=
  h.toScalarUpperTailCutoffSource

/-- Forget the scalar-source packaging back to the existential theorem target. -/
theorem exists_tail_cutoff (S : ScalarUpperTailCutoffSource mu Z) :
    UpperTailCutoffExists mu Z S.alpha :=
  ⟨S.cutoff, S.upper_tail_mass⟩

/-- Build the scalar upper-tail source from an a.e. lower-bound theorem. -/
noncomputable def ofAELowerBound (alpha cutoff : Real)
    (hmass : ENNReal.ofReal alpha <= mu Set.univ)
    (hbound : ∀ᵐ omega ∂mu, cutoff <= Z omega) :
    ScalarUpperTailCutoffSource mu Z :=
  ofExistsTailMass alpha
    (UpperTailCutoffExists.ofAELowerBound alpha cutoff hmass hbound)

/-- Build the scalar upper-tail source from a distribution-level tail theorem. -/
noncomputable def ofDistributionTail (alpha : Real) (hZ : Measurable Z)
    (h : DistributionUpperTailCutoffExists (Measure.map Z mu) alpha) :
    ScalarUpperTailCutoffSource mu Z :=
  ofExistsTailMass alpha (UpperTailCutoffExists.ofDistributionTail hZ h)

/--
Build the scalar upper-tail source from a distribution-level cutoff assumption
at a chosen real cutoff for the law of `Z`.
-/
noncomputable def ofDistributionTailCutoff (alpha cutoff : Real) (hZ : Measurable Z)
    (h : DistributionUpperTailCutoffAssumption (Measure.map Z mu) alpha cutoff) :
    ScalarUpperTailCutoffSource mu Z where
  alpha := alpha
  cutoff := cutoff
  upper_tail_mass := by
    unfold DistributionUpperTailCutoffAssumption at h
    rw [Measure.map_apply hZ measurableSet_Ici] at h
    simpa [Set.preimage, Set.mem_Ici] using h

@[simp] theorem ofDistributionTailCutoff_cutoff (alpha cutoff : Real) (hZ : Measurable Z)
    (h : DistributionUpperTailCutoffAssumption (Measure.map Z mu) alpha cutoff) :
    (ofDistributionTailCutoff alpha cutoff hZ h).cutoff = cutoff := rfl

@[simp] theorem ofDistributionTailCutoff_alpha (alpha cutoff : Real) (hZ : Measurable Z)
    (h : DistributionUpperTailCutoffAssumption (Measure.map Z mu) alpha cutoff) :
    (ofDistributionTailCutoff alpha cutoff hZ h).alpha = alpha := rfl

end ScalarUpperTailCutoffSource

namespace ScalarLowerTailCutoffSource

variable {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
  {Z : Omega -> Real}

/-- Build the scalar lower-tail source from an existential one-dimensional theorem. -/
noncomputable def ofExistsTailMass (alpha : Real)
    (h : LowerTailCutoffExists mu Z alpha) :
    ScalarLowerTailCutoffSource mu Z :=
  h.toScalarLowerTailCutoffSource

/-- Forget the scalar-source packaging back to the existential theorem target. -/
theorem exists_tail_cutoff (S : ScalarLowerTailCutoffSource mu Z) :
    LowerTailCutoffExists mu Z S.alpha :=
  ⟨S.cutoff, S.lower_tail_mass⟩

/-- Build the scalar lower-tail source from an a.e. upper-bound theorem. -/
noncomputable def ofAEUpperBound (alpha cutoff : Real)
    (hmass : ENNReal.ofReal alpha <= mu Set.univ)
    (hbound : ∀ᵐ omega ∂mu, Z omega <= cutoff) :
    ScalarLowerTailCutoffSource mu Z :=
  ofExistsTailMass alpha
    (LowerTailCutoffExists.ofAEUpperBound alpha cutoff hmass hbound)

/-- Build the scalar lower-tail source from a distribution-level tail theorem. -/
noncomputable def ofDistributionTail (alpha : Real) (hZ : Measurable Z)
    (h : DistributionLowerTailCutoffExists (Measure.map Z mu) alpha) :
    ScalarLowerTailCutoffSource mu Z :=
  ofExistsTailMass alpha (LowerTailCutoffExists.ofDistributionTail hZ h)

/--
Build the scalar lower-tail source from a distribution-level cutoff assumption
at a chosen real cutoff for the law of `Z`.
-/
noncomputable def ofDistributionTailCutoff (alpha cutoff : Real) (hZ : Measurable Z)
    (h : DistributionLowerTailCutoffAssumption (Measure.map Z mu) alpha cutoff) :
    ScalarLowerTailCutoffSource mu Z where
  alpha := alpha
  cutoff := cutoff
  lower_tail_mass := by
    unfold DistributionLowerTailCutoffAssumption at h
    rw [Measure.map_apply hZ measurableSet_Iic] at h
    simpa [Set.preimage, Set.mem_Iic] using h

@[simp] theorem ofDistributionTailCutoff_cutoff (alpha cutoff : Real) (hZ : Measurable Z)
    (h : DistributionLowerTailCutoffAssumption (Measure.map Z mu) alpha cutoff) :
    (ofDistributionTailCutoff alpha cutoff hZ h).cutoff = cutoff := rfl

@[simp] theorem ofDistributionTailCutoff_alpha (alpha cutoff : Real) (hZ : Measurable Z)
    (h : DistributionLowerTailCutoffAssumption (Measure.map Z mu) alpha cutoff) :
    (ofDistributionTailCutoff alpha cutoff hZ h).alpha = alpha := rfl

end ScalarLowerTailCutoffSource

namespace CoordinateUpperTailCutoffSource

variable {Omega : Type*} [MeasurableSpace Omega] {d : Nat} {mu : Measure Omega}
  {X : Omega -> Prim.Vec d}

/-- Assemble coordinate scalar upper-tail sources from one-dimensional existence theorems. -/
noncomputable def ofExistsTailMass (alpha : Real)
    (h : forall i : Fin d,
      UpperTailCutoffExists mu (fun omega => X omega i) alpha) :
    CoordinateUpperTailCutoffSource d mu X where
  alpha := alpha
  source := fun i => ScalarUpperTailCutoffSource.ofExistsTailMass alpha (h i)
  same_alpha := fun _i => rfl

/-- Assemble coordinate scalar upper-tail sources from a.e. lower-bound theorems. -/
noncomputable def ofAELowerBound (alpha : Real) (upper : Fin d -> Real)
    (hmass : ENNReal.ofReal alpha <= mu Set.univ)
    (hbound : forall i : Fin d, ∀ᵐ omega ∂mu, upper i <= X omega i) :
    CoordinateUpperTailCutoffSource d mu X :=
  ofExistsTailMass alpha fun i =>
    UpperTailCutoffExists.ofAELowerBound alpha (upper i) hmass (hbound i)

/--
Assemble coordinate scalar upper-tail sources from distribution-level upper-tail
theorems for the coordinate laws.
-/
noncomputable def ofDistributionTail (alpha : Real)
    (hX : forall i : Fin d, Measurable (fun omega => X omega i))
    (h : forall i : Fin d,
      DistributionUpperTailCutoffExists
        (Measure.map (fun omega => X omega i) mu) alpha) :
    CoordinateUpperTailCutoffSource d mu X :=
  ofExistsTailMass alpha fun i =>
    UpperTailCutoffExists.ofDistributionTail (hX i) (h i)

/--
Assemble coordinate upper-tail sources from selected distribution-level
upper-tail cutoff assumptions for the coordinate laws.
-/
noncomputable def ofDistributionTailCutoff (alpha : Real) (upper : Fin d -> Real)
    (hX : forall i : Fin d, Measurable (fun omega => X omega i))
    (h : forall i : Fin d,
      DistributionUpperTailCutoffAssumption
        (Measure.map (fun omega => X omega i) mu) alpha (upper i)) :
    CoordinateUpperTailCutoffSource d mu X :=
  ofTailMass alpha upper fun i => by
    unfold DistributionUpperTailCutoffAssumption at h
    have htail := h i
    rw [Measure.map_apply (hX i) measurableSet_Ici] at htail
    simpa [Set.preimage, Set.mem_Ici] using htail

@[simp] theorem ofDistributionTailCutoff_source_cutoff
    (alpha : Real) (upper : Fin d -> Real)
    (hX : forall i : Fin d, Measurable (fun omega => X omega i))
    (h : forall i : Fin d,
      DistributionUpperTailCutoffAssumption
        (Measure.map (fun omega => X omega i) mu) alpha (upper i))
    (i : Fin d) :
    ((ofDistributionTailCutoff alpha upper hX h).source i).cutoff = upper i := rfl

@[simp] theorem ofDistributionTailCutoff_alpha
    (alpha : Real) (upper : Fin d -> Real)
    (hX : forall i : Fin d, Measurable (fun omega => X omega i))
    (h : forall i : Fin d,
      DistributionUpperTailCutoffAssumption
        (Measure.map (fun omega => X omega i) mu) alpha (upper i)) :
    (ofDistributionTailCutoff alpha upper hX h).alpha = alpha := rfl

end CoordinateUpperTailCutoffSource

namespace CoordinateLowerTailCutoffSource

variable {Omega : Type*} [MeasurableSpace Omega] {d : Nat} {mu : Measure Omega}
  {X : Omega -> Prim.Vec d}

/-- Assemble coordinate scalar lower-tail sources from one-dimensional existence theorems. -/
noncomputable def ofExistsTailMass (alpha : Real)
    (h : forall i : Fin d,
      LowerTailCutoffExists mu (fun omega => X omega i) alpha) :
    CoordinateLowerTailCutoffSource d mu X where
  alpha := alpha
  source := fun i => ScalarLowerTailCutoffSource.ofExistsTailMass alpha (h i)
  same_alpha := fun _i => rfl

/-- Assemble coordinate scalar lower-tail sources from a.e. upper-bound theorems. -/
noncomputable def ofAEUpperBound (alpha : Real) (lower : Fin d -> Real)
    (hmass : ENNReal.ofReal alpha <= mu Set.univ)
    (hbound : forall i : Fin d, ∀ᵐ omega ∂mu, X omega i <= lower i) :
    CoordinateLowerTailCutoffSource d mu X :=
  ofExistsTailMass alpha fun i =>
    LowerTailCutoffExists.ofAEUpperBound alpha (lower i) hmass (hbound i)

/--
Assemble coordinate scalar lower-tail sources from distribution-level lower-tail
theorems for the coordinate laws.
-/
noncomputable def ofDistributionTail (alpha : Real)
    (hX : forall i : Fin d, Measurable (fun omega => X omega i))
    (h : forall i : Fin d,
      DistributionLowerTailCutoffExists
        (Measure.map (fun omega => X omega i) mu) alpha) :
    CoordinateLowerTailCutoffSource d mu X :=
  ofExistsTailMass alpha fun i =>
    LowerTailCutoffExists.ofDistributionTail (hX i) (h i)

/--
Assemble coordinate lower-tail sources from selected distribution-level
lower-tail cutoff assumptions for the coordinate laws.
-/
noncomputable def ofDistributionTailCutoff (alpha : Real) (lower : Fin d -> Real)
    (hX : forall i : Fin d, Measurable (fun omega => X omega i))
    (h : forall i : Fin d,
      DistributionLowerTailCutoffAssumption
        (Measure.map (fun omega => X omega i) mu) alpha (lower i)) :
    CoordinateLowerTailCutoffSource d mu X :=
  ofTailMass alpha lower fun i => by
    unfold DistributionLowerTailCutoffAssumption at h
    have htail := h i
    rw [Measure.map_apply (hX i) measurableSet_Iic] at htail
    simpa [Set.preimage, Set.mem_Iic] using htail

@[simp] theorem ofDistributionTailCutoff_source_cutoff
    (alpha : Real) (lower : Fin d -> Real)
    (hX : forall i : Fin d, Measurable (fun omega => X omega i))
    (h : forall i : Fin d,
      DistributionLowerTailCutoffAssumption
        (Measure.map (fun omega => X omega i) mu) alpha (lower i))
    (i : Fin d) :
    ((ofDistributionTailCutoff alpha lower hX h).source i).cutoff = lower i := rfl

@[simp] theorem ofDistributionTailCutoff_alpha
    (alpha : Real) (lower : Fin d -> Real)
    (hX : forall i : Fin d, Measurable (fun omega => X omega i))
    (h : forall i : Fin d,
      DistributionLowerTailCutoffAssumption
        (Measure.map (fun omega => X omega i) mu) alpha (lower i)) :
    (ofDistributionTailCutoff alpha lower hX h).alpha = alpha := rfl

end CoordinateLowerTailCutoffSource

end Prim.Probability
