import Prim.Probability.ConditionalMeasure.Basic
import Mathlib.Probability.IdentDistrib

/-!
Conditioning identically distributed random variables on the preimages of the
same measurable target event.
-/

open MeasureTheory

namespace ProbabilityTheory.IdentDistrib

variable {Ω Ω' S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S]
  {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → S} {Y : Ω' → S}

/-- A.e. measurability survives conditioning on an arbitrary event. -/
theorem aemeasurable_fst_condOn (h : IdentDistrib X Y μ ν) (s : Set S) :
    AEMeasurable X (Prim.Probability.condOn μ (X ⁻¹' s)) := by
  apply h.aemeasurable_fst.mono_ac
  unfold Prim.Probability.condOn
  exact Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict

/-- A.e. measurability of the second variable survives the matching conditioning. -/
theorem aemeasurable_snd_condOn (h : IdentDistrib X Y μ ν) (s : Set S) :
    AEMeasurable Y (Prim.Probability.condOn ν (Y ⁻¹' s)) := by
  apply h.aemeasurable_snd.mono_ac
  unfold Prim.Probability.condOn
  exact Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict

/--
Identical distribution is preserved after conditioning both sample spaces on
the preimage of the same measurable target event.

No positive-mass hypothesis is required: if the event has zero mass, both
conditioned measures are zero by identical distribution.
-/
theorem condOn_preimage (h : IdentDistrib X Y μ ν)
    {s : Set S} (hs : MeasurableSet s) :
    IdentDistrib X Y
      (Prim.Probability.condOn μ (X ⁻¹' s))
      (Prim.Probability.condOn ν (Y ⁻¹' s)) := by
  let μs := Prim.Probability.condOn μ (X ⁻¹' s)
  let νs := Prim.Probability.condOn ν (Y ⁻¹' s)
  have hX : AEMeasurable X μs := h.aemeasurable_fst_condOn s
  have hY : AEMeasurable Y νs := h.aemeasurable_snd_condOn s
  refine ⟨hX, hY, ?_⟩
  ext t ht
  rw [Measure.map_apply_of_aemeasurable hX ht,
    Measure.map_apply_of_aemeasurable hY ht]
  change
    Prim.Probability.condOn μ (X ⁻¹' s) (X ⁻¹' t) =
      Prim.Probability.condOn ν (Y ⁻¹' s) (Y ⁻¹' t)
  rw [Prim.Probability.condOn_apply_of_nullMeasurableSet μ (X ⁻¹' s) (X ⁻¹' t)
      (h.aemeasurable_fst.nullMeasurableSet_preimage hs),
    Prim.Probability.condOn_apply_of_nullMeasurableSet ν (Y ⁻¹' s) (Y ⁻¹' t)
      (h.aemeasurable_snd.nullMeasurableSet_preimage hs)]
  rw [← Set.preimage_inter, ← Set.preimage_inter]
  rw [h.measure_mem_eq (ht.inter hs), h.measure_mem_eq hs]

/-- Expectations of any measurable target statistic agree after matching conditioning. -/
theorem integral_comp_condOn_preimage_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h : IdentDistrib X Y μ ν) {s : Set S} (hs : MeasurableSet s)
    (φ : S → E) (hφ : Measurable φ) :
    (∫ ω, φ (X ω) ∂Prim.Probability.condOn μ (X ⁻¹' s)) =
      ∫ ω, φ (Y ω) ∂Prim.Probability.condOn ν (Y ⁻¹' s) := by
  simpa only [Function.comp_apply] using ((h.condOn_preimage hs).comp hφ).integral_eq

end ProbabilityTheory.IdentDistrib
