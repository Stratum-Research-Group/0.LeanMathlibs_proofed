import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.LocalUniformization
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.EssFiniteType
import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.LocalUniformizationProperties
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.CompleteAmbientField
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.AbhyankarInequality
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarEqualityTransfer
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

def AbhyankarInequalityTransfer : Prop :=
  ∀ (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
    (Ω' : Type u) [Field Ω'] (w' : Valuation Ω' ℝ≥0) (ι : Ω →+* Ω'), (∀ a : Ω, w' (ι a) = w a) →
    LocalUniformization.AbhyankarInequality (↥(ι.comp (algebraMap k Ω)).fieldRange) Ω' w' → LocalUniformization.AbhyankarInequality k Ω w

theorem inv_zero {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) (L : IntermediateField C Ω)
    (hL : Algebra.EssFiniteType C L) (hc : ¬ LocalUniformization.HasPositiveCorank w L) : ∃ r s : ℕ, invariant w L r s 0 := by
  obtain ⟨r, s, c, h1, h2, h3, hr, hs⟩ := AbhyankarInequality.abhyankar_inequality (vC := restrictChart w C) (v := restrictExtension w L) (fun _ => rfl)
  have er : Desingularization.SemistableReduction.RegularModels.rationalRank C (Desingularization.SemistableReduction.RegularModels.restrict w L) = r := hr.symm
  have es : Desingularization.SemistableReduction.RegularModels.residueTranscendenceDegree C (Desingularization.SemistableReduction.RegularModels.restrict w L) = s := hs.symm
  have ht := AbhyankarInequality.trdeg_eq h3
  unfold LocalUniformization.HasPositiveCorank at hc
  rw [er, es, ht] at hc
  have h0 : c = 0 := by
    by_contra h
    exact hc (by exact_mod_cast (by omega : r + s < r + s + c))
  subst h0
  exact ⟨r, s, h1, h2, h3⟩

theorem isAlgClosedNontrivialCountableValued_range {k Ω Ω' : Type u} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
    (w' : Valuation Ω' ℝ≥0) (ι : Ω →+* Ω') (hι : ∀ a : Ω, w' (ι a) = w a)
    (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) :
    Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (restrictChart w' (ι.comp (algebraMap k Ω)).fieldRange) := by
  have hφ : ∀ a : k, restrictChart w' (ι.comp (algebraMap k Ω)).fieldRange
      ((ι.comp (algebraMap k Ω)).rangeRestrictFieldEquiv a) = w.comap (algebraMap k Ω) a := fun a => by
    simp only [restrictChart, Valuation.comap_apply, Subfield.coe_subtype, RingHom.rangeRestrictFieldEquiv_apply_coe,
      RingHom.comp_apply, hι]
  obtain ⟨h1, ⟨t, ht0, ht1⟩, h3⟩ := hG
  refine ⟨IsAlgClosed.of_ringEquiv k _ (ι.comp (algebraMap k Ω)).rangeRestrictFieldEquiv,
    ⟨_, by rw [hφ]; exact ht0, by rw [hφ]; exact ht1⟩, h3.mono ?_⟩
  rintro _ ⟨c, rfl⟩
  exact ⟨(ι.comp (algebraMap k Ω)).rangeRestrictFieldEquiv.symm c, by rw [← hφ, RingEquiv.apply_symm_apply]⟩

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarEqualityTransfer
