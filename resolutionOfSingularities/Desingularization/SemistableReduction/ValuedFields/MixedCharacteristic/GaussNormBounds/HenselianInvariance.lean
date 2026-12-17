import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.StandardCoordinateModel
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ThinThickDichotomy.ThinSemistableReduction
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartDescentAndLift
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.SemistableReductionExistence
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy

variable {k : Type u} [Field k] [CharZero k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem le_le_of_isAlgClosedNontrivialCountableValued (hw : trivialValuation k Ω w) {K' K₁ : IntermediateField k Ω} (hle : K' ≤ K₁)
    (hsub : (K₁ : Set Ω) ⊆ henselization w K') : henselization w K₁ = henselization w K' := by
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := InfinitePerfectField.of_perfectField k
  have hB := AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw
  refine Set.Subset.antisymm ((hB K').2.2.1 K₁ hsub) ((hB K₁).2.2.1 K' ?_)
  exact fun a ha => (hB K₁).2.1 (hle ha)

theorem of_invariant (hw : trivialValuation k Ω w) {K E : IntermediateField k Ω} (hE : (E : Set Ω) = henselization w K) :
    Algebra.trdeg k K = Algebra.trdeg k E ∧ HasSameRationalRankAndResidueTranscendenceDegree w K E := by
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := InfinitePerfectField.of_perfectField k
  have hB := AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw
  have hle : K ≤ E := fun a ha => by
    rw [← SetLike.mem_coe, hE]
    exact (hB K).2.1 ha
  refine ⟨ChartExpansion.AffineChartGluing.trdeg_eq_of_isIntegral hle (fun a ha => ?_), (AlgebraicallyClosedValuedField.ramificationIndex_mul_inertiaDegree_le hw K E hle).1 ?_⟩
  · have h : a ∈ henselization w K := by
      rw [← hE]
      exact ha
    exact h.1.isIntegral
  · intro a ha ha0
    obtain ⟨c, hc, hlt⟩ := ((hB K).2.2.2 E hE).1 a ha ha0
    exact ⟨c, isIntegral_algebraMap (x := (⟨c, hc⟩ : K)), hlt⟩

theorem invariant_of_isAlgClosedNontrivialCountableValued (hw : trivialValuation k Ω w) {K' K : IntermediateField k Ω} (h : henselization w K' = henselization w K) :
    Algebra.trdeg k K' = Algebra.trdeg k K ∧ HasSameRationalRankAndResidueTranscendenceDegree w K' K := by
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := InfinitePerfectField.of_perfectField k
  obtain ⟨E, hE⟩ := (AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw K).1
  obtain ⟨h1, h2⟩ := of_invariant hw hE
  obtain ⟨h1', h2'⟩ := of_invariant hw (hE.trans h.symm)
  exact ⟨h1'.trans h1.symm, h2'.1.trans h2.1.symm, h2'.2.trans h2.2.symm⟩

theorem properties_of_isAlgClosedNontrivialCountableValued (hw : trivialValuation k Ω w) : LocalUniformization.HenselizationIsImmediate k Ω w := by
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := InfinitePerfectField.of_perfectField k
  exact isHenselian_henselization hw (AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw) (exists_root_of_isHenselian hw) (isIso_of_isAlgClosedNontrivialCountableValued hw) (AlgebraicallyClosedValuedField.ringEquiv_lift hw)

theorem inv_of_isAlgClosedNontrivialCountableValued (hg : type_of% ((fun h => (fun _ => h) (Or.inr h : trivialValuation k Ω w)) _)) :
    LocalUniformization.IsHenselizationInvariant k Ω w := by
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := InfinitePerfectField.of_perfectField k
  exact ValuationCharts.exists_chart_iff_henselization (ValuationCharts.ChartConstruction.lifts_etale_local hg) (ValuationCharts.ChartConstruction.descends_etale_local hg) (properties_of_isAlgClosedNontrivialCountableValued (Or.inr hg))

theorem forall_le_le_of_isAlgClosedNontrivialCountableValued : ReductionImplications.HenselizationSandwich.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ _ hG _ _ _ hle hsub => le_le_of_isAlgClosedNontrivialCountableValued (Or.inr hG) hle hsub

theorem forall_invariant_of_isAlgClosedNontrivialCountableValued : ReductionImplications.HenselizationInvariant.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ _ hG _ _ _ h => invariant_of_isAlgClosedNontrivialCountableValued (Or.inr hG) h

theorem forall_thin_of_isAlgClosedNontrivialCountableValued : ReductionImplications.AllNarrow.{u} := fun _ _ _ _ _ _ _ _ _ _ _ hG _ => thin_of_isAlgClosedNontrivialCountableValued hG

theorem forall_inv_of_isAlgClosedNontrivialCountableValued : ReductionImplications.HenselizationInvertible.{u} := fun _ _ _ _ _ _ _ _ _ _ _ hG _ => inv_of_isAlgClosedNontrivialCountableValued hG

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
