import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedValuationInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CorankZero
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleSwap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExpansionCoeffUniqueness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedValuationInduction
namespace TightExpansion
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem coeff_eq_of_isExtendedBy {K : IntermediateField k Ω} {s : ℕ} {u : Fin s → Ω}
    {A : FormalFlow K} {A₁ A₂ : FormalFlow (adjoinParams K u)} (h₁ : A.IsExtendedBy le_sup_left (Set.range u) A₁)
    (h₂ : A.IsExtendedBy le_sup_left (Set.range u) A₂) : ∀ f e, A₁.coeff e f = A₂.coeff e f := by
  intro f e
  have := StabilizingGaussExtensionCorankSucc.expansionCoeffUniqueOnAdjoin (k := k) (Ω := Ω) K (adjoinParams K u) (adjoinParams K u) (adjoinParams K u) s u rfl le_rfl le_rfl A₁ A₂
    (fun g e' hg => by
      show A₁.coeff e' (inclusion (le_sup_left : K ≤ adjoinParams K u) ⟨g, hg⟩) =
        A₂.coeff e' (inclusion (le_sup_left : K ≤ adjoinParams K u) ⟨g, hg⟩)
      rw [h₁.2.1, h₂.2.1])
    (fun g hg => ⟨h₁.2.2 g hg, h₂.2.2 g hg⟩) f e
  exact this

end TightExpansion

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.TightExpansion in
theorem ringAlphaBetaOfTightExpansion_of_formalFlowRadiusProperties (hFlowExtendsToGaussExtension : FlowExtendsToGaussExtension k Ω) (hAF : FormalFlowRadiusProperties k Ω) (hSA : FlowCoeffsIntegralOfStable k Ω) (hUnitFlowCoeffOfMonomial : HasUnitFlowCoeffOfMonomialWitness k Ω) :
    RingAlphaBetaOfTightExpansion k Ω := by
  intro _ _ _ hB K A N a z jp Φ s u r C Φ' hGa hr hGu hAx hz hzf hCz hwit hΦ1 hΦ2 hstab hden _hCu A' hA'
  have hGuK : IsGaussTuple (normValuation Ω) K.val u r := MonomialElements.isGaussTuple_of_le (le_sup_left : K ≤ adjoinParams K a) hGu
  obtain ⟨Ap, hApExt, hApth, -, hApSg, -, hApFam⟩ := hFlowExtendsToGaussExtension hB K A s u r hr hGuK
  have hGaU : IsGaussTuple (normValuation Ω) (adjoinParams K u).val a 1 := MonomialElements.isGaussTuple_adjoinParams_swap hGa hGu
  have hzn : ‖z‖ < 1 := by
    have : ‖z‖₊ < 1 := hz ▸ lt_of_le_of_lt (min_le_left _ _) A.cap_lt
    exact_mod_cast this
  obtain ⟨f0, hf0, -⟩ := hzf
  have hΦp : IsFlowFamily Ap z jp Φ' := hApFam N a z jp Φ Φ' hGaU hAx ⟨f0, hf0⟩ hzn hΦ1 hΦ2
  have hFix : Ap.IsContractiveOnDisc ‖z‖₊ := by rw [hz, ← hApth]; exact (hAF hB (adjoinParams K u) Ap).1
  obtain ⟨B, hBaff, hBSg⟩ := A.Sg_aff
  have hBu : IsAffineModel (normValuation Ω) (adjoinParams K u) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range u)) :=
    CastChart.isAffineModel_adjoinParams_sup_adjoin hB hBaff u (fun i => by rw [← StabilizingGaussExtensionCorankZero.normValuation_apply, hGu.1 i]; exact (hr i).2)
  have hDen := hden B hBaff hBSg
  have hSgC : (A.Sg : Set Ω) ⊆ C.R := by
    rw [hBSg]; exact StabilizingGaussExtensionCorankZero.localizationAtCenter_subset_ring C (le_sup_left.trans hDen.1)
  have hApSgC : (Ap.Sg : Set Ω) ⊆ C.R := by
    rw [hApSg]
    have hle : A.Sg ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range u) ≤ C.R :=
      sup_le (fun x hx => hSgC hx) (le_sup_right.trans hDen.1)
    exact StabilizingGaussExtensionCorankZero.localizationAtCenter_subset_ring C hle
  have hBA : B ≤ A.Sg := fun y hy => by
    rw [← SetLike.mem_coe, hBSg]; exact StabilizingGaussExtensionCorankZero.subset_localizationAtCenter B hy
  have hA0 : ((B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range u) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : Set Ω) ⊆ Ap.Sg := by
    rw [hApSg]
    intro x hx
    exact StabilizingGaussExtensionCorankZero.subset_localizationAtCenter _ (sup_le_sup_right hBA _ hx)
  have hzC : z ∈ C.R := StabilizingGaussExtensionCorankZero.mem_ring_of_isAdaptedMonomial hCz hzn.le
  have hα : FlowCoeffsIntegral Ap C z :=
    hSA hB (adjoinParams K u) N a Ap z jp Φ' C hGaU hΦp hFix hstab ⟨_, hBu, hA0, hDen⟩ hApSgC hzC hzn
      (hCz.2.2 (by rw [StabilizingGaussExtensionCorankZero.normValuation_apply]; exact_mod_cast hzn))
  have hco : ∀ f e, A'.coeff e f = Ap.coeff e f := coeff_eq_of_isExtendedBy hA' hApExt
  refine ⟨StabilizingGaussExtensionCorankZero.flowCoeffsIntegral_congr hco hα, fun _ => ?_⟩
  obtain ⟨f, e, he, -, hfe, hfM, hcoM⟩ := hwit
  have hcoe : Ap.coeff e (inclusion le_sup_left f) = A.coeff e f := hApExt.2.1 f e
  refine StabilizingGaussExtensionCorankZero.hasUnitFlowCoeff_congr hco (hUnitFlowCoeffOfMonomial (adjoinParams K u) Ap C z hα (inclusion le_sup_left f) e he hfM ?_ ?_)
  · rw [hcoe]; exact (hCz.1.pow e).mul hcoM
  · rw [hcoe]
    have h1 : ‖z ^ e * A.coeff e f‖₊ = ‖(f : Ω)‖₊ := by
      rw [nnnorm_mul, nnnorm_pow, hz, mul_comm]; exact hfe
    rw [← coe_nnnorm, ← coe_nnnorm, h1]
    rfl

end PushedValuationInduction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
