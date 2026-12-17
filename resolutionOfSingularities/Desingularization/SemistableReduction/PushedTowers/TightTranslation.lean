import Desingularization.SemistableReduction.StableCharts.PushedInductionData
import Desingularization.SemistableReduction.StableCharts.CorankZeroFlowStabilization
import Desingularization.SemistableReduction.StableCharts.GaussTupleSwap
import Desingularization.SemistableReduction.StableCharts.TorusFamilies
import Desingularization.SemistableReduction.StableCharts.DeformationMap
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace PushedInductionDatum
namespace TightTranslation
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem coeff_eq_of_extendsTo {K : IntermediateField k Ω} {s : ℕ} {u : Fin s → Ω}
    {A : FormalFlow K} {A₁ A₂ : FormalFlow (adjoinTuple K u)} (h₁ : A.ExtendsTo le_sup_left (Set.range u) A₁)
    (h₂ : A.ExtendsTo le_sup_left (Set.range u) A₂) : ∀ f e, A₁.coeff e f = A₂.coeff e f := by
  intro f e
  have key := FlowStabilizationCorankSucc.translationCoeffsDeterminedByAdjoin (k := k) (Ω := Ω) K (adjoinTuple K u) (adjoinTuple K u) (adjoinTuple K u) s u rfl
    le_rfl le_rfl A₁ A₂
    (fun g e' hg => by
      show A₁.coeff e' (inclusion (le_sup_left : K ≤ adjoinTuple K u) ⟨g, hg⟩) =
        A₂.coeff e' (inclusion (le_sup_left : K ≤ adjoinTuple K u) ⟨g, hg⟩)
      rw [h₁.2.1, h₂.2.1])
    (fun g hg => ⟨h₁.2.2 g hg, h₂.2.2 g hg⟩) f e
  exact key

end TightTranslation

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum.TightTranslation in
theorem tightTranslationRingConditions (hFormalFlowExtends : FormalFlowExtendsToGauss k Ω) (hAF : FormalFlowRadiusProperties k Ω) (hSA : ScaledCoeffsInChartOfStable k Ω)
    (hUnitScaledCoeff : HasUnitScaledCoeffOfMonomialWitness k Ω) :
    TightTranslationRingConditions k Ω := by
  intro _ _ _ hB K A N a z jp Φ s u r C Φ' hGa hr hGu hAx hz hzf hCz hwit hΦ1 hΦ2 hstab hden _hCu
    A' hA'
  have hGuK : IsGaussTuple (normValuation Ω) K.val u r := MonomialElements.isGaussTuple_of_le (le_sup_left : K ≤ adjoinTuple K a) hGu
  obtain ⟨Ap, hApExt, hApth, -, hApSg, -, hApFam⟩ := hFormalFlowExtends hB K A s u r hr hGuK
  have hGaU : IsGaussTuple (normValuation Ω) (adjoinTuple K u).val a 1 := MonomialElements.isGaussTuple_adjoinTuple_swap hGa hGu
  have hzn : ‖z‖ < 1 := by
    have h : ‖z‖₊ < 1 := hz ▸ lt_of_le_of_lt (min_le_left _ _) A.cap_lt
    exact_mod_cast h
  obtain ⟨f0, hf0, -⟩ := hzf
  have hΦp : IsFormalFlowFamily Ap z jp Φ' := hApFam N a z jp Φ Φ' hGaU hAx ⟨f0, hf0⟩ hzn hΦ1 hΦ2
  have hFix : Ap.IsNormNonincreasingOnDisc ‖z‖₊ := by rw [hz, ← hApth]; exact (hAF hB (adjoinTuple K u) Ap).1
  obtain ⟨B, hBaff, hBSg⟩ := A.Sg_aff
  have hBu : IsAffineModel (normValuation Ω) (adjoinTuple K u) (B ⊔ Algebra.adjoin k (Set.range u)) :=
    ChartCast.isAffineModel_adjoinTuple hB hBaff u (fun i => by rw [← FlowStabilizationCorankZero.normValuation_apply, hGu.1 i]; exact (hr i).2)
  have hDen := hden B hBaff hBSg
  have hSgC : (A.Sg : Set Ω) ⊆ C.R := by
    rw [hBSg]; exact FlowStabilizationCorankZero.localizationAtCenter_subset_localRing C (le_sup_left.trans hDen.1)
  have hApSgC : (Ap.Sg : Set Ω) ⊆ C.R := by
    rw [hApSg]
    have hle : A.Sg ⊔ Algebra.adjoin k (Set.range u) ≤ C.R :=
      sup_le (fun x hx => hSgC hx) (le_sup_right.trans hDen.1)
    exact FlowStabilizationCorankZero.localizationAtCenter_subset_localRing C hle
  have hBA : B ≤ A.Sg := fun y hy => by
    rw [← SetLike.mem_coe, hBSg]; exact FlowStabilizationCorankZero.subset_localizationAtCenter B hy
  have hA0 : ((B ⊔ Algebra.adjoin k (Set.range u) : Subalgebra k Ω) : Set Ω) ⊆ Ap.Sg := by
    rw [hApSg]
    intro x hx
    exact FlowStabilizationCorankZero.subset_localizationAtCenter _ (sup_le_sup_right hBA _ hx)
  have hzC : z ∈ C.R := FlowStabilizationCorankZero.mem_localRing_of_isAdaptedMonomial hCz hzn.le
  have hα : ScaledCoeffsInChart Ap C z :=
    hSA hB (adjoinTuple K u) N a Ap z jp Φ' C hGaU hΦp hFix hstab ⟨_, hBu, hA0, hDen⟩ hApSgC hzC hzn
  have hco : ∀ f e, A'.coeff e f = Ap.coeff e f := coeff_eq_of_extendsTo hA' hApExt
  refine ⟨FlowStabilizationCorankZero.scaledCoeffsInChart_congr hco hα, fun _ => ?_⟩
  obtain ⟨f, e, he, -, hfe, hfM, hcoM⟩ := hwit
  have hcoe : Ap.coeff e (inclusion le_sup_left f) = A.coeff e f := hApExt.2.1 f e
  refine FlowStabilizationCorankZero.hasUnitScaledCoeff_congr hco (hUnitScaledCoeff (adjoinTuple K u) Ap C z hα (inclusion le_sup_left f) e he hfM ?_ ?_)
  · rw [hcoe]; exact (hCz.1.pow e).mul hcoM
  · rw [hcoe]
    have h1 : ‖z ^ e * A.coeff e f‖₊ = ‖(f : Ω)‖₊ := by
      rw [nnnorm_mul, nnnorm_pow, hz, mul_comm]; exact hfe
    rw [← coe_nnnorm, ← coe_nnnorm, h1]
    rfl

end PushedInductionDatum
end Desingularization.SemistableReduction.FormalFlows
