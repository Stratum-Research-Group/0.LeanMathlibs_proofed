import Desingularization.SemistableReduction.SncBlowups.MonomialIdealProperties
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.MonomialIdealLogTranslation
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.SingularLocusIdeals.PrincipalizationCalculus
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.monomialIdealProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hB : SubalgebraSpectrumProperties k)
    (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hM : NormalizedBlowupModelProperties k) (hK : CoeffPreservationProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.MonomialIdealProperties k := by
  intro A
  have sm := H.sm _ _ A.F
  have pe : ∀ R ∈ A.space, Desingularization.LogRegularModels.pullback A.space A.F.π R = A.F.π R := fun R hR => hI.pull_self A.F.var A.F.idl hR
  have iclAt : ∀ V J, Desingularization.LogRegularModels.IsOpenSubspace V A.space → A.F.G.IsCoveredByInvariantCharts V → (∀ R ∈ V, Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback A.space A.F.π) R) → A.F.IsAdmissibleIdeal V J →
      ∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal A.F.π J R → Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) R := by
    intro V J hV iV gV qJ R hR mJ
    obtain ⟨MI, -, hMI, -⟩ := H.mm _ _ A.F A.space V (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) sm hV iV gV (hM.qops sm hV qJ qJ).2.2.2.1
    have e := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.isTaylorCoeffIdeal_integralClosure_eq_of_isMonomialIdeal H hB hIc hK (hV.1 hR) (gV R hR) (hMI R hR).1 (isMonomialIdeal_congr_boundary (pe R (hV.1 hR)).symm mJ)
      (subset_of_isCoherentIdeal iV qJ.1 hR)
    exact isMonomialIdeal_congr_boundary (pe R (hV.1 hR)) (isMonomialIdeal_congr e (hMI R hR).2)
  refine ⟨fun V J hV iV gV qJ mJ R hR => iclAt V J hV iV
      (fun R hR => isLogRegular_of_eq (pe R (hV.1 hR)).symm (gV R hR)) qJ R hR (mJ R hR), ?_, ?_,
    fun R hR I J mI mJ => isMonomialIdeal_mul_add_pow (subset_of_isCoherentIdeal A.F.inv A.F.idl hR) mI mJ,
    fun J qJ R hR p => isMonomialIdeal_of_isPrincipalAt qJ hR p, fun R hR h1 => isRegularWithNormalCrossings_of_one_mem (A.F.reg R hR h1).some h1⟩
  · intro V V₀ J hV iV gV h0 i0 ne qJ mJ
    have gV' : ∀ R ∈ V, Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback A.space A.F.π) R := fun R hR => isLogRegular_of_eq (pe R (hV.1 hR)).symm (gV R hR)
    have h0X : Desingularization.LogRegularModels.IsOpenSubspace V₀ A.space := ⟨h0.1.trans hV.1, h0.2⟩
    obtain ⟨qb, eb⟩ := H.cu _ _ A.F A.space V₀ J sm h0X ne i0 qJ
    obtain ⟨MI, qM, hMI, -⟩ := H.mm _ _ A.F A.space V (Desingularization.LogRegularModels.extendByClosure V₀ J) sm hV iV gV' (isAdmissibleIdeal_of_subset hV.1 qb)
    have vV : Desingularization.LogRegularModels.IsNormalVariety V := H.ov _ _ _ A.F.var hV (ne.mono h0.1)
    have on0 : ∀ R' ∈ V₀, MI R' = J R' := fun R' hR' => by
      have := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.isTaylorCoeffIdeal_eq_of_isMonomialIdeal H (hV.1 (h0.1 hR')) (gV' R' (h0.1 hR')) (hMI R' (h0.1 hR')).1
        (isMonomialIdeal_congr (eb R' hR').symm (isMonomialIdeal_congr_boundary (pe R' (hV.1 (h0.1 hR'))).symm (mJ R' hR')))
      rw [this, eb R' hR']
    intro R hR
    have e : MI R = Desingularization.LogRegularModels.extendByClosure V₀ J R := by
      refine Set.Subset.antisymm (fun f hf => ⟨subset_of_isCoherentIdeal iV qM.1 hR hf, fun R' hR' le => ?_⟩) (fun f hf => ?_)
      · rw [← on0 R' hR', hI.gen vV qM.1 hR (h0.1 hR') le]; exact Submodule.subset_span hf
      · obtain ⟨c, τ, t0, tay, e⟩ := (hMI R hR).1
        rw [e]; refine Submodule.subset_span ⟨f, hf, 0, ?_⟩
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, t0]
    exact isMonomialIdeal_congr_boundary (pe R (hV.1 hR)) (isMonomialIdeal_congr e (hMI R hR).2)
  · intro J qJ R hR gR mJ
    obtain ⟨oG, iG, -⟩ := H.go _ _ A.F A.space sm
    have g' : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback A.space A.F.π) R := isLogRegular_of_eq (pe R hR).symm gR
    refine ⟨iclAt _ J oG iG (fun R h => h.2) (isAdmissibleIdeal_of_subset oG.1 qJ) R ⟨hR, g'⟩ mJ, fun R' hR' d => ?_⟩
    have mJ' := isMonomialIdeal_congr_boundary (pe R hR).symm mJ
    refine (H.ll _ _ A.F _ J R R' (isAdmissibleIdeal_top (F := A.F)) qJ (by rw [normalizedBlowup_top A.F H.nv]; exact hR) hR' d g'
      ⟨J R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback A.space A.F.π) R, Set.inter_subset_right, ?_⟩).1
    rw [hI.pull_self A.F.var qJ.1 hR]; exact mJ'
end Desingularization.SemistableReduction.SingularLocusIdeals
