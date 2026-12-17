import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.BallFamilies
import Desingularization.SemistableReduction.SeriesFamilies.StableBlowupCodimConditions
import Desingularization.SemistableReduction.SeriesFamilies.CodimensionConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CodimensionZero
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def MonomialValuationLeNorm : Prop := ∀ (A : LocalizedFrame k), A.CodimLE 0 → ∀ s J, A.IsStable s → A.IsStable J → ∀ w ∈ A.F.tube A.space, ∀ R,
  IsCenterOnNormalizedBlowup A.F s w R → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R → ∀ MI : Desingularization.LogRegularModels.IdealSheaf k A.K, A.F.IsAdmissibleIdeal {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s | IsLogRegular A.uniformizerIdeal R} MI →
  (∀ R' ∈ {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s | IsLogRegular A.uniformizerIdeal R}, IsTaylorCoeffIdeal A.uniformizerIdeal (Desingularization.LogRegularModels.pullback A.space J) MI R' ∧ Desingularization.LogRegularModels.IsMonomialIdeal A.uniformizerIdeal MI R') →
  ∀ μ ∈ MI R ∩ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R, w.v μ ≤ A.idealNorm J w

variable {k}
theorem hasLogTaylorExpansion_mono {K : Type u} [Field K] [Algebra k K] {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    {P Q : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop} (h : HasLogTaylorExpansion π R P)
    (hPQ : ∀ σ τ, P σ τ → Q σ τ) : HasLogTaylorExpansion π R Q := by
  obtain ⟨c, τ, h0, hT, hP⟩ := h
  exact ⟨c, τ, h0, hT, hPQ _ _ hP⟩

theorem subset_of_isTaylorCoeffIdeal {K : Type u} [Field K] [Algebra k K] {π I MI : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (h : IsTaylorCoeffIdeal π I MI R) : I R ⊆ MI R := by
  obtain ⟨c, τ, h0, -, hM⟩ := h
  intro f hf
  rw [hM]
  apply Submodule.subset_span
  refine ⟨f, hf, 0, ?_⟩
  rw [coeff_zero_eq_constantCoeff_apply, h0]

theorem idealNorm_nonneg {K : Type u} [Field K] [Algebra k K] (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) (w : Desingularization.LogRegularModels.SeminormPoint k K) :
    0 ≤ Desingularization.LogRegularModels.idealNorm W J w := by
  unfold Desingularization.LogRegularModels.idealNorm
  apply Real.sSup_nonneg
  rintro t ⟨R, -, -, f, -, rfl⟩
  exact w.nonneg f

variable (k)
theorem detectsOfCodimZero_of_monomialValuationLeNorm (hB : MonomialValuationLeNorm k) (hGO : GoodLocusIsOpen k) (hPQ : PullbackIsQuasiCoherent k) (hMM : TaylorCoeffIdealMonomial k)
    (hMS : MonomialIdealBoundsTaylor k) : DetectsOfCodimZero k := by
  intro A hcod s J hs hJ w hw hGd
  obtain ⟨R, ⟨hRW, hwR⟩, hgood⟩ := hGd
  have hMW : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) := ⟨s, hs.1, rfl⟩
  obtain ⟨hGW, hGinv, -⟩ := hGO A.K A.j A.F (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) hMW
  have hJG := hPQ A.K A.j A.F (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.F.X s | IsLogRegular (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R} J hMW hGW hJ.1
  obtain ⟨MI, hMIq, hMI, -⟩ := hMM A.K A.j A.F (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.F.X s | IsLogRegular (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R}
    (Desingularization.LogRegularModels.pullback A.F.X J) hMW hGW hGinv (fun R hR => hR.2) hJG
  have hRG : R ∈ {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.F.X s | IsLogRegular (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R} := ⟨hRW, hgood⟩
  obtain ⟨hMOf, hMono⟩ := hMI R hRG
  have hbd := hB A hcod s J hs hJ w hw R ⟨hRW, hwR⟩ hgood MI hMIq hMI
  have hsee := (hMS A.K A.j A.F (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) R (MI R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R) hMW hRW hgood
    Set.inter_subset_right).2 w hw hwR (A.idealNorm J w) (idealNorm_nonneg _ _ _) hbd
  refine ⟨R, hRW, hwR, hasLogTaylorExpansion_mono hsee ?_⟩
  intro σ τ hτ f hf
  apply hτ
  rw [← hMono]
  exact subset_of_isTaylorCoeffIdeal hMOf hf

theorem valuation_le_idealNorm_of_mem_integralClosure (hV : BirationalAlgebra.NormalVarietyProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hPt : BirationalAlgebra.SeminormPointProperties k) (hG : GaussNormProperties k)
    (A : LocalizedFrame k) {s J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J) {w : A.Point} {z : Subalgebra k A.K}
    (hz : z ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s) (hw : w.HasCenter z) {μ : A.K} (hμ : μ ∈ Desingularization.LogRegularModels.integralClosureIdeal z (Desingularization.LogRegularModels.pullback A.space J z)) (hμz : μ ∈ z) :
    w.v μ ≤ A.idealNorm J w := by
  have hMX := (hM.self A.F).1
  have hMs := hM.isModel_blowup hMX hs
  obtain ⟨hVs, -, hMod, -⟩ := hM.var hMs
  have hoS : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.LogRegularModels.normalizedBlowup A.space s) := ⟨subset_rfl, fun R hR => hV.pt hVs hR⟩
  have hJs := (hI.pull_idl A.F.var hoS hMod.1 hJ).1
  obtain ⟨hsub, -, T, hT, ⟨f0, hf0, -⟩, hJT⟩ := hI.at_pt hoS hJs hz
  have hTz : T ⊆ z := fun x hx => hsub (by rw [hJT]; exact Submodule.subset_span hx)
  have h1 := (hPt.norm hVs hz hw hT ⟨f0, hf0⟩ hTz hJT).2
  have h2 := hPt.norm_pull A.F.var hVs hMod.1 hJ ⟨z, hz, hw⟩
  have hb : ∀ f ∈ Desingularization.LogRegularModels.pullback A.space J z, w.v f ≤ A.idealNorm J w := fun f hf => by
    show w.v f ≤ Desingularization.LogRegularModels.idealNorm A.F.X J w
    rw [← h2]; exact h1 f hf
  exact (hG.span_le (hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hw) hsub (idealNorm_nonneg _ _ _) hb).2 μ hμ hμz

end Desingularization.SemistableReduction.BallFamilies.CodimensionZero
