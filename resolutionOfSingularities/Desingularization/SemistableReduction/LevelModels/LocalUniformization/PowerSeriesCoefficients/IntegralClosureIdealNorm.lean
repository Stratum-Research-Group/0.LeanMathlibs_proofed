import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionBlowupConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionRankConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CodimZeroMonomialBound
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def MonomialValuationBound : Prop := ∀ (A : LocalizedFrame vk), A.CodimLE 0 → ∀ s J, A.IsStableIdeal s → A.IsStableIdeal J → ∀ w ∈ A.F.tube A.variety, ∀ R,
  IsCenterOnModel A.F s w R → HasLogCoordinates A.boundaryIdeal R → ∀ MI : IdealSheaf vk A.K, A.F.IsAdmissibleIdeal {R ∈ normalizedBlowup A.variety s | HasLogCoordinates A.boundaryIdeal R} MI →
  (∀ R' ∈ {R ∈ normalizedBlowup A.variety s | HasLogCoordinates A.boundaryIdeal R}, IsLogDerivativeClosure A.boundaryIdeal (pullback A.variety J) MI R' ∧ IsMonomialIdeal A.boundaryIdeal MI R') →
  ∀ μ ∈ MI R ∩ monomials A.boundaryIdeal R, w.v μ ≤ A.idealNorm J w

variable {vk}
theorem hasTaylor_mono {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf vk K} {R : Subalgebra vk.integer K}
    {P Q : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop} (h : HasLogTaylorExpansion π R P)
    (hPQ : ∀ σ τ, P σ τ → Q σ τ) : HasLogTaylorExpansion π R Q := by
  obtain ⟨c, τ, h0, hT, hP⟩ := h
  exact ⟨c, τ, h0, hT, hPQ _ _ hP⟩

theorem apply_subset_apply_of_isLogDerivativeClosure {K : Type u} [Field K] [Algebra k K] {π I MI : IdealSheaf vk K} {R : Subalgebra vk.integer K}
    (h : IsLogDerivativeClosure π I MI R) : I R ⊆ MI R := by
  obtain ⟨c, τ, h0, -, hM⟩ := h
  intro f hf
  rw [hM]
  apply Submodule.subset_span
  refine ⟨f, hf, 0, ?_⟩
  rw [coeff_zero_eq_constantCoeff_apply, h0]

theorem idealNorm_nonneg {K : Type u} [Field K] [Algebra k K] (W : ModelSpace vk K) (J : IdealSheaf vk K) (w : SeminormPoint vk K) :
    0 ≤ idealNorm W J w := by
  unfold idealNorm
  apply Real.sSup_nonneg
  rintro t ⟨R, -, -, f, -, rfl⟩
  exact w.nonneg f

variable (vk)
theorem codimZero_of_monomialBound (hB : MonomialValuationBound vk) (hGO : GoodLocusIsOpen vk) (hPQ : PullbackIsAdmissibleIdeal vk) (hMM : LogDerivativeClosureMonomial vk)
    (hMS : MonomialIdealTaylorBounded vk) : StableIdealsRelatedOfCodimZero vk := by
  intro A hcod s J hs hJ w hw hGd
  obtain ⟨R, ⟨hRW, hwR⟩, hgood⟩ := hGd
  have hMW : A.F.IsAdmissibleBlowup (normalizedBlowup A.F.X s) := ⟨s, hs.1, rfl⟩
  obtain ⟨hGW, hGinv, -⟩ := hGO A.K A.j A.F (normalizedBlowup A.F.X s) hMW
  have hJG := hPQ A.K A.j A.F (normalizedBlowup A.F.X s) {R ∈ normalizedBlowup A.F.X s | HasLogCoordinates (pullback A.F.X A.F.π) R} J hMW hGW hJ.1
  obtain ⟨MI, hMIq, hMI, -⟩ := hMM A.K A.j A.F (normalizedBlowup A.F.X s) {R ∈ normalizedBlowup A.F.X s | HasLogCoordinates (pullback A.F.X A.F.π) R}
    (pullback A.F.X J) hMW hGW hGinv (fun R hR => hR.2) hJG
  have hRG : R ∈ {R ∈ normalizedBlowup A.F.X s | HasLogCoordinates (pullback A.F.X A.F.π) R} := ⟨hRW, hgood⟩
  obtain ⟨hIsLogDerivativeClosure, hMono⟩ := hMI R hRG
  have hbd := hB A hcod s J hs hJ w hw R ⟨hRW, hwR⟩ hgood MI hMIq hMI
  have hsee := (hMS A.K A.j A.F (normalizedBlowup A.F.X s) R (MI R ∩ monomials (pullback A.F.X A.F.π) R) hMW hRW hgood
    Set.inter_subset_right).2 w hw hwR (A.idealNorm J w) (idealNorm_nonneg _ _ _) hbd
  refine ⟨R, hRW, hwR, hasTaylor_mono hsee ?_⟩
  intro σ τ hτ f hf
  apply hτ
  rw [← hMono]
  exact apply_subset_apply_of_isLogDerivativeClosure hIsLogDerivativeClosure hf

theorem toFun_le_idealNorm_of_mem_integralClosure (hV : CommutativeAlgebra.VarietyProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk) (hM : CommutativeAlgebra.ModelProperties vk) (hPt : CommutativeAlgebra.ValuationPointProperties vk) (hG : GaussNormProperties vk)
    (A : LocalizedFrame vk) {s J : IdealSheaf vk A.K} (hs : A.F.IsAdmissibleIdeal A.variety s) (hJ : IsCoherentIdealSheaf A.variety J) {w : A.Point} {z : Subalgebra vk.integer A.K}
    (hz : z ∈ normalizedBlowup A.variety s) (hw : w.HasCenter z) {μ : A.K} (hμ : μ ∈ integralClosureIdeal z (pullback A.variety J z)) (hμz : μ ∈ z) :
    w.v μ ≤ A.idealNorm J w := by
  have hMX := (hM.self A.F).1
  have hMs := hM.isModel_normalizedBlowup hMX hs
  obtain ⟨hVs, -, hMod, -⟩ := hM.var hMs
  have hoS : IsOpenSubspace (normalizedBlowup A.variety s) (normalizedBlowup A.variety s) := ⟨subset_rfl, fun R hR => hV.pt hVs hR⟩
  have hJs := (hI.pull_idl A.F.var hoS hMod.1 hJ).1
  obtain ⟨hsub, -, T, hT, ⟨f0, hf0, -⟩, hJT⟩ := hI.at_pt hoS hJs hz
  have hTz : T ⊆ z := fun x hx => hsub (by rw [hJT]; exact Submodule.subset_span hx)
  have h1 := (hPt.norm hVs hz hw hT ⟨f0, hf0⟩ hTz hJT).2
  have h2 := hPt.norm_pull A.F.var hVs hMod.1 hJ ⟨z, hz, hw⟩
  have hb : ∀ f ∈ pullback A.variety J z, w.v f ≤ A.idealNorm J w := fun f hf => by
    show w.v f ≤ idealNorm A.F.X J w
    rw [← h2]; exact h1 f hf
  exact (hG.span_le (hG.isBoundedMulSeminorm_toFun_of_hasCenter hw) hsub (idealNorm_nonneg _ _ _) hb).2 μ hμ hμz

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CodimZeroMonomialBound
