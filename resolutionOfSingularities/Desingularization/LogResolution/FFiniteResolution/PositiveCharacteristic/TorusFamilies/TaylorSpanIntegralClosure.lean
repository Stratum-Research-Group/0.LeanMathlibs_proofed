import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CubeFamily
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionUnderBlowup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankCodimension
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialValuationBound
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def MonomialValuationBound : Prop := ∀ (A : LocalizedFrame k), A.HasCodimLE 0 → ∀ s J, A.IsStable s → A.IsStable J → ∀ w ∈ A.F.tube A.space, ∀ R,
  IsCenterOnBlowup A.F s w R → IsLogRegular A.boundaryIdeal R → ∀ MI : IdealSheaf k A.K, A.F.IsAdmissibleIdeal {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R} MI →
  (∀ R' ∈ {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R}, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTaylorCoeffIdeal A.boundaryIdeal (pullback A.space J) MI R' ∧ IsMonomialIdeal A.boundaryIdeal MI R') →
  ∀ μ ∈ MI R ∩ monomials A.boundaryIdeal R, w.v μ ≤ A.idealNorm J w

variable {k}
theorem hasTaylor_mono {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {R : Subalgebra k K}
    {P Q : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop} (h : HasTaylorFamily π R P)
    (hPQ : ∀ σ τ, P σ τ → Q σ τ) : HasTaylorFamily π R Q := by
  obtain ⟨c, τ, h0, hT, hP⟩ := h
  exact ⟨c, τ, h0, hT, hPQ _ _ hP⟩

theorem apply_subset_apply_of_isLogDerivativeClosure {K : Type u} [Field K] [Algebra k K] {π I MI : IdealSheaf k K} {R : Subalgebra k K}
    (h : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTaylorCoeffIdeal π I MI R) : I R ⊆ MI R := by
  obtain ⟨c, τ, h0, -, hM⟩ := h
  intro f hf
  rw [hM]
  apply Submodule.subset_span
  refine ⟨f, hf, 0, ?_⟩
  rw [coeff_zero_eq_constantCoeff_apply, h0]

theorem idealNorm_nonneg {K : Type u} [Field K] [Algebra k K] (W : BirationalSpace k K) (J : IdealSheaf k K) (w : SeminormPoint k K) :
    0 ≤ idealNorm W J w := by
  unfold idealNorm
  apply Real.sSup_nonneg
  rintro t ⟨R, -, -, f, -, rfl⟩
  exact w.nonneg f

variable (k)
theorem of_bound (hB : MonomialValuationBound k) (hGO : GoodLocusIsOpen k) (hPQ : PullbackIsAdmissible k) (hMM : TaylorCoeffIdealMonomial k)
    (hMS : MonomialIdealSeen k) : DominatesOfCodimZero k := by
  intro A hcod s J hs hJ w hw hGd
  obtain ⟨R, ⟨hRW, hwR⟩, hgood⟩ := hGd
  have hMW : A.F.IsNormalizedBlowup (normalizedBlowup A.F.X s) := ⟨s, hs.1, rfl⟩
  obtain ⟨hGW, hGinv, -⟩ := hGO A.K A.j A.F (normalizedBlowup A.F.X s) hMW
  have hJG := hPQ A.K A.j A.F (normalizedBlowup A.F.X s) {R ∈ normalizedBlowup A.F.X s | IsLogRegular (pullback A.F.X A.F.π) R} J hMW hGW hJ.1
  obtain ⟨MI, hMIq, hMI, -⟩ := hMM A.K A.j A.F (normalizedBlowup A.F.X s) {R ∈ normalizedBlowup A.F.X s | IsLogRegular (pullback A.F.X A.F.π) R}
    (pullback A.F.X J) hMW hGW hGinv (fun R hR => hR.2) hJG
  have hRG : R ∈ {R ∈ normalizedBlowup A.F.X s | IsLogRegular (pullback A.F.X A.F.π) R} := ⟨hRW, hgood⟩
  obtain ⟨hMOf, hMono⟩ := hMI R hRG
  have hbd := hB A hcod s J hs hJ w hw R ⟨hRW, hwR⟩ hgood MI hMIq hMI
  have hsee := (hMS A.K A.j A.F (normalizedBlowup A.F.X s) R (MI R ∩ monomials (pullback A.F.X A.F.π) R) hMW hRW hgood
    Set.inter_subset_right).2 w hw hwR (A.idealNorm J w) (idealNorm_nonneg _ _ _) hbd
  refine ⟨R, hRW, hwR, hasTaylor_mono hsee ?_⟩
  intro σ τ hτ f hf
  apply hτ
  rw [← hMono]
  exact apply_subset_apply_of_isLogDerivativeClosure hMOf hf

theorem toFun_le_idealNorm_of_mem_integralClosure (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hPt : BirationalSubalgebras.ValuativePointProperties k) (hG : GaussNormProperties k)
    (A : LocalizedFrame k) {s J : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) (hJ : IsCoherentIdeal A.space J) {w : A.Point} {z : Subalgebra k A.K}
    (hz : z ∈ normalizedBlowup A.space s) (hw : w.HasCenterOn z) {μ : A.K} (hμ : μ ∈ integralClosureIdeal z (pullback A.space J z)) (hμz : μ ∈ z) :
    w.v μ ≤ A.idealNorm J w := by
  have hMX := (hM.self A.F).1
  have hMs := hM.isModel_normalizedBlowup hMX hs
  obtain ⟨hVs, -, hMod, -⟩ := hM.var hMs
  have hoS : IsOpenIn (normalizedBlowup A.space s) (normalizedBlowup A.space s) := ⟨subset_rfl, fun R hR => hV.pt hVs hR⟩
  have hJs := (hI.pull_idl A.F.var hoS hMod.1 hJ).1
  obtain ⟨hsub, -, T, hT, ⟨f0, hf0, -⟩, hJT⟩ := hI.at_pt hoS hJs hz
  have hTz : T ⊆ z := fun x hx => hsub (by rw [hJT]; exact Submodule.subset_span hx)
  have h1 := (hPt.norm hVs hz hw hT ⟨f0, hf0⟩ hTz hJT).2
  have h2 := hPt.norm_pull A.F.var hVs hMod.1 hJ ⟨z, hz, hw⟩
  have hb : ∀ f ∈ pullback A.space J z, w.v f ≤ A.idealNorm J w := fun f hf => by
    show w.v f ≤ idealNorm A.F.X J w
    rw [← h2]; exact h1 f hf
  exact (hG.span_le (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) hsub (idealNorm_nonneg _ _ _) hb).2 μ hμ hμz

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialValuationBound
