import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.BallFamilyLocalSubalgebra
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ExistsBallFamily
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem exists_isReparametrization_isBallPresentation (hLogChartBallPresentationProps : LogChartBallPresentationProperties k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {T : K'} (hv : IsPureTranscendentalBasis i ![T]) (π : Desingularization.LogRegularModels.IdealSheaf k K) {y : Subalgebra k K} (hgood : Desingularization.LogRegularModels.IsLogRegular π y)
    (hPt : IsPoint y) (hπ : π y ⊆ y) (hne : ∃ f ∈ π y, f ≠ 0) {z : Subalgebra k K'} (hle : y.map i ≤ z) (hT : T ∈ z)
    {σ : Type} [Fintype σ] {x : σ → K} {ε : σ → Bool} {τ₀ : SeriesAlgHom k K σ} {p : LocalPresentation k K'} {e : Fin p.N ≃ σ}
    (hL : IsLogCoordSystem π y x ε τ₀) (hb : IsBallTranslation i x ε T p e) :
    ∃ p'', IsBallPresentation i π y ![T] T p'' ∧ ∃ c, IsReparametrization z c ∧ ∀ f, p.τ f = subst c (p''.τ f) := by
  have cy := hgood.some
  obtain ⟨τ₀', hL'⟩ := (hLogChartBallPresentationProps.pt π y cy hPt hπ hne).1
  obtain ⟨p'', e'', hb'', -, -⟩ := hLogChartBallPresentationProps.ex i T _ _ τ₀' hv hL'.move hL'.tr hL'.sep
  refine ⟨p'', (hLogChartBallPresentationProps.pres_iff i T π y p'').2 ⟨cy, e'', hb''⟩, ?_⟩
  exact hLogChartBallPresentationProps.rel i T π y z _ _ τ₀' x ε τ₀ p'' p e'' e hv hL' hL hb'' hb hle hT

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K}
  {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c : PresentationChain C C.X} {J' : Desingularization.LogRegularModels.IdealSheaf k B.K}

theorem adjoinedVar_mem (h : IsBallLocalization A B i T N s V C c J') (hCF : CubeProperties k) {z} (hz : z ∈ C.X) : T ∈ z := by
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := h.loc.op.1 hz
  exact hdom.1 (((hCF A B i Unit (fun _ => T) (fun _ => N) h.cube).2.2.2.2.2.1 ()).2 R hR).1

theorem isNormalVariety_normalizedBlowup (h : IsBallLocalization A B i T N s V C c J') (hNormalizedBlowupChart : NormalizedBlowupChartDescription k) : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space s) :=
  (hNormalizedBlowupChart.var A.F.var h.st.1.1).1

theorem isOpenIn_self (h : IsBallLocalization A B i T N s V C c J') : Desingularization.LogRegularModels.IsOpenSubspace V V :=
  ⟨subset_rfl, fun R hR => let ⟨affineChart, h1, h2, h3⟩ := h.op.2 R hR; ⟨affineChart, h1, h2, h3⟩⟩

theorem liesOver_space (h : IsBallLocalization A B i T N s V C c J') : LiesOver V A.space := fun R hR => by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h.op.1 hR
  exact ⟨R0, hR0, hdom⟩

theorem isIdealSheaf_uniformizerIdeal (h : IsBallLocalization A B i T N s V C c J') (hCoherentIdealProperties : CoherentIdealProperties k) : Desingularization.LogRegularModels.IsCoherentIdeal V A.uniformizerIdeal :=
  (hCoherentIdealProperties.pull_idl A.F.var (isOpenIn_self h) (liesOver_space h) A.F.idl).1

theorem isPoint_uniformizerIdeal_le_and_ne_zero (h : IsBallLocalization A B i T N s V C c J') (hCoherentIdealProperties : CoherentIdealProperties k) {y} (hy : y ∈ V) :
    IsPoint y ∧ A.uniformizerIdeal y ⊆ y ∧ ∃ f ∈ A.uniformizerIdeal y, f ≠ 0 := by
  obtain ⟨h1, -, T0, -, ⟨f, hf, hf0⟩, hT⟩ := hCoherentIdealProperties.at_pt (isOpenIn_self h) (isIdealSheaf_uniformizerIdeal h hCoherentIdealProperties) hy
  refine ⟨?_, h1, f, ?_, hf0⟩
  · obtain ⟨affineChart, hA0, hyA0, -⟩ := h.op.2 y hy
    exact ⟨affineChart, hA0, hyA0⟩
  · rw [hT]
    exact Submodule.subset_span hf

theorem isLocalSubalgebra_of_mem_space (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) {z} (hz : z ∈ C.X) : BirationalAlgebra.IsLocalSubalgebra z := by
  obtain ⟨A1, -, hzA1, -⟩ := hVar.pt C.var hz
  exact isLocalSubalgebra_of_mem_spec hB hzA1

def IsLocallyBall (i : A.K →ₐ[k] B.K) (T : B.K) (V : Desingularization.LogRegularModels.Model k A.K) (A' : Subalgebra k B.K) (p : LocalPresentation k B.K) : Prop :=
  ∀ R' ∈ Desingularization.LogRegularModels.spec A', ∀ y' ∈ V, Desingularization.LogRegularModels.Dominates R' (y'.map i) → ∃ (σ : Type) (_ : Fintype σ) (x : σ → A.K) (ε : σ → Bool)
    (τ₀ : SeriesAlgHom k A.K σ) (e : Fin p.N ≃ σ), IsLogCoordSystem A.uniformizerIdeal y' x ε τ₀ ∧ IsBallTranslation i x ε T p e

theorem preservesCoeffs_of_isLocallyBall (h : IsBallLocalization A B i T N s V C c J') (hB : SubalgebraSpectrumProperties k) (hCoherentIdealProperties : CoherentIdealProperties k) (hLogChartBallPresentationProps : LogChartBallPresentationProperties k)
    (hSA : CoeffSpanProperties k) (hCF : CubeProperties k)
    (H : ∀ z ∈ C.X, ∀ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i) → ∀ p, IsBallPresentation i A.uniformizerIdeal y ![T] T p → PreservesCoeffs p.τ z)
    {A' : Subalgebra k B.K} (hA'X : Desingularization.LogRegularModels.spec A' ⊆ C.X) {p : LocalPresentation k B.K} (hP : IsLocallyBall i T V A' p) :
    PreservesCoeffs p.τ A' := by
  intro f hf d
  refine hB.mem_local.2 fun R' hR' => ?_
  obtain ⟨y', hy', hdom⟩ := h.ov R' (hA'X hR')
  obtain ⟨σ, _, x, ε, τ₀, e, hL, hb⟩ := hP R' hR' y' hy' hdom
  obtain ⟨hPt, hπ, hne⟩ := isPoint_uniformizerIdeal_le_and_ne_zero h hCoherentIdealProperties hy'
  obtain ⟨p'', hbp, c, hc, heq⟩ := exists_isReparametrization_isBallPresentation hLogChartBallPresentationProps i (isPureTranscendentalBasis_of_isOneVariableCube h.cube) A.uniformizerIdeal (h.good y' hy') hPt hπ hne
    hdom.1 (adjoinedVar_mem h hCF (hA'X hR')) hL hb
  have hk := H R' (hA'X hR') y' hy' hdom p'' hbp f (le_of_mem_spec hB hR' hf)
  rw [heq]
  have : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R' {1}) (p''.τ f) := fun d => mem_spanIn_one_iff.2 (hk d)
  exact mem_spanIn_one_iff.1 (hSA.coefIn_subst hc.1 this d)
end
end Desingularization.SemistableReduction.BallFamilies.ExistsBallFamily
