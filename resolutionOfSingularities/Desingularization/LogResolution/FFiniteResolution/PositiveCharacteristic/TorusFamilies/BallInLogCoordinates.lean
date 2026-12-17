import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DominationSpectrum
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsBallFamily
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_isBallPresentation_isReparametrization (hBallTranslationProperties : BallTranslationProperties k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {T : K'} (hv : IsAlgIndepGenerators i ![T]) (π : IdealSheaf k K) {y : Subalgebra k K} (hgood : IsLogRegular π y)
    (hPt : IsPoint y) (hπ : π y ⊆ y) (hne : ∃ f ∈ π y, f ≠ 0) {z : Subalgebra k K'} (hle : y.map i ≤ z) (hT : T ∈ z)
    {σ : Type} [Fintype σ] {x : σ → K} {ε : σ → Bool} {τ₀ : PowerSeriesHom k K σ} {p : LocalPresentation k K'} {e : Fin p.N ≃ σ}
    (hL : IsLogCoordinateSystem π y x ε τ₀) (hb : IsBallTranslation i x ε T p e) :
    ∃ p'', IsBallPresentation i π y ![T] T p'' ∧ ∃ c, IsReparametrization z c ∧ ∀ f, p.τ f = subst c (p''.τ f) := by
  have cy := hgood.some
  obtain ⟨τ₀', hL'⟩ := (hBallTranslationProperties.pt π y cy hPt hπ hne).1
  obtain ⟨p'', e'', hb'', -, -⟩ := hBallTranslationProperties.ex i T _ _ τ₀' hv hL'.move hL'.tr hL'.sep
  refine ⟨p'', (hBallTranslationProperties.pres_iff i T π y p'').2 ⟨cy, e'', hb''⟩, ?_⟩
  exact hBallTranslationProperties.rel i T π y z _ _ τ₀' x ε τ₀ p'' p e'' e hv hL' hL hb'' hb hle hT

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}

theorem T_mem_of_mem_space (h : IsBallLocalization A B i T N s V C c J') (hCF : CubeProperties k) {z} (hz : z ∈ C.X) : T ∈ z := by
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := h.loc.op.1 hz
  exact hdom.1 (((hCF A B i Unit (fun _ => T) (fun _ => N) h.cube).2.2.2.2.2.1 ()).2 R hR).1

theorem isNormalSeparatedVariety_normalizedBlowup (h : IsBallLocalization A B i T N s V C c J') (hNormalizedBlowupProperties : NormalizedBlowupProperties k) : IsNormalSeparatedVariety (normalizedBlowup A.space s) :=
  (hNormalizedBlowupProperties.var A.F.var h.st.1.1).1

theorem isOpenIn_self (h : IsBallLocalization A B i T N s V C c J') : IsOpenIn V V :=
  ⟨subset_rfl, fun R hR => let ⟨affineChart, h1, h2, h3⟩ := h.op.2 R hR; ⟨affineChart, h1, h2, h3⟩⟩

theorem liesOver_space (h : IsBallLocalization A B i T N s V C c J') : LiesOver V A.space := fun R hR => by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h.op.1 hR
  exact ⟨R0, hR0, hdom⟩

theorem isCoherentIdeal_boundaryIdeal (h : IsBallLocalization A B i T N s V C c J') (hIdealSheafProperties : IdealSheafProperties k) : IsCoherentIdeal V A.boundaryIdeal :=
  (hIdealSheafProperties.pull_idl A.F.var (isOpenIn_self h) (liesOver_space h) A.F.idl).1

theorem isPoint_and_boundaryIdeal_nontrivial_of_mem (h : IsBallLocalization A B i T N s V C c J') (hIdealSheafProperties : IdealSheafProperties k) {y} (hy : y ∈ V) :
    IsPoint y ∧ A.boundaryIdeal y ⊆ y ∧ ∃ f ∈ A.boundaryIdeal y, f ≠ 0 := by
  obtain ⟨h1, -, T0, -, ⟨f, hf, hf0⟩, hT⟩ := hIdealSheafProperties.at_pt (isOpenIn_self h) (isCoherentIdeal_boundaryIdeal h hIdealSheafProperties) hy
  refine ⟨?_, h1, f, ?_, hf0⟩
  · obtain ⟨affineChart, hA0, hyA0, -⟩ := h.op.2 y hy
    exact ⟨affineChart, hA0, hyA0⟩
  · rw [hT]
    exact Submodule.subset_span hf

theorem isLocalSubalgebra_of_mem_space (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) {z} (hz : z ∈ C.X) : BirationalSubalgebras.IsLocalSubalgebra z := by
  obtain ⟨A1, -, hzA1, -⟩ := hVar.pt C.var hz
  exact isLocalSubalgebra_of_mem_spec hB hzA1

def IsBallInLogCoords (i : A.K →ₐ[k] B.K) (T : B.K) (V : BirationalSpace k A.K) (A' : Subalgebra k B.K) (p : LocalPresentation k B.K) : Prop :=
  ∀ R' ∈ spec A', ∀ y' ∈ V, Dominates R' (y'.map i) → ∃ (σ : Type) (_ : Fintype σ) (x : σ → A.K) (ε : σ → Bool)
    (τ₀ : PowerSeriesHom k A.K σ) (e : Fin p.N ≃ σ), IsLogCoordinateSystem A.boundaryIdeal y' x ε τ₀ ∧ IsBallTranslation i x ε T p e

theorem preserves_of_isBallInLogCoords (h : IsBallLocalization A B i T N s V C c J') (hB : SubalgebraSpecProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hBallTranslationProperties : BallTranslationProperties k)
    (hSA : PowerSeriesMapProperties k) (hCF : CubeProperties k)
    (H : ∀ z ∈ C.X, ∀ y ∈ V, Dominates z (y.map i) → ∀ p, IsBallPresentation i A.boundaryIdeal y ![T] T p → Preserves p.τ z)
    {A' : Subalgebra k B.K} (hA'X : spec A' ⊆ C.X) {p : LocalPresentation k B.K} (hP : IsBallInLogCoords i T V A' p) :
    Preserves p.τ A' := by
  intro f hf d
  refine hB.mem_local.2 fun R' hR' => ?_
  obtain ⟨y', hy', hdom⟩ := h.ov R' (hA'X hR')
  obtain ⟨σ, _, x, ε, τ₀, e, hL, hb⟩ := hP R' hR' y' hy' hdom
  obtain ⟨hPt, hπ, hne⟩ := isPoint_and_boundaryIdeal_nontrivial_of_mem h hIdealSheafProperties hy'
  obtain ⟨p'', hbp, c, hc, heq⟩ := exists_isBallPresentation_isReparametrization hBallTranslationProperties i (isAlgIndepGenerators_of_cube h.cube) A.boundaryIdeal (h.good y' hy') hPt hπ hne
    hdom.1 (T_mem_of_mem_space h hCF (hA'X hR')) hL hb
  have hk := H R' (hA'X hR') y' hy' hdom p'' hbp f (le_of_mem_spec hB hR' hf)
  rw [heq]
  have : HasCoeffsIn (spanIn R' {1}) (p''.τ f) := fun d => mem_spanIn_singleton_one_iff.2 (hk d)
  exact mem_spanIn_singleton_one_iff.1 (hSA.coefIn_subst hc.1 this d)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsBallFamily
