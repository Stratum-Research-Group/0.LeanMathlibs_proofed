import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NormalizedBlowupDomination
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PresentationsUnderDomination
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem mem_monomials_of_isLocalization {B : LocalizedFrame k} {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K} (hloc : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsLocalization B.F C B.c c J')
    {z : Subalgebra k B.K} {m : B.K} (hm : m ∈ monomials (pullback B.F.X B.F.π) z) : m ∈ monomials (pullback C.X C.π) z := by
  apply mem_monomials_of_subset _ hm
  intro x hx
  unfold pullback spanIn at hx ⊢
  refine (Submodule.span_le.2 ?_) hx
  rintro f ⟨R, hR, hd, hf⟩
  rw [hloc.π_eq R hR] at hf
  exact pullback_subset_of_dominates _ _ hd hf

theorem map_mem_monomials_of_isCubeOneVariable (hV : BirationalSubalgebras.VarietyProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} (hc : IsCubeOneVariable A B i T N)
    {y R : Subalgebra k A.K} (hR : R ∈ A.F.X) (hyR : Dominates y R) {z : Subalgebra k B.K}
    (hz : Dominates z (y.map i)) (hlocz : BirationalSubalgebras.IsLocalSubalgebra z) {n : A.K} (hn : n ∈ monomials (pullback A.F.X A.F.π) y) :
    i n ∈ monomials (pullback B.F.X B.F.π) z := by
  apply CubePullbackMonomials.mem_monomials_pull_of_forall_mem_radical i A.F.X A.F.π B.F.X B.F.π hc.π_eq z (hz.1 ⟨n, hn.1, rfl⟩) ((map_ne_zero i).2 hn.2.1)
  intro R'' hR'' hd'' f hf
  have hzR := dominates_map_of_dominates i hz hyR
  obtain rfl := CubePullbackMonomials.eq_of_dominates_map hV i hlocz hR hR'' hzR hd''
  have hfy : f ∈ pullback A.F.X A.F.π y := Submodule.subset_span ⟨R'', hR'', hyR, hf⟩
  exact CubePullbackMonomials.map_mem_radicalIn_singleton_of_map_le i y z hz.1 (hn.2.2 hfy)

theorem isPresentationWordAt_of_isLocalization (hT : TorusPresentationProperties k) {B : LocalizedFrame k} {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}
    (hloc : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsLocalization B.F C B.c c J') {z : Subalgebra k B.K} (hz : z ∈ C.X) {l : List (LocalPresentation k B.K)}
    (hl : B.c.IsPresentationWordAt z l) : c.IsPresentationWordAt z l := by
  obtain ⟨l', rfl, h2⟩ := hl
  have htor : c.tor = B.c.tor := by
    have h1 := c.isTor
    rw [hloc.G_eq] at h1
    exact hT.congr h1 B.c.isTor
  refine ⟨l', by rw [htor], ?_⟩
  have key : ∀ (M : List (PresentationFamily B.F.X)) (M' : List (PresentationFamily C.X)) (L : List (LocalPresentation k B.K)),
      List.Forall₂ (fun (m : PresentationFamily B.F.X) (m' : PresentationFamily C.X) => ∀ R ∈ C.X, m'.presentationsAt R = m.presentationsAt R) M M' →
      List.Forall₂ (fun (m : PresentationFamily B.F.X) p => p ∈ m.presentationsAt z) M L →
      List.Forall₂ (fun (m : PresentationFamily C.X) p => p ∈ m.presentationsAt z) M' L := by
    intro M
    induction M with
    | nil => intro M' L h1 h2; cases h1; cases h2; exact List.Forall₂.nil
    | cons a M ih =>
      intro M' L h1 h2
      cases h1 with
      | cons ha h1' =>
        cases h2 with
        | cons hb h2' =>
          exact List.Forall₂.cons (by rw [ha z hz]; exact hb) (ih _ _ h1' h2')
  exact key _ _ _ hloc.lifts h2

theorem isPresentationWordAt_of_dominates (hCh : ChainProperties k) {A : LocalizedFrame k} {y R : Subalgebra k A.K} (hR : R ∈ A.F.X) (hy : BirationalSubalgebras.IsLocalSubalgebra y)
    (hyR : Dominates y R) {l : List (LocalPresentation k A.K)} (hl : A.c.IsPresentationWordAt y l) : A.c.IsPresentationWordAt R l := by
  obtain ⟨l', rfl, h2⟩ := hl
  refine ⟨l', rfl, h2.imp ?_⟩
  intro m p hp
  rw [hCh.at_dom m A.F.var hR hy hyR] at hp
  exact hp
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PresentationsUnderDomination
