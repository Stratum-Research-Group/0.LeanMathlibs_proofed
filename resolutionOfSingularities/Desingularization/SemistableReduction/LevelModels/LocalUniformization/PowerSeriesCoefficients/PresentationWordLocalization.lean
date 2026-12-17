import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DominationMonotonicity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MonomialsPullback
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem mem_monomials_pullback_localization {B : LocalizedFrame vk} {C : EquivariantVarietyWithBoundary vk B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf vk B.K} (hloc : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsLocalization B.F C B.c c J')
    {z : Subalgebra vk.integer B.K} {m : B.K} (hm : m ∈ monomials (pullback B.F.X B.F.π) z) : m ∈ monomials (pullback C.X C.π) z := by
  apply monomials_anti _ hm
  intro x hx
  unfold pullback span at hx ⊢
  refine (Submodule.span_le.2 ?_) hx
  rintro f ⟨R, hR, hd, hf⟩
  rw [hloc.π_eq R hR] at hf
  exact pullback_mono_of_dominates _ _ hd hf

theorem map_mem_monomials_pullback (hV : CommutativeAlgebra.VarietyProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} (hc : IsCubeInOneVariable A B i T N)
    {y R : Subalgebra vk.integer A.K} (hR : R ∈ A.F.X) (hyR : Dominates y R) {z : Subalgebra vk.integer B.K}
    (hz : Dominates z (y.map (i.restrictScalars vk.integer))) (hlocz : CommutativeAlgebra.IsLocalSubalgebra z) {n : A.K} (hn : n ∈ monomials (pullback A.F.X A.F.π) y) :
    i n ∈ monomials (pullback B.F.X B.F.π) z := by
  apply CubeMonomials.mem_monomials_pullback_of_pullbackIdeal i A.F.X A.F.π B.F.X B.F.π hc.π_eq z (hz.1 ⟨n, hn.1, rfl⟩) ((map_ne_zero i).2 hn.2.1)
  intro R'' hR'' hd'' f hf
  have hzR := dominates_map_of_dominates i hz hyR
  obtain rfl := CubeMonomials.eq_of_dominates_map hV i hlocz hR hR'' hzR hd''
  have hfy : f ∈ pullback A.F.X A.F.π y := Submodule.subset_span ⟨R'', hR'', hyR, hf⟩
  exact CubeMonomials.map_mem_radical_singleton i y z hz.1 (hn.2.2 hfy)

theorem isPresentationWordAt_localization (hT : TorusPresentationProperties vk) {B : LocalizedFrame vk} {C : EquivariantVarietyWithBoundary vk B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf vk B.K}
    (hloc : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsLocalization B.F C B.c c J') {z : Subalgebra vk.integer B.K} (hz : z ∈ C.X) {l : List (LocalPresentation vk B.K)}
    (hl : B.c.IsPresentationWordAt z l) : c.IsPresentationWordAt z l := by
  obtain ⟨l', rfl, h2⟩ := hl
  have htor : c.tor = B.c.tor := by
    have h1 := c.isTor
    rw [hloc.G_eq] at h1
    exact hT.congr h1 B.c.isTor
  refine ⟨l', by rw [htor], ?_⟩
  have key : ∀ (M : List (PresentationFamily B.F.X)) (M' : List (PresentationFamily C.X)) (L : List (LocalPresentation vk B.K)),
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

theorem isPresentationWordAt_of_dominates (hCh : ChainProperties vk) {A : LocalizedFrame vk} {y R : Subalgebra vk.integer A.K} (hR : R ∈ A.F.X) (hy : CommutativeAlgebra.IsLocalSubalgebra y)
    (hyR : Dominates y R) {l : List (LocalPresentation vk A.K)} (hl : A.c.IsPresentationWordAt y l) : A.c.IsPresentationWordAt R l := by
  obtain ⟨l', rfl, h2⟩ := hl
  refine ⟨l', rfl, h2.imp ?_⟩
  intro m p hp
  rw [hCh.at_dom m A.F.var hR hy hyR] at hp
  exact hp
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MonomialsPullback
