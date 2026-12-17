import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FamilyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace ExistsLocalization
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem isLocalRing_of_mem (hB : CommutativeAlgebra.SpecLocalizationProperties vk) {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} (hW : IsSeparatedVariety W)
    {R : Subalgebra vk.integer K} (h : R ∈ W) : CommutativeAlgebra.IsLocalSubalgebra R := by
  obtain ⟨⟨s, -, -, -, hs⟩, -⟩ := hW
  rw [hs] at h
  simp only [Set.mem_iUnion] at h
  obtain ⟨A, -, hA⟩ := h
  exact (hB.spec_iff.1 hA).1

theorem span_span_singleton_of_le {K : Type u} [Field K] [Algebra k K] {R₀ R : Subalgebra vk.integer K} (h : R₀ ≤ R) (g : K) :
    span R (span R₀ {g}) = span R {g} := by
  unfold span
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 fun x hx => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact Submodule.mem_span_singleton.2 ⟨⟨a, h a.2⟩, rfl⟩
  · exact Submodule.span_mono (Set.singleton_subset_iff.2 (Submodule.mem_span_singleton_self g))

theorem pullbackIdeal_congr {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J J' : IdealSheaf vk K}
    (h : ∀ R ∈ W, J R = J' R) : pullback W J = pullback W J' := by
  funext R'
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem isOpenSubspace_self (hV : CommutativeAlgebra.VarietyProperties vk) {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} (hW : IsSeparatedVariety W) :
    IsOpenSubspace W W :=
  ⟨le_rfl, fun _ hR => hV.pt hW hR⟩

def transport {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F F' : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V)
    (hG : F'.G = F.G) (hπ : ∀ R ∈ V, pullback F'.X F'.π R = pullback F.X F.π R) : PresentationChain F' V where
  tor := c.tor
  isTor := by rw [hG]; exact c.isTor
  M := c.M
  πst := by
    intro m hm R hR p hp f hf
    rw [hπ R hR] at hf ⊢
    exact c.πst m hm R hR p hp f hf
  rad := by
    intro m hm i R hR
    have := c.rad m hm i R hR
    unfold monomials at this ⊢
    rw [hπ R ((m.chart i).2.1 hR)]
    exact this
  commT := c.commT
  comm := c.comm
  unit := by
    intro m hm R hR q hq hu
    have := c.unit m hm R hR q hq hu
    unfold LogSubmersive at this ⊢
    rw [hπ R hR]
    exact this
  lev := c.lev

def localize (A : LocalizedFrame vk) (V : ModelSpace vk A.K) (hVv : IsSeparatedVariety V) (hinv : A.F.G.IsCoveredByHomogeneousCharts V)
    (hQ : A.F.IsAdmissibleIdeal V (pullback A.F.X A.F.π))
    (hreg : ∀ R ∈ V, (1 : A.K) ∈ pullback A.F.X A.F.π R → HasLogCoordinates (pullback A.F.X A.F.π) R)
    (hdom : ∀ R ∈ V, ∃ R₀ ∈ A.F.X, Dominates R R₀) : EquivariantVarietyWithBoundary vk A.K A.j :=
  ⟨V, A.F.G, pullback A.F.X A.F.π, hVv, hinv, hQ.1, hQ.2.1, hreg, A.F.ϖ, A.F.nrm, fun R hR => by
    obtain ⟨R₀, hR₀, hd⟩ := hdom R hR
    unfold pullback span
    apply congrArg (fun s : Submodule R A.K => (s : Set A.K))
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro g ⟨R', hR', hd', hg⟩
      rw [A.F.const R' hR'] at hg
      unfold span at hg
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hg
      exact Submodule.mem_span_singleton.2 ⟨⟨a, hd'.1 a.2⟩, rfl⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine Submodule.subset_span ⟨R₀, hR₀, hd, ?_⟩
      rw [A.F.const R₀ hR₀]
      exact Submodule.mem_span_singleton_self _⟩

end ExistsLocalization
