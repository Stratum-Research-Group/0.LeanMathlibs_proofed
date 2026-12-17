import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
import Desingularization.SemistableReduction.LocalDominatingModels.FamilyResults
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsLocalization
variable {k : Type u} [Field k]

theorem isLocalSubalgebra_of_mem_isNormalVariety (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    {R : Subalgebra k K} (h : R ∈ W) : BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨⟨s, -, -, -, hs⟩, -⟩ := hW
  rw [hs] at h
  simp only [Set.mem_iUnion] at h
  obtain ⟨A, -, hA⟩ := h
  exact (hB.spec_iff.1 hA).1

theorem spanIn_spanIn_singleton {K : Type u} [Field K] [Algebra k K] {R₀ R : Subalgebra k K} (h : R₀ ≤ R) (g : K) :
    Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R₀ {g}) = Desingularization.LogRegularModels.spanIn R {g} := by
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 fun x hx => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact Submodule.mem_span_singleton.2 ⟨⟨a, h a.2⟩, rfl⟩
  · exact Submodule.span_mono (Set.singleton_subset_iff.2 (Submodule.mem_span_singleton_self g))

theorem pull_congr {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {J J' : Desingularization.LogRegularModels.IdealSheaf k K}
    (h : ∀ R ∈ W, J R = J' R) : Desingularization.LogRegularModels.pullback W J = Desingularization.LogRegularModels.pullback W J' := by
  funext R'
  unfold Desingularization.LogRegularModels.pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem isOpenSubspace_self (hV : BirationalAlgebra.NormalVarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) :
    Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨le_rfl, fun _ hR => hV.pt hW hR⟩

def transport {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F F' : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V)
    (hG : F'.G = F.G) (hπ : ∀ R ∈ V, Desingularization.LogRegularModels.pullback F'.X F'.π R = Desingularization.LogRegularModels.pullback F.X F.π R) : PresentationChain F' V where
  tor := c.tor
  isTor := by rw [hG]; exact c.isTor
  M := c.M
  πst := by
    intro m hm R hR p hp f hf
    rw [hπ R hR] at hf ⊢
    exact c.πst m hm R hR p hp f hf
  rad := by
    intro m hm i
    rcases c.rad m hm i with h | h
    · exact Or.inl h
    · refine Or.inr fun R hR => ?_
      have := h R hR
      unfold Desingularization.LogRegularModels.monomials at this ⊢
      rw [hπ R ((m.chart i).2.1 hR)]
      exact this
  commT := c.commT
  comm := c.comm
  unit := by
    intro m hm R hR q hq hu
    have := c.unit m hm R hR q hq hu
    unfold IsLogSubmersive at this ⊢
    rw [hπ R hR]
    exact this

def localizedFrame (A : LocalizedFrame k) (V : Desingularization.LogRegularModels.Model k A.K) (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hinv : A.F.G.IsCoveredByInvariantCharts V)
    (hQ : A.F.IsAdmissibleIdeal V (Desingularization.LogRegularModels.pullback A.F.X A.F.π))
    (hreg : ∀ R ∈ V, (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.F.X A.F.π R → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R) : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j :=
  ⟨V, A.F.G, Desingularization.LogRegularModels.pullback A.F.X A.F.π, hVv, hinv, hQ.1, hQ.2.1, hreg⟩

end ExistsLocalization
