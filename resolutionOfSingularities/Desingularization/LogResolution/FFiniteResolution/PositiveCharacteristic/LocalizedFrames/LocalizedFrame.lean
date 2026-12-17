import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.OrderCalculus
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.FamilyHypotheses
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace ExistsLocalization
variable {k : Type u} [Field k]

theorem isLocalSubalgebra_of_mem (hB : BirationalSubalgebras.SubalgebraSpecProperties k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    {R : Subalgebra k K} (h : R ∈ W) : BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨⟨s, -, -, -, hs⟩, -⟩ := hW
  rw [hs] at h
  simp only [Set.mem_iUnion] at h
  obtain ⟨A, -, hA⟩ := h
  exact (hB.spec_iff.1 hA).1

theorem spanIn_spanIn_singleton {K : Type u} [Field K] [Algebra k K] {R₀ R : Subalgebra k K} (h : R₀ ≤ R) (g : K) :
    spanIn R (spanIn R₀ {g}) = spanIn R {g} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 fun x hx => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact Submodule.mem_span_singleton.2 ⟨⟨a, h a.2⟩, rfl⟩
  · exact Submodule.span_mono (Set.singleton_subset_iff.2 (Submodule.mem_span_singleton_self g))

theorem pullback_congr {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J J' : IdealSheaf k K}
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

theorem isOpenIn_self (hV : BirationalSubalgebras.VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) :
    IsOpenIn W W :=
  ⟨le_rfl, fun _ hR => hV.pt hW hR⟩

def transport {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F F' : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V)
    (hG : F'.G = F.G) (hπ : ∀ R ∈ V, pullback F'.X F'.π R = pullback F.X F.π R) : PresentationChain F' V where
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
      unfold monomials at this ⊢
      rw [hπ R ((m.chart i).2.1 hR)]
      exact this
  commT := c.commT
  blk := c.blk
  blk_le := c.blk_le
  comm := c.comm
  commB := c.commB
  abs := c.abs
  unit := by
    intro m hm R hR q hq hu
    have := c.unit m hm R hR q hq hu
    unfold IsLogSubmersive at this ⊢
    rw [hπ R hR]
    exact this
  rat := by
    intro m hm R hR q hq hu
    have := c.rat m hm R hR q hq hu
    unfold IsRationalAt monomials at this ⊢
    rw [hπ R hR]
    exact this

def localizedFrame (A : LocalizedFrame k) (V : BirationalSpace k A.K) (hVv : IsNormalSeparatedVariety V) (hinv : A.F.G.IsCoveredByGradedCharts V)
    (hQ : A.F.IsAdmissibleIdeal V (pullback A.F.X A.F.π))
    (hreg : ∀ R ∈ V, (1 : A.K) ∈ pullback A.F.X A.F.π R → IsLogRegular (pullback A.F.X A.F.π) R) : TorusVarietyWithBoundary k A.K A.j :=
  ⟨V, A.F.G, pullback A.F.X A.F.π, hVv, hinv, hQ.1, hQ.2.1, hreg⟩

end ExistsLocalization
