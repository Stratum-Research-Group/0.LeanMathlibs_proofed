import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.CodimensionBound
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.CodimensionBound

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem presentationMovesConstantsByRadius_of_isAdaptedToChart (p : LocalPresentation k K) (A : Subalgebra k K) (h : p.IsAdaptedToChart A) : PresentationMovesConstantsByRadius p A := by
  intro x β
  obtain ⟨G, hG, he⟩ := h.2.2.2 x
  refine ⟨coeff β G, hG β, ?_⟩
  rw [he, coeff_C_mul, pow_one]

theorem expansion_algebraMap_of_isTorusPresentation {j : ℕ} (G : TorusGrading k K j) (p : LocalPresentation k K) (hp : IsTorusPresentation G p) (x : k) :
    p.τ (algebraMap k K x) = C (algebraMap k K x) := by
  obtain ⟨_, _, h, hl⟩ := hp
  have hx : algebraMap k K x ∈ G.pc 0 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (G.pc 0).smul_mem x G.one
  have key := hl 0 _ hx
  simpa using key

theorem chainMovesConstantsByRadius {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) : ChainMovesConstantsByRadius c :=
  ⟨expansion_algebraMap_of_isTorusPresentation F.G c.tor c.isTor, fun m _ i => presentationMovesConstantsByRadius_of_isAdaptedToChart _ _ (m.chart i).2.2.1⟩

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.CodimensionBound
