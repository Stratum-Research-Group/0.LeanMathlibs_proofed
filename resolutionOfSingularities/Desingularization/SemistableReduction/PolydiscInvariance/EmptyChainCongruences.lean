import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.GaussPointsOfGaussExtensions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CubeGaussPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pullback_congr {W : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) : Desingularization.LogRegularModels.pullback W I = Desingularization.LogRegularModels.pullback W J := by
  funext S
  unfold Desingularization.LogRegularModels.pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem idealNorm_congr {W : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) (w : Desingularization.LogRegularModels.SeminormPoint k K) :
    Desingularization.LogRegularModels.idealNorm W I w = Desingularization.LogRegularModels.idealNorm W J w := by
  unfold Desingularization.LogRegularModels.idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, h R hR ▸ hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, (h R hR).symm ▸ hf, rfl⟩

theorem isAdmissibleIdeal_congr {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K} (hI : F.IsAdmissibleIdeal W I)
    (h : ∀ R ∈ W, I R = J R) : F.IsAdmissibleIdeal W J := by
  refine ⟨fun A hA hAW => ?_, fun A hA hAi hAW => ?_, fun R hR => ?_⟩
  · obtain ⟨S, hS, hSA, hne, hJ⟩ := hI.1 A hA hAW
    exact ⟨S, hS, hSA, hne, fun R hR => (h R (hAW hR)).symm.trans (hJ R hR)⟩
  · obtain ⟨S, hSA, hhom, hJ⟩ := hI.2.1 A hA hAi hAW
    exact ⟨S, hSA, hhom, fun R hR => (h R (hAW hR)).symm.trans (hJ R hR)⟩
  · rw [← h R hR]
    exact hI.2.2 R hR

theorem modelBoundsTaylorNorm_congr [Desingularization.PerfectBaseField k] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s I J : Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ F.X, I R = J R)
    (w : Desingularization.LogRegularModels.SeminormPoint k K) : ModelBoundsTaylorNorm F s I w ↔ ModelBoundsTaylorNorm F s J w := by
  unfold ModelBoundsTaylorNorm
  rw [pullback_congr h, idealNorm_congr h]

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) :
    r * x ∈ Desingularization.LogRegularModels.spanIn R S := by
  have : (⟨r, hr⟩ : R) • x ∈ Submodule.span R S := Submodule.smul_mem _ _ hx
  exact this

theorem mulIdeal_principalIdeal_apply (R : Subalgebra k K) (a b : K) : mulIdeal (principalIdeal a) (principalIdeal b) R = principalIdeal (a * b) R := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn_of_subset
    rintro x ⟨x1, hx1, x2, hx2, rfl⟩
    obtain ⟨r1, hr1, rfl⟩ := mem_spanIn_singleton.1 hx1
    obtain ⟨r2, hr2, rfl⟩ := mem_spanIn_singleton.1 hx2
    exact mem_spanIn_singleton.2 ⟨r1 * r2, R.mul_mem hr1 hr2, by ring⟩
  · apply spanIn_subset_spanIn_of_subset
    rintro x rfl
    exact subset_spanIn R _ ⟨a, subset_spanIn R _ rfl, b, subset_spanIn R _ rfl, rfl⟩

theorem principalIdeal_one_apply (R : Subalgebra k K) : principalIdeal (1 : K) R = (R : Set K) := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 hx
    rw [mul_one]
    exact hr
  · intro hx
    exact mem_spanIn_singleton.2 ⟨x, hx, (mul_one x).symm⟩
end

section
variable {k : Type u} [Field k]

def emptyChain {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (c : PresentationChain F F.X) : PresentationChain F F.X where
  tor := c.tor
  isTor := c.isTor
  M := []
  πst := fun m hm => absurd hm (by simp)
  rad := fun m hm => absurd hm (by simp)
  commT := fun m hm => absurd hm (by simp)
  comm := List.Pairwise.nil
  unit := fun m hm => absurd hm (by simp)

def withEmptyChain (A : LocalizedFrame k) : LocalizedFrame k := { K := A.K, j := A.j, F := A.F, c := emptyChain A.F A.c, pp := A.pp }

theorem withEmptyChain_isStable_iff (A : LocalizedFrame k) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : (withEmptyChain A).IsStable J ↔ A.F.IsAdmissibleIdeal A.space J :=
  ⟨fun h => h.1, fun h => ⟨h, fun m hm => absurd hm (List.not_mem_nil (a := m))⟩⟩

theorem isCube_extendedFrame {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) : IsCube (withEmptyChain A) (withEmptyChain B) i v N :=
  ⟨hc.pos, hc.indep, hc.gen, hc.X_eq, hc.π_eq, hc.wt, List.Forall₂.nil⟩
end

end Desingularization.SemistableReduction.CubeTranslations.CubeGaussPoints
