import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointOfGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem pullback_congr {W : ModelSpace vk K} {I J : IdealSheaf vk K} (h : ∀ R ∈ W, I R = J R) : pullback W I = pullback W J := by
  funext S
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem idealNorm_congr {W : ModelSpace vk K} {I J : IdealSheaf vk K} (h : ∀ R ∈ W, I R = J R) (w : SeminormPoint vk K) :
    idealNorm W I w = idealNorm W J w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, h R hR ▸ hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, (h R hR).symm ▸ hf, rfl⟩

theorem isAdmissibleIdeal_congr {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {W : ModelSpace vk K} {I J : IdealSheaf vk K} (hI : F.IsAdmissibleIdeal W I)
    (h : ∀ R ∈ W, I R = J R) : F.IsAdmissibleIdeal W J := by
  refine ⟨fun A hA hAW => ?_, fun A hA hAi hAW => ?_, fun R hR => ?_⟩
  · obtain ⟨S, hS, hSA, hne, hJ⟩ := hI.1 A hA hAW
    exact ⟨S, hS, hSA, hne, fun R hR => (h R (hAW hR)).symm.trans (hJ R hR)⟩
  · obtain ⟨S, hSA, hhom, hJ⟩ := hI.2.1 A hA hAi hAW
    exact ⟨S, hSA, hhom, fun R hR => (h R (hAW hR)).symm.trans (hJ R hR)⟩
  · rw [← h R hR]
    exact hI.2.2 R hR

theorem modelBoundsIdealAt_congr [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {s I J : IdealSheaf vk K} (h : ∀ R ∈ F.X, I R = J R)
    (w : SeminormPoint vk K) : ModelBoundsIdealAt F s I w ↔ ModelBoundsIdealAt F s J w := by
  unfold ModelBoundsIdealAt
  rw [pullback_congr h, idealNorm_congr h]

theorem mul_mem_span {R : Subalgebra vk.integer K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ span R S) :
    r * x ∈ span R S := by
  have hm : (⟨r, hr⟩ : R) • x ∈ Submodule.span R S := Submodule.smul_mem _ _ hx
  exact hm

theorem idealMul_principalIdeal (R : Subalgebra vk.integer K) (a b : K) : idealMul (principalIdeal a) (principalIdeal b) R = principalIdeal (a * b) R := by
  apply Set.Subset.antisymm
  · apply span_subset_span_of_subset_span
    rintro x ⟨x1, hx1, x2, hx2, rfl⟩
    obtain ⟨r1, hr1, rfl⟩ := mem_span_singleton_iff.1 hx1
    obtain ⟨r2, hr2, rfl⟩ := mem_span_singleton_iff.1 hx2
    exact mem_span_singleton_iff.2 ⟨r1 * r2, R.mul_mem hr1 hr2, by ring⟩
  · apply span_subset_span_of_subset_span
    rintro x rfl
    exact subset_span R _ ⟨a, subset_span R _ rfl, b, subset_span R _ rfl, rfl⟩

theorem principalIdeal_one (R : Subalgebra vk.integer K) : principalIdeal (1 : K) R = (R : Set K) := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, rfl⟩ := mem_span_singleton_iff.1 hx
    rw [mul_one]
    exact hr
  · intro hx
    exact mem_span_singleton_iff.2 ⟨x, hx, (mul_one x).symm⟩
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def emptyChain {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) (c : PresentationChain F F.X) : PresentationChain F F.X where
  tor := c.tor
  isTor := c.isTor
  M := []
  πst := fun m hm => absurd hm (by simp)
  rad := fun m hm => absurd hm (by simp)
  commT := fun m hm => absurd hm (by simp)
  comm := List.Pairwise.nil
  unit := fun m hm => absurd hm (by simp)
  lev := by
    obtain ⟨K₀, hK₀, ht, -⟩ := c.lev
    exact ⟨K₀, hK₀, ht, fun m hm => absurd hm (by simp), fun m hm => absurd hm (by simp),
      fun m hm => absurd hm (by simp), List.Pairwise.nil⟩

def withEmptyChain (A : LocalizedFrame vk) : LocalizedFrame vk := { K := A.K, j := A.j, F := A.F, c := emptyChain A.F A.c, pp := A.pp }

theorem withEmptyChain_isStableIdeal_iff (A : LocalizedFrame vk) (J : IdealSheaf vk A.K) : (withEmptyChain A).IsStableIdeal J ↔ A.F.IsAdmissibleIdeal A.variety J :=
  ⟨fun h => h.1, fun h => ⟨h, fun m hm => absurd hm (List.not_mem_nil (a := m))⟩⟩

theorem isCube_withEmptyChain {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) : IsCube (withEmptyChain A) (withEmptyChain B) i v N :=
  ⟨hc.pos, hc.indep, hc.gen, hc.X_eq, hc.π_eq, hc.wt, List.Forall₂.nil⟩
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
