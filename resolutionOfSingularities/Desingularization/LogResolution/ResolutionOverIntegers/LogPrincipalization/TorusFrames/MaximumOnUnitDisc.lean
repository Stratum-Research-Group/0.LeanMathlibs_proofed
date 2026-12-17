import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IntegralClosureIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace WindowHypotheses
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem liesOver_zero {V : ℕ → PointSpace Λ K} {L : ℕ}
    (hst : ∀ i < L, ∀ R ∈ V (i + 1), ∃ R₀ ∈ V i, Dominates R R₀) : ∀ i ≤ L, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (V i) (V 0) := by
  intro i
  induction i with
  | zero => intro _ R hR; exact ⟨R, hR, le_rfl, fun _ h => h⟩
  | succ i ih =>
    intro hi R hR
    obtain ⟨R₁, hR₁, hd⟩ := hst i (by omega) R hR
    obtain ⟨R₀, hR₀, hd'⟩ := ih (by omega) R₁ hR₁
    exact ⟨R₀, hR₀, NormalAffineChart.dominates_trans hd hd'⟩

theorem isLocalSubalgebra_of_isOpenSubspace {V W : PointSpace Λ K} (h : IsOpenSubspace V W) {R : Subalgebra Λ K} (hR : R ∈ V) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := h.2 R hR
  exact (NormalAffineChart.mem_spec_iff.1 hRA).1

theorem toFun_pow (w : LocalSeminorm Λ K) {m : K} (hm : m ∈ w.R) : ∀ n : ℕ, w.v (m ^ n) = w.v m ^ n
  | 0 => by simp [w.one]
  | n + 1 => by rw [pow_succ, w.mul _ (pow_mem hm n) _ hm, toFun_pow w hm n, pow_succ]

theorem le_max_pow_of_le_max_mul {a t : ℝ} {s b : ℕ → ℝ} {L : ℕ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : s 0 ≤ 1)
    (hb : ∀ i < L, b i ≤ max a (t * s i)) (hs : ∀ i, i + 1 < L → s (i + 1) ≤ b i) :
    ∀ i < L, b i ≤ max a (t ^ (i + 1)) := by
  intro i
  induction i with
  | zero =>
    intro h
    refine (hb 0 h).trans (max_le_max le_rfl ?_)
    rw [zero_add, pow_one]; exact mul_le_of_le_one_right ht0 hs0
  | succ i ih =>
    intro h
    refine (hb (i + 1) h).trans (max_le (le_max_left _ _) ?_)
    calc t * s (i + 1) ≤ t * max a (t ^ (i + 1)) :=
          mul_le_mul_of_nonneg_left ((hs i h).trans (ih (by omega))) ht0
      _ = max (t * a) (t * t ^ (i + 1)) := mul_max_of_nonneg _ _ ht0
      _ ≤ max a (t ^ (i + 1 + 1)) :=
          max_le_max (mul_le_of_le_one_left ha ht1) (le_of_eq (pow_succ' t (i + 1)).symm)

end
end WindowHypotheses

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
