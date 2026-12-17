import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ComapBaseDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace TorsorBlowupDescent
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem mul_mem_iSup_piece {j : ℕ} (G : TorusGrading k K j) {a b : K} (ha : a ∈ ⨆ l, G.pc l) (hb : b ∈ ⨆ l, G.pc l) :
    a * b ∈ ⨆ l, G.pc l := by
  refine Submodule.iSup_induction G.pc (motive := fun a => a * b ∈ ⨆ l, G.pc l) ha ?_ (by simp) ?_
  · intro l a ha
    refine Submodule.iSup_induction G.pc (motive := fun b => a * b ∈ ⨆ l, G.pc l) hb ?_ (by simp) ?_
    · intro l' b hb
      exact Submodule.mem_iSup_of_mem (l + l') (G.mul _ _ _ _ ha hb)
    · intro x y hx hy
      rw [mul_add]
      exact add_mem hx hy
  · intro x y hx hy
    rw [add_mul]
    exact add_mem hx hy

theorem exists_ne_zero_forall_mul_mem_iSup_piece {j : ℕ} (G : TorusGrading k K j) (s : Finset K) :
    ∃ d ∈ ⨆ l, G.pc l, d ≠ 0 ∧ ∀ x ∈ s, d * x ∈ ⨆ l, G.pc l := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Submodule.mem_iSup_of_mem 0 G.one, one_ne_zero, by simp⟩
  | insert x s _ ih =>
    obtain ⟨d, hd, hd0, hds⟩ := ih
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
    refine ⟨d * b, mul_mem_iSup_piece G hd hb, mul_ne_zero hd0 hb0, ?_⟩
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [show d * b * (a / b) = d * a by field_simp]
      exact mul_mem_iSup_piece G hd ha
    · rw [show d * b * y = d * y * b by ring]
      exact mul_mem_iSup_piece G (hds y hy) hb

theorem exists_finset_sum_eq_of_mem_iSup_piece {j : ℕ} (G : TorusGrading k K j) {x : K} (hx : x ∈ ⨆ l, G.pc l) :
    ∃ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), (∀ l, c l ∈ G.pc l) ∧ x = ∑ l ∈ s, c l := by
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 hx
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum G.pc x).1 hs
  exact ⟨s, fun l => (μ l : K), fun l => (μ l).2, hμ.symm⟩

theorem eq_zero_of_add_eq_zero_of_iSupIndep {ι : Type*} {p : ι → Submodule k K'} (hp : iSupIndep p) (w : ι) {x z : K'} (hx : x ∈ p w)
    (hz : z ∈ ⨆ (e) (_ : e ≠ w), p e) (h : x + z = 0) : x = 0 := by
  have h1 : x ∈ ⨆ (e) (_ : e ≠ w), p e := by
    rw [show x = -z by linear_combination h]
    exact neg_mem hz
  exact (Submodule.disjoint_def.1 (iSupIndep_def.1 hp w)) x hx h1
end
end TorsorBlowupDescent
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
