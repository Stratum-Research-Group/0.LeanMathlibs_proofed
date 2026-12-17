import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeTowerRestriction
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K L : Type u} [CommRing k] [Field K] [Algebra k K] [Field L] [Algebra k L] [Algebra K L]
  [IsScalarTower k K L]

theorem eq_zero_of_sum_eq_zero_of_mem_piece {n : ℕ} (G : TorusGrading k L n) (W : Finset (Fin n → ℤ)) (z : (Fin n → ℤ) → L)
    (hz : ∀ w ∈ W, z w ∈ G.pc w) (hs : ∑ w ∈ W, z w = 0) : ∀ w ∈ W, z w = 0 := by
  intro w hw
  have h1 : z w = -∑ w' ∈ W.erase w, z w' := by
    rw [← Finset.add_sum_erase W z hw] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have h2 : z w ∈ ⨆ j, ⨆ (_ : j ≠ w), G.pc j := by
    rw [h1]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun w' hw' => ?_)
    exact (le_iSup₂ (f := fun j (_ : j ≠ w) => G.pc j) w' (Finset.ne_of_mem_erase hw'))
      (hz w' (Finset.mem_of_mem_erase hw'))
  exact (Submodule.disjoint_def.1 (G.indep w)) _ (hz w hw) h2

theorem pow_mem_piece {n : ℕ} (G : TorusGrading k L n) {x : L} {l : Fin n → ℤ} (hx : x ∈ G.pc l) (m : ℕ) :
    x ^ m ∈ G.pc ((m : ℤ) • l) := by
  induction m with
  | zero => simpa using G.one
  | succ m ih =>
    rw [pow_succ, show ((m + 1 : ℕ) : ℤ) • l = (m : ℤ) • l + l by push_cast; rw [add_smul, one_smul]]
    exact G.mul _ _ _ _ ih hx

theorem sum_smul_single_one_eq {n : ℕ} (e : Fin n → ℕ) :
    (∑ l, (e l : ℤ) • Pi.single l (1 : ℤ) : Fin n → ℤ) = fun l => (e l : ℤ) := by
  classical
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower
