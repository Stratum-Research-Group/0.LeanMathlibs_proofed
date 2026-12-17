import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialSaturation
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']

theorem pow_mem_piece {l : ℕ} (G : TorusGrading k K' l) {x : K'} {b : Fin l → ℤ} (hx : x ∈ G.pc b) (n : ℕ) :
    x ^ n ∈ G.pc (n • b) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact G.one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ ih hx

theorem zpow_mem_piece {l : ℕ} (G : TorusGrading k K' l) {x : K'} {b : Fin l → ℤ} (hx : x ∈ G.pc b) (n : ℤ) :
    x ^ n ∈ G.pc (n • b) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul]; exact pow_mem_piece G hx n
  | negSucc n =>
    rw [zpow_negSucc, negSucc_zsmul]
    exact G.inv _ _ (pow_mem_piece G hx (n + 1))

theorem prod_mem_piece {l : ℕ} (G : TorusGrading k K' l) {ι : Type*} (s : Finset ι) (f : ι → K') (d : ι → Fin l → ℤ)
    (h : ∀ i ∈ s, f i ∈ G.pc (d i)) : ∏ i ∈ s, f i ∈ G.pc (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact G.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact G.mul _ _ _ _ (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum_eq_sum_filter_degree_eq {l : ℕ} (G : TorusGrading k K' l) {r : ℕ} (t : Fin r → K') (deg : Fin r → Fin l → ℤ)
    (ht : ∀ m, t m ∈ G.pc (deg m)) (d : Fin l → ℤ) (hf : ∑ m, t m ∈ G.pc d) :
    ∑ m, t m = ∑ m ∈ Finset.univ.filter (fun m => deg m = d), t m := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun m => deg m = d) t
  set fd := ∑ m ∈ Finset.univ.filter (fun m => deg m = d), t m with hfd
  set rest := ∑ m ∈ Finset.univ.filter (fun m => ¬ deg m = d), t m with hrest
  have hfdm : fd ∈ G.pc d := Submodule.sum_mem _ fun m hm => by
    have := (Finset.mem_filter.1 hm).2
    rw [← this]; exact ht m
  have hr1 : rest ∈ G.pc d := by
    have e : rest = ∑ m, t m - fd := by rw [← hsplit]; ring
    rw [e]; exact Submodule.sub_mem _ hf hfdm
  have hr2 : rest ∈ ⨆ (b) (_ : b ≠ d), G.pc b := Submodule.sum_mem _ fun m hm => by
    have hne := (Finset.mem_filter.1 hm).2
    exact (le_iSup₂ (f := fun b (_ : b ≠ d) => G.pc b) (deg m) hne) (ht m)
  have h0 : rest = 0 := (Submodule.disjoint_def.1 (G.indep d)) rest hr1 hr2
  rw [← hsplit, h0, add_zero]
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem laurentMonomial_mem_piece {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') (b : Fin l → ℤ) : laurentMonomial X'.v b ∈ X'.F.G.pc b := by
  have h := prod_mem_piece X'.F.G Finset.univ (fun j => X'.v j ^ b j) (fun j => b j • Pi.single j 1)
    (fun j _ => zpow_mem_piece X'.F.G (X'.degv j) (b j))
  have e : ∑ j, b j • (Pi.single j 1 : Fin l → ℤ) = b := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e] at h
  exact h
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart
