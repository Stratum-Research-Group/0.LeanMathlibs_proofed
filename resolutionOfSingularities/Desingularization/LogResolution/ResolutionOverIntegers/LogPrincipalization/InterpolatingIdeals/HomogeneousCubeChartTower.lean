import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LaurentEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
theorem snoc_zero_last_add_snoc_init {n : ℕ} (m : Fin (n+1) → ℤ) :
    (Fin.snoc (0 : Fin n → ℤ) (m (Fin.last n)) : Fin (n+1) → ℤ) + Fin.snoc (Fin.init m) 0 = m := by
  ext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc, Fin.init]

theorem zsmul_snoc_zero_one {n : ℕ} (z : ℤ) :
    (z • (Fin.snoc (0 : Fin n → ℤ) 1 : Fin (n+1) → ℤ)) = Fin.snoc (0 : Fin n → ℤ) z := by
  ext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc]

theorem snoc_zero_zero {n : ℕ} : (Fin.snoc (0 : Fin n → ℤ) (0 : ℤ) : Fin (n+1) → ℤ) = 0 := by
  ext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc]
end

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem zpow_mem_piece {n : ℕ} (G : TorusGrading k L n) {x : L} {l : Fin n → ℤ} (hx : x ∈ G.pc l) (z : ℤ) :
    x ^ z ∈ G.pc (z • l) := by
  cases z with
  | ofNat m => simpa using pow_mem_piece G hx m
  | negSucc m =>
    rw [zpow_negSucc, Int.negSucc_eq, show (-((m : ℤ) + 1)) • l = -(((m + 1 : ℕ) : ℤ) • l) by
      push_cast; rw [neg_smul]]
    exact G.inv _ _ (pow_mem_piece G hx (m + 1))
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem algebraMap_mem_toricExtensionChart (A : Subalgebra k K) (S : Set K) (c₀ : ℕ) (μ : K') {a : K} (ha : a ∈ A) :
    algebraMap K K' a ∈ toricExtensionChart A S c₀ μ := by
  have hD : algebraMap K K' a ∈ Algebra.adjoin k ((adjoinElement A μ : Set K') ∪
      {x | ∃ s : Fin c₀ → K, (∀ i, s i ∈ S) ∧ x = algebraMap K K' (∏ i, s i) / μ}) :=
    Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2
      ⟨a, ha, by rw [IsScalarTower.coe_toAlgHom']⟩))))
  exact mem_normalization.2 (isIntegral_algebraMap (R := Algebra.adjoin k _) (x := ⟨_, hD⟩))
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower
