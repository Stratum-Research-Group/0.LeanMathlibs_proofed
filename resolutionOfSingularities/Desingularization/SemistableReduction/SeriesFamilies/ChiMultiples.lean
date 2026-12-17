import Desingularization.SemistableReduction.SeriesFamilies.NormalizationRadical
import Desingularization.SemistableReduction.SeriesFamilies.GeneratedByImages
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

section
variable {K : Type*} [Field K] {Λ : Type} [AddCommGroup Λ] {χ : Λ → K}
  (h0 : χ 0 = 1) (hm : ∀ x y, χ (x + y) = χ x * χ y)
include h0 hm

theorem chi_nsmul (x : Λ) (n : ℕ) : χ (n • x) = χ x ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [succ_nsmul, hm, ih, pow_succ]

theorem chi_ne_zero (x : Λ) : χ x ≠ 0 := by
  intro h
  have := hm x (-x)
  rw [add_neg_cancel, h0, h, zero_mul] at this
  exact one_ne_zero this

theorem chi_neg (x : Λ) : χ (-x) = (χ x)⁻¹ := by
  have := hm x (-x)
  rw [add_neg_cancel, h0] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem chi_sub (x y : Λ) : χ (x - y) = χ x / χ y := by
  rw [sub_eq_add_neg, hm, chi_neg h0 hm, div_eq_mul_inv]

theorem chi_zsmul (x : Λ) (n : ℤ) : χ (n • x) = χ x ^ n := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast, chi_nsmul h0 hm]
  | negSucc n => rw [negSucc_zsmul, chi_neg h0 hm, chi_nsmul h0 hm, zpow_negSucc]

theorem chi_mem_of_mem_closure {k : Type*} [Field k] [Algebra k K] {R : Subalgebra k K} {T : Set Λ}
    (hT : ∀ t ∈ T, χ t ∈ R) {x : Λ} (hx : x ∈ AddSubmonoid.closure T) : χ x ∈ R := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy => exact hT y hy
  | zero => rw [h0]; exact R.one_mem
  | add y z _ _ hy hz => rw [hm]; exact R.mul_mem hy hz
end

theorem exists_finite_subset_closure_of_isSplitWithOrderUnit {Λ : Type} [AddCommGroup Λ] {Q' : Set Λ} {a₀ : Λ} (h : IsSplitWithOrderUnit Q' a₀) :
    ∃ G : Set Λ, G.Finite ∧ G ⊆ Q' ∧ Q' ⊆ AddSubmonoid.closure G := by
  obtain ⟨r, f, ψ, Q'', hfg, -, -, hmem, -⟩ := h
  obtain ⟨G'', hG'', -⟩ := hfg.exists_minimal_closure_eq
  let φ₁ : (Fin r → ℤ) →+ Λ := ψ.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)
  let φ₂ : (Fin f → ℤ) →+ Λ := ψ.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _)
  refine ⟨φ₁ '' G'' ∪ Set.range (fun j => φ₂ (Pi.single j 1)),
    (G''.finite_toSet.image _).union (Set.finite_range _), ?_, ?_⟩
  · rintro x (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
    · rw [hmem]
      have : ψ (φ₁ a) = (a, 0) := by simp [φ₁]
      rw [this]
      exact ⟨hG'' ▸ AddSubmonoid.subset_closure ha, fun _ => le_rfl⟩
    · rw [hmem]
      have : ψ (φ₂ (Pi.single j 1)) = (0, Pi.single j 1) := by simp [φ₂]
      rw [this]
      refine ⟨Q''.zero_mem, fun j' => ?_⟩
      by_cases hj : j' = j
      · subst hj; simp
      · simp [hj]
  · intro x hx
    rw [hmem] at hx
    obtain ⟨ha, hb⟩ := hx
    have hx : x = φ₁ (ψ x).1 + φ₂ (ψ x).2 := by
      apply ψ.injective; simp [φ₁, φ₂]
    rw [hx]
    refine AddSubmonoid.add_mem _ ?_ ?_
    · rw [← hG''] at ha
      generalize (ψ x).1 = a at ha ⊢
      induction ha using AddSubmonoid.closure_induction with
      | mem y hy => exact AddSubmonoid.subset_closure (Or.inl ⟨y, hy, rfl⟩)
      | zero => rw [map_zero]; exact AddSubmonoid.zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact AddSubmonoid.add_mem _ hy hz
    · rw [← Finset.univ_sum_single (ψ x).2, map_sum]
      refine AddSubmonoid.sum_mem _ fun j _ => ?_
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hb j)
      have : (Pi.single j ((ψ x).2 j) : Fin f → ℤ) = n • Pi.single j 1 := by
        rw [hn]; ext j'; by_cases h : j' = j <;> simp [h]
      rw [this, map_nsmul]
      exact (AddSubmonoid.closure _).nsmul_mem (AddSubmonoid.subset_closure (Set.mem_union_right _ (Set.mem_range_self (f := fun j => φ₂ (Pi.single j 1)) j))) n

end Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood
