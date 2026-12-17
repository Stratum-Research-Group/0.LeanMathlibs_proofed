import Desingularization.SemistableReduction.WeightedGaussCompletion.CompositumAutomorphism
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DenseOrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K' : Subfield M)

lemma exists_bestApproximation_of_sphericallyComplete (hBA : AlgClosedValuedFields.ExistsBestApproximation.{u}) (hsph : Desingularization.AbsorbingWords.SphericallyComplete K') {r : ℕ} (y : Fin r → M)
    (ξ : M) : ∃ c : Fin r → M, (∀ b, c b ∈ K') ∧
      ∀ c' : Fin r → M, (∀ b, c' b ∈ K') → ‖ξ - ∑ b, c b * y b‖ ≤ ‖ξ - ∑ b, c' b * y b‖ := by
  obtain ⟨c, hc⟩ := hBA M K' hsph 1 r (fun b _ => y b) (fun _ => ξ)
  refine ⟨fun b => c b, fun b => (c b).2, fun c' hc' => ?_⟩
  have h := hc (fun b => ⟨c' b, hc' b⟩)
  have e : ∀ d : Fin r → K', (fun _ : Fin 1 => ξ) - ∑ i, (d i : M) • (fun _ : Fin 1 => y i) =
      fun _ => ξ - ∑ b, (d b : M) * y b := by
    intro d
    funext x
    simp [Finset.sum_apply, smul_eq_mul]
  rw [e, e] at h
  have n1 : ∀ z : M, ‖(fun _ : Fin 1 => z)‖ = ‖z‖ := fun z => by
    simpa using (pi_norm_const (ι := Fin 1) z)
  rw [n1, n1] at h
  exact h

lemma norm_coeff_le_norm_sum_snoc_div {r : ℕ} (y : Fin r → M)
    (hyo : ∀ c : Fin r → M, (∀ b, c b ∈ K') → ∀ b, ‖c b‖ ≤ ‖∑ b, c b * y b‖)
    (d : M) (hmin : ∀ e : Fin r → M, (∀ b, e b ∈ K') → ‖d‖ ≤ ‖d - ∑ b, e b * y b‖)
    (π : M) (hπK : π ∈ K') (hπ : ‖π‖ = ‖d‖) (hπ0 : π ≠ 0)
    (c' : Fin (r + 1) → M) (hc' : ∀ b, c' b ∈ K') (b : Fin (r + 1)) :
    ‖c' b‖ ≤ ‖∑ b, c' b * (Fin.snoc y (d / π) : Fin (r + 1) → M) b‖ := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  set u := ∑ b : Fin r, c' (Fin.castSucc b) * y b with hu
  set a := c' (Fin.last r) with ha
  have hnπ : ‖π‖ ≠ 0 := norm_ne_zero_iff.mpr hπ0
  have hz : ‖a * (d / π)‖ = ‖a‖ := by
    rw [norm_mul, norm_div, ← hπ, div_self hnπ, mul_one]
  have hzu : ‖a‖ ≤ ‖u + a * (d / π)‖ := by
    by_cases ha0 : a = 0
    · rw [ha0, norm_zero]
      exact norm_nonneg _
    · have e : u + a * (d / π) = (a / π) * (d - ∑ b, (-(π / a) * c' (Fin.castSucc b)) * y b) := by
        have h1 : ∀ b : Fin r, (a / π) * ((-(π / a) * c' (Fin.castSucc b)) * y b) =
            -(c' (Fin.castSucc b) * y b) := fun b => by field_simp
        rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_neg_distrib,
          sub_neg_eq_add, hu]
        ring
      have hm := hmin (fun b => -(π / a) * c' (Fin.castSucc b))
        (fun b => K'.mul_mem (K'.neg_mem (K'.div_mem hπK (hc' _))) (hc' _))
      rw [e, norm_mul, norm_div]
      calc ‖a‖ = ‖a‖ / ‖π‖ * ‖d‖ := by rw [← hπ]; field_simp
        _ ≤ ‖a‖ / ‖π‖ * ‖d - ∑ b, (-(π / a) * c' (Fin.castSucc b)) * y b‖ := by gcongr
  have huu : ‖u‖ ≤ ‖u + a * (d / π)‖ := by
    have h2 := IsUltrametricDist.norm_add_le_max (u + a * (d / π)) (-(a * (d / π)))
    rw [add_neg_cancel_right, norm_neg, hz] at h2
    exact h2.trans (max_le le_rfl hzu)
  refine Fin.lastCases ?_ (fun b => ?_) b
  · exact hzu
  · exact (hyo (fun b => c' (Fin.castSucc b)) (fun b => hc' _) b).trans huu
end

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K' : Subfield M)

theorem exists_orthonormal_spanning_family (hBA : AlgClosedValuedFields.ExistsBestApproximation.{u}) (hsph : Desingularization.AbsorbingWords.SphericallyComplete K')
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r) (S : Subring M) (hKS : ∀ x ∈ K', x ∈ S) :
    ∀ (N : ℕ) (v : Fin N → M), (∀ i, v i ∈ S) → ∃ (r : ℕ) (y : Fin r → M),
      (∀ b, y b ∈ S ∧ ‖y b‖ = 1) ∧
      (∀ c : Fin r → M, (∀ b, c b ∈ K') → ∀ b, ‖c b‖ ≤ ‖∑ b, c b * y b‖) ∧
      (∀ i, ∃ a : Fin r → M, (∀ b, a b ∈ K') ∧ v i = ∑ b, a b * y b) ∧
      ∀ b, ∃ e : Fin N → M, (∀ i, e i ∈ K') ∧ y b = ∑ i, e i * v i := by
  intro N
  induction N with
  | zero =>
    intro v _
    exact ⟨0, Fin.elim0, fun b => b.elim0, fun _ _ b => b.elim0, fun i => i.elim0, fun b => b.elim0⟩
  | succ N ih =>
    intro v hv
    obtain ⟨r, y, hyS, hyo, hyexp, hyspan⟩ := ih (fun i => v (Fin.castSucc i)) fun i => hv _
    have hyspan' : ∀ b, ∃ e : Fin (N + 1) → M, (∀ i, e i ∈ K') ∧ y b = ∑ i, e i * v i := by
      intro b
      obtain ⟨e, heK, he⟩ := hyspan b
      refine ⟨Fin.snoc e 0, fun i => Fin.lastCases (by rw [Fin.snoc_last]; exact K'.zero_mem)
        (fun i => by rw [Fin.snoc_castSucc]; exact heK i) i, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
      exact he
    obtain ⟨c, hcK, hcmin⟩ := exists_bestApproximation_of_sphericallyComplete K' hBA hsph y (v (Fin.last N))
    set d := v (Fin.last N) - ∑ b, c b * y b with hd
    by_cases hd0 : d = 0
    · refine ⟨r, y, hyS, hyo, fun i => ?_, hyspan'⟩
      refine Fin.lastCases ?_ (fun i => hyexp i) i
      exact ⟨c, hcK, by rw [← sub_eq_zero]; exact hd0⟩
    · obtain ⟨π, hπK, hπ⟩ := honto ‖d‖ (norm_nonneg _)
      have hπ0 : π ≠ 0 := by
        intro h
        rw [h, norm_zero] at hπ
        exact hd0 (norm_eq_zero.mp hπ.symm)
      have hdS : d ∈ S :=
        S.sub_mem (hv _) (S.sum_mem fun b _ => S.mul_mem (hKS _ (hcK b)) (hyS b).1)
      have hmin : ∀ e : Fin r → M, (∀ b, e b ∈ K') → ‖d‖ ≤ ‖d - ∑ b, e b * y b‖ := by
        intro e he
        have := hcmin (fun b => c b + e b) (fun b => K'.add_mem (hcK b) (he b))
        have e2 : v (Fin.last N) - ∑ b, (c b + e b) * y b = d - ∑ b, e b * y b := by
          rw [hd]
          simp only [add_mul, Finset.sum_add_distrib]
          ring
        rw [e2] at this
        exact this
      refine ⟨r + 1, Fin.snoc y (d / π), fun b => ?_,
        fun c' hc' b => norm_coeff_le_norm_sum_snoc_div K' y hyo d hmin π hπK hπ hπ0 c' hc' b, fun i => ?_, fun b => ?_⟩
      · refine Fin.lastCases ?_ (fun b => ?_) b
        · rw [Fin.snoc_last]
          refine ⟨?_, ?_⟩
          · rw [div_eq_mul_inv]
            exact S.mul_mem hdS (hKS _ (K'.inv_mem hπK))
          · rw [norm_div, hπ, div_self (norm_ne_zero_iff.mpr hd0)]
        · rw [Fin.snoc_castSucc]
          exact hyS b
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · refine ⟨Fin.snoc c π, fun b => Fin.lastCases (by rw [Fin.snoc_last]; exact hπK)
            (fun b => by rw [Fin.snoc_castSucc]; exact hcK b) b, ?_⟩
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [mul_div_cancel₀ _ hπ0, hd]
          ring
        · obtain ⟨a, haK, ha⟩ := hyexp i
          refine ⟨Fin.snoc a 0, fun b => Fin.lastCases (by rw [Fin.snoc_last]; exact K'.zero_mem)
            (fun b => by rw [Fin.snoc_castSucc]; exact haK b) b, ?_⟩
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
          exact ha
      · refine Fin.lastCases ?_ (fun b => ?_) b
        · choose e heK he using hyspan'
          refine ⟨fun i => π⁻¹ * ((if i = Fin.last N then 1 else 0) - ∑ b, c b * e b i),
            fun i => K'.mul_mem (K'.inv_mem hπK) (K'.sub_mem (by split_ifs
              <;> simp [K'.one_mem, K'.zero_mem])
              (K'.sum_mem fun b _ => K'.mul_mem (hcK b) (heK b i))), ?_⟩
          rw [Fin.snoc_last, hd, div_eq_mul_inv, mul_comm]
          simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
          congr 1
          · simp [mul_assoc]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [he b, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        · rw [Fin.snoc_castSucc]
          exact hyspan' b
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
