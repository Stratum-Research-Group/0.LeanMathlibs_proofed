import Desingularization.SemistableReduction.LevelSubgroups.DigitWeight
universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries

noncomputable section
open PowerSeries Module Submodule

section
variable {E : Type u} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p]

attribute [local instance] charP_powerSeries

theorem order_prod {ι : Type*} (s : Finset ι) (f : ι → E⟦X⟧) :
    order (∏ j ∈ s, f j) = ∑ j ∈ s, order (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, order_mul, ih, Finset.sum_insert ha]

theorem eq_zero_of_sum_mul_mem_subalgebraSeriesInXPow (M : ℕ) {m : ℕ} (χ : Fin m → E⟦X⟧) (hχ : ∀ l, χ l ∈ subalgebraSeriesInXPow (E := E) p M) {r : ℕ}
    (β : Fin r → E⟦X⟧) (ex : Fin r → ℕ) (hinj : Function.Injective ex) (hexM : ∀ j, ex j < M)
    (hlead : ∀ j, coeff (p ^ ex j) (β j) ≠ 0) (hlow : ∀ j n, n < p ^ ex j → coeff n (β j) = 0)
    (x : (Fin r → Fin p) → E⟦X⟧) (hx : ∀ k, x k ∈ Algebra.adjoin E (Set.range χ)) (Ft : E⟦X⟧)
    (hFt : Ft = ∑ k, x k * Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β k) (hFtV : Ft ∈ subalgebraSeriesInXPow (E := E) p M) : ∀ k, k ≠ 0 → x k = 0 := by
  classical
  have hxV : ∀ k, x k ∈ subalgebraSeriesInXPow (E := E) p M := fun k =>
    (Algebra.adjoin_le (by rintro _ ⟨l, rfl⟩; exact hχ l)) (hx k)
  have hordβ : ∀ j, order (β j) = ((p ^ ex j : ℕ) : ℕ∞) := fun j => order_eq_nat.2 ⟨hlead j, hlow j⟩
  have hordb : ∀ k, order (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β k) = ((weight p ex k : ℕ) : ℕ∞) := by
    intro k
    rw [Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial, order_prod]
    simp only [order_pow, hordβ, weight, Nat.cast_sum, Nat.cast_mul, nsmul_eq_mul]
  have hon : ∀ f : E⟦X⟧, f ≠ 0 → order f = ((order f).toNat : ℕ∞) :=
    fun f hf => (ENat.coe_toNat (fun h => hf (order_eq_top.1 h))).symm
  have hdivx : ∀ k, x k ≠ 0 → p ^ M ∣ (order (x k)).toNat := fun k hk => hxV k _ (coeff_order hk)
  let o : (Fin r → Fin p) → ℕ := fun k => (order (x k)).toNat + weight p ex k
  have hot : ∀ k, x k ≠ 0 → order (x k * Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β k) = ((o k : ℕ) : ℕ∞) := by
    intro k hk
    rw [order_mul, hon _ hk, hordb]
    simp [o]
  have ht1 : ∀ k, x k ≠ 0 → coeff (o k) (x k * Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β k) ≠ 0 :=
    fun k hk => (order_eq_nat.1 (hot k hk)).1
  have ht2 : ∀ k, x k ≠ 0 → ∀ n < o k, coeff n (x k * Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β k) = 0 :=
    fun k hk => (order_eq_nat.1 (hot k hk)).2
  intro k0 hk0
  by_contra hx0
  set Ks := Finset.univ.filter (fun k : Fin r → Fin p => k ≠ 0 ∧ x k ≠ 0) with hKs
  have hKne : Ks.Nonempty := ⟨k0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0, hx0⟩⟩
  obtain ⟨ks, hks, hmin⟩ := Finset.exists_min_image Ks o hKne
  obtain ⟨hks0, hksx⟩ := (Finset.mem_filter.1 hks).2
  have hlt : ∀ k ∈ Ks, k ≠ ks → o ks < o k := by
    intro k hk hne
    obtain ⟨_, hkx⟩ := (Finset.mem_filter.1 hk).2
    refine lt_of_le_of_ne (hmin k hk) (fun h => hne ?_)
    apply weight_injective p ex hinj hexM
    obtain ⟨a, ha⟩ := hdivx k hkx
    obtain ⟨b, hb⟩ := hdivx ks hksx
    have h1 := weight_lt_pow p ex hinj hexM k
    have h2 := weight_lt_pow p ex hinj hexM ks
    have e1 : (p ^ M * b + weight p ex ks) % p ^ M = (p ^ M * a + weight p ex k) % p ^ M := by
      rw [← ha, ← hb]; exact congrArg (· % p ^ M) h
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e1
    exact e1.symm
  have hb0 : Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β 0 = 1 := by simp [Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial]
  have hS : Ft - x 0 = ∑ k ∈ Ks, x k * Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β k := by
    rw [hFt, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hb0, mul_one, add_sub_cancel_left]
    refine (Finset.sum_subset (fun k hk => Finset.mem_erase.2 ⟨((Finset.mem_filter.1 hk).2).1,
      Finset.mem_univ _⟩) (fun k hk hnk => ?_)).symm
    have hk0' := (Finset.mem_erase.1 hk).1
    have : x k = 0 := by
      by_contra hxk
      exact hnk (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0', hxk⟩)
    rw [this, zero_mul]
  have hSV : Ft - x 0 ∈ subalgebraSeriesInXPow (E := E) p M := Subalgebra.sub_mem _ hFtV (hxV 0)
  have hcoef : coeff (o ks) (∑ k ∈ Ks, x k * Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β k) = coeff (o ks) (x ks * Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β ks) := by
    rw [map_sum]
    refine Finset.sum_eq_single ks
      (fun k hk hne => ht2 k ((Finset.mem_filter.1 hk).2).2 _ (hlt k hk hne))
      (fun h => absurd hks h)
  have hne : coeff (o ks) (Ft - x 0) ≠ 0 := by rw [hS, hcoef]; exact ht1 ks hksx
  have hdvd : p ^ M ∣ o ks := hSV _ hne
  have h3 : p ^ M ∣ weight p ex ks := (Nat.dvd_add_right (hdivx ks hksx)).1 hdvd
  have hw0 := Nat.eq_zero_of_dvd_of_lt h3 (weight_lt_pow p ex hinj hexM ks)
  exact (weight_pos p ex hks0).ne' hw0

end
end
end Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries
