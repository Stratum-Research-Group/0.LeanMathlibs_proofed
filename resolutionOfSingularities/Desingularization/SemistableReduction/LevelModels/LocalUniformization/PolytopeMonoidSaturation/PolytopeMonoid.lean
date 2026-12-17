import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.EquivariantVarietiesWithBoundary
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} {r m : ℕ}

theorem mul_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} {q q' : k × (Fin r → ℤ)} (hq : q ∈ polytopeMonoid vk t) (hq' : q' ∈ polytopeMonoid vk t) :
    ((q.1 * q'.1, q.2 + q'.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t := by
  intro s
  have h : q.1 * q'.1 * ((∏ i, t s i ^ (q.2 + q'.2) i : kˣ) : k) =
      (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) * (q'.1 * ((∏ i, t s i ^ q'.2 i : kˣ) : k)) := by
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]; ring
  dsimp only
  rw [h, map_mul]; exact mul_le_one' (hq s) (hq' s)

theorem add_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} {c c' : k} {a : Fin r → ℤ} (h : (c, a) ∈ polytopeMonoid vk t) (h' : (c', a) ∈ polytopeMonoid vk t) :
    (c + c', a) ∈ polytopeMonoid vk t := by
  intro s; dsimp only; rw [add_mul]; exact (vk.map_add _ _).trans (max_le (h s) (h' s))

theorem zero_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} (a : Fin r → ℤ) : ((0 : k), a) ∈ polytopeMonoid vk t := by
  intro s; simp

theorem integral_mul_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} {c c' : k} {a : Fin r → ℤ} (h : (c, a) ∈ polytopeMonoid vk t) (hc : vk c' ≤ 1) :
    (c' * c, a) ∈ polytopeMonoid vk t := by
  intro s; dsimp only; rw [mul_assoc, map_mul]; exact mul_le_one' hc (h s)

theorem const_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} {c : k} (hc : vk c ≤ 1) : (c, (0 : Fin r → ℤ)) ∈ polytopeMonoid vk t := by
  intro s; simpa using hc

theorem one_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} : ((1 : k), (0 : Fin r → ℤ)) ∈ polytopeMonoid vk t := const_mem_polytopeMonoid (by simp)

theorem sum_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} {a : Fin r → ℤ} {ι : Type*} (s : Finset ι) (f : ι → k)
    (hf : ∀ i ∈ s, (f i, a) ∈ polytopeMonoid vk t) : (∑ i ∈ s, f i, a) ∈ polytopeMonoid vk t :=
  Finset.sum_induction f (fun c => (c, a) ∈ polytopeMonoid vk t) (fun _ _ => add_mem_polytopeMonoid) (zero_mem_polytopeMonoid a) hf

theorem npow_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} {a : k × (Fin r → ℤ)} (ha : a ∈ polytopeMonoid vk t) (j : ℕ) :
    (a.1 ^ j, j • a.2) ∈ polytopeMonoid vk t := by
  induction j with
  | zero => simpa using (one_mem_polytopeMonoid (vk := vk) (t := t))
  | succ j ih =>
    have h : (a.1 ^ j * a.1, j • a.2 + a.2) ∈ polytopeMonoid vk t := mul_mem_polytopeMonoid ih ha
    rwa [← pow_succ, ← succ_nsmul] at h

theorem const_mul_prod_pow_mem_polytopeMonoid_of_support {t : Fin m → Fin r → kˣ} {c : k} (hc : vk c ≤ 1) {ι : Type*} (S : Finset ι) (g : ι → k × (Fin r → ℤ)) (n : ι → ℕ)
    (hg : ∀ s ∈ S, n s ≠ 0 → g s ∈ polytopeMonoid vk t) : (c * ∏ s ∈ S, (g s).1 ^ n s, ∑ s ∈ S, n s • (g s).2) ∈ polytopeMonoid vk t := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const_mem_polytopeMonoid (t := t) hc
  | insert a S ha ih =>
    have h1 := ih (fun s hs => hg s (Finset.mem_insert_of_mem hs))
    have h2 : ((g a).1 ^ n a, n a • (g a).2) ∈ polytopeMonoid vk t := by
      by_cases h0 : n a = 0
      · rw [h0]; simpa using (one_mem_polytopeMonoid (vk := vk) (t := t))
      · exact npow_mem_polytopeMonoid (hg a (Finset.mem_insert_self a S) h0) _
    have h3 : ((g a).1 ^ n a * (c * ∏ s ∈ S, (g s).1 ^ n s), n a • (g a).2 + ∑ s ∈ S, n s • (g s).2) ∈ polytopeMonoid vk t := mul_mem_polytopeMonoid h2 h1
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_left_comm]
    exact h3

theorem polytopeMonoid_eq_univ_of_fin_zero (t : Fin 0 → Fin r → kˣ) : polytopeMonoid vk t = Set.univ :=
  Set.eq_univ_of_forall fun _ s => s.elim0

theorem exists_uniformizer_pow_mul_mem_polytopeMonoid [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (t : Fin m → Fin r → kˣ) (q : k × (Fin r → ℤ)) :
    ∃ n : ℕ, (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n * q.1, q.2) ∈ polytopeMonoid vk t := by
  set M : NNReal := ∑ s, vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (add_pos_of_nonneg_of_pos zero_le zero_lt_one))
    (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk))
  refine ⟨n, ?_⟩
  intro s
  dsimp only
  have hs : vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) ≤ M :=
    Finset.single_le_sum (f := fun s => vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k))) (fun _ _ => zero_le) (Finset.mem_univ s)
  rw [mul_assoc, map_mul, map_pow]
  calc vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n * vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k))
      ≤ (M + 1)⁻¹ * (M + 1) := mul_le_mul' hn.le (hs.trans (le_add_of_nonneg_right zero_le_one))
    _ = 1 := inv_mul_cancel₀ (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne'

theorem exists_integral_mul_mem_polytopeMonoid [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (t : Fin m → Fin r → kˣ) (q : k × (Fin r → ℤ)) :
    ∃ c : k, c ≠ 0 ∧ vk c ≤ 1 ∧ (c * q.1, q.2) ∈ polytopeMonoid vk t := by
  obtain ⟨n, hn⟩ := exists_uniformizer_pow_mul_mem_polytopeMonoid (vk := vk) t q
  exact ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n, pow_ne_zero _ (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)),
    by rw [map_pow]; exact pow_le_one' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le n, hn⟩

theorem exists_integral_mul_forall_mem_polytopeMonoid [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (t : Fin m → Fin r → kˣ) (S : Finset (k × (Fin r → ℤ))) :
    ∃ c : k, c ≠ 0 ∧ vk c ≤ 1 ∧ ∀ q ∈ S, (c * q.1, q.2) ∈ polytopeMonoid vk t := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp, by simp⟩
  | insert q S _ ih =>
    obtain ⟨c, hc0, hc1, hS⟩ := ih
    obtain ⟨c', hc0', hc1', hq⟩ := exists_integral_mul_mem_polytopeMonoid (vk := vk) t q
    refine ⟨c * c', mul_ne_zero hc0 hc0', by rw [map_mul]; exact mul_le_one' hc1 hc1', ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · have := integral_mul_mem_polytopeMonoid hq hc1
      rwa [← mul_assoc] at this
    · have := integral_mul_mem_polytopeMonoid (hS x hx) hc1'
      rwa [show c' * (c * x.1) = c * c' * x.1 by ring] at this

end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} {M : Type*} [AddMonoid M] [UniqueSums M]

theorem exists_valuation_coeff_mul_eq_one {x y : AddMonoidAlgebra k M} (hx : ∀ u, vk (x.coeff u) ≤ 1) (hy : ∀ u, vk (y.coeff u) ≤ 1)
    (hx1 : ∃ u, vk (x.coeff u) = 1) (hy1 : ∃ u, vk (y.coeff u) = 1) : ∃ u, vk ((x * y).coeff u) = 1 := by
  classical
  obtain ⟨ux, hux⟩ := hx1
  obtain ⟨uy, huy⟩ := hy1
  set A := x.coeff.support.filter fun u => vk (x.coeff u) = 1
  set B := y.coeff.support.filter fun u => vk (y.coeff u) = 1
  have hmA : ∀ {u}, u ∈ A ↔ vk (x.coeff u) = 1 := fun {u} => by
    simp only [A, Finset.mem_filter, Finsupp.mem_support_iff, and_iff_right_iff_imp]
    intro h h0; rw [h0, map_zero] at h; exact zero_ne_one h
  have hmB : ∀ {u}, u ∈ B ↔ vk (y.coeff u) = 1 := fun {u} => by
    simp only [B, Finset.mem_filter, Finsupp.mem_support_iff, and_iff_right_iff_imp]
    intro h h0; rw [h0, map_zero] at h; exact zero_ne_one h
  obtain ⟨a0, ha0, b0, hb0, huniq⟩ :=
    UniqueSums.uniqueAdd_of_nonempty (A := A) (B := B) ⟨ux, hmA.2 hux⟩ ⟨uy, hmB.2 huy⟩
  refine ⟨a0 + b0, ?_⟩
  have ha0' : a0 ∈ x.coeff.support := (Finset.mem_filter.1 ha0).1
  have hb0' : b0 ∈ y.coeff.support := (Finset.mem_filter.1 hb0).1
  set F : M × M → k := fun p => if p.1 + p.2 = a0 + b0 then x.coeff p.1 * y.coeff p.2 else 0
  have hsum : (x * y).coeff (a0 + b0) = ∑ p ∈ x.coeff.support ×ˢ y.coeff.support, F p := by
    rw [AddMonoidAlgebra.coeff_mul, Finset.sum_product]; rfl
  have hp0 : (a0, b0) ∈ x.coeff.support ×ˢ y.coeff.support := Finset.mem_product.2 ⟨ha0', hb0'⟩
  rw [hsum, ← Finset.add_sum_erase _ _ hp0]
  have hF0 : F (a0, b0) = x.coeff a0 * y.coeff b0 := by simp [F]
  have h1 : vk (F (a0, b0)) = 1 := by rw [hF0, map_mul, hmA.1 ha0, hmB.1 hb0, one_mul]
  rw [Valuation.map_add_eq_of_lt_left _ _, h1]
  rw [h1]
  refine Valuation.map_sum_lt _ one_ne_zero fun p hp => ?_
  obtain ⟨hpne, hpm⟩ := Finset.mem_erase.1 hp
  obtain ⟨hpa, hpb⟩ := Finset.mem_product.1 hpm
  simp only [F]
  split_ifs with he
  · rw [map_mul]
    by_cases hA : p.1 ∈ A
    · by_cases hB : p.2 ∈ B
      · exact absurd (Prod.ext_iff.2 (huniq hA hB he)) hpne
      · have : vk (y.coeff p.2) < 1 := lt_of_le_of_ne (hy _) (fun h => hB (hmB.2 h))
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hx _)) this
    · have : vk (x.coeff p.1) < 1 := lt_of_le_of_ne (hx _) (fun h => hA (hmA.2 h))
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hy _)) this
  · rw [map_zero]; exact zero_lt_one

end
end Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
