import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.Algebra.WeakIzumiCounting

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Module MvPolynomial Algebra

variable {R : Type*} [CommRing R] [IsLocalRing R]

lemma exists_isHomogeneous_eval_eq_of_mem_pow {n : ℕ} (y : Fin n → R) (hy : Ideal.span (Set.range y) = maximalIdeal R) :
    ∀ (e : ℕ) (x : R), x ∈ maximalIdeal R ^ e →
      ∃ P : MvPolynomial (Fin n) R, P.IsHomogeneous e ∧ eval y P = x := by
  intro e
  induction e with
  | zero => intro x _; exact ⟨C x, isHomogeneous_C _ _, by simp⟩
  | succ e ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨P, hP, rfl⟩ := ih a ha
      rw [← hy] at hb
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hb
      refine ⟨P * ∑ i, C (c i) * X i,
        hP.mul (IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _), ?_⟩
      simp [map_sum, smul_eq_mul]
    · obtain ⟨P, hP, rfl⟩ := ha
      obtain ⟨Q, hQ, rfl⟩ := hb
      exact ⟨P + Q, hP.add hQ, by simp⟩

lemma sum_exponents_eq_of_mem_support_isHomogeneous {n e : ℕ} {S : Type*} [CommRing S] {P : MvPolynomial (Fin n) S} (hP : P.IsHomogeneous e)
    {d : Fin n →₀ ℕ} (hd : d ∈ P.support) : ∑ i ∈ d.support, d i = e := by
  have h : d.degree = e := by
    by_contra h; exact (MvPolynomial.mem_support_iff.1 hd) (hP.coeff_eq_zero h)
  rw [← h]; rfl

lemma eval_isHomogeneous_mem_pow_succ {n : ℕ} (y : Fin n → R) (hym : ∀ i, y i ∈ maximalIdeal R) {e : ℕ}
    (P : MvPolynomial (Fin n) R) (hP : P.IsHomogeneous e) (hc : ∀ d, P.coeff d ∈ maximalIdeal R) :
    eval y P ∈ maximalIdeal R ^ (e + 1) := by
  rw [eval_eq]
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [pow_succ']
  refine Ideal.mul_mem_mul (hc d) ?_
  have h : ∏ i ∈ d.support, y i ^ d i ∈ ∏ i ∈ d.support, maximalIdeal R ^ d i :=
    Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hym i) _
  rw [Finset.prod_pow_eq_pow_sum, sum_exponents_eq_of_mem_support_isHomogeneous hP hd] at h
  exact h

lemma eval_mul_const_isHomogeneous {n : ℕ} {S : Type*} [CommRing S] (b : Fin n → S) (w : S) {e : ℕ}
    (P : MvPolynomial (Fin n) S) (hP : P.IsHomogeneous e) :
    eval (fun i => b i * w) P = w ^ e * eval b P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_exponents_eq_of_mem_support_isHomogeneous hP hd]
  ring

theorem exists_linear_change_of_generators [Infinite (ResidueField R)] {t : ℕ} (y : Fin (t + 1) → R)
    (hy : Ideal.span (Set.range y) = maximalIdeal R) {e : ℕ} (he : 1 ≤ e) {x : R}
    (hx : x ∈ maximalIdeal R ^ e) (hx' : x ∉ maximalIdeal R ^ (e + 1)) :
    ∃ (w : R) (z : Fin (t + 1) → R) (i0 : Fin (t + 1)), z i0 = 0 ∧
      Ideal.span {w} ⊔ Ideal.span (Set.range z) = maximalIdeal R ∧
      Ideal.span {x} ⊔ Ideal.span (Set.range z) = Ideal.span {w ^ e} ⊔ Ideal.span (Set.range z) := by
  classical
  have hym : ∀ i, y i ∈ maximalIdeal R := fun i => hy ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨P, hP, rfl⟩ := exists_isHomogeneous_eval_eq_of_mem_pow y hy e x hx
  set Pb := map (residue R) P with hPbdef
  have hPb : Pb ≠ 0 := by
    intro h0
    apply hx'
    refine eval_isHomogeneous_mem_pow_succ y hym P hP fun d => ?_
    have h := congrArg (coeff d) h0
    rw [hPbdef, coeff_map, MvPolynomial.coeff_zero_apply] at h
    exact (residue_eq_zero_iff _).1 h
  obtain ⟨a, ha⟩ : ∃ a : Fin (t + 1) → ResidueField R, eval a Pb ≠ 0 := by
    by_contra h
    push Not at h
    exact hPb (MvPolynomial.funext fun a => by rw [h a, map_zero])
  have hPbh : Pb.IsHomogeneous e := hP.map _
  obtain ⟨i0, hi0⟩ : ∃ i0, a i0 ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : (fun i => a i * 0) = a := _root_.funext fun i => by rw [h i, mul_zero]
    have h2 := eval_mul_const_isHomogeneous a 0 Pb hPbh
    rw [h1, zero_pow (by omega), zero_mul] at h2
    exact ha h2
  obtain ⟨b, hb⟩ : ∃ b : Fin (t + 1) → R, ∀ i, residue R (b i) = a i :=
    ⟨fun i => (residue_surjective (a i)).choose, fun i => (residue_surjective (a i)).choose_spec⟩
  have hu : IsUnit (b i0) := (residue_ne_zero_iff_isUnit _).1 (by rw [hb]; exact hi0)
  set w : R := ((hu.unit⁻¹ : Rˣ) : R) * y i0 with hwdef
  set z : Fin (t + 1) → R := fun i => y i - b i * w with hzdef
  have hbinv : b i0 * ((hu.unit⁻¹ : Rˣ) : R) = 1 := by
    exact hu.mul_val_inv
  have hz0 : z i0 = 0 := by
    simp only [hzdef, hwdef]
    rw [← mul_assoc, hbinv, one_mul, sub_self]
  have hwm : w ∈ maximalIdeal R := Ideal.mul_mem_left _ _ (hym i0)
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => sub_mem (hym i) (Ideal.mul_mem_left _ _ hwm)
  set I := Ideal.span (Set.range z) with hI
  have hspan : Ideal.span {w} ⊔ I = maximalIdeal R := by
    refine le_antisymm (sup_le ((Ideal.span_singleton_le_iff_mem _).2 hwm)
      (Ideal.span_le.2 (Set.range_subset_iff.2 hzm))) ?_
    rw [← hy, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have e1 : y i = z i + b i * w := by simp only [hzdef]; ring
    rw [SetLike.mem_coe, e1]
    exact add_mem (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
      (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self w)))
  have hkey : eval y P - w ^ e * eval b P ∈ I := by
    rw [← Ideal.Quotient.eq, ← eval_mul_const_isHomogeneous b w P hP]
    have hyz : (Ideal.Quotient.mk I) ∘ y = (Ideal.Quotient.mk I) ∘ (fun i => b i * w) := by
      funext i
      simp only [Function.comp]
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨i, rfl⟩
    show (Ideal.Quotient.mk I) (eval₂ (RingHom.id R) y P) =
      (Ideal.Quotient.mk I) (eval₂ (RingHom.id R) (fun i => b i * w) P)
    rw [eval₂_comp_left, eval₂_comp_left, hyz]
  have hres : residue R (eval b P) = eval a Pb := by
    rw [hPbdef, eval_map]
    show residue R (eval₂ (RingHom.id R) b P) = _
    rw [eval₂_comp_left, RingHom.comp_id]
    congr 1
    funext i
    exact hb i
  have hc : IsUnit (eval b P) := (residue_ne_zero_iff_isUnit _).1 (by rw [hres]; exact ha)
  refine ⟨w, z, i0, hz0, hspan, le_antisymm ?_ ?_⟩
  · refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) le_sup_right
    have e2 : eval y P = w ^ e * eval b P + (eval y P - w ^ e * eval b P) := by ring
    rw [e2]
    exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
      (Ideal.mem_sup_right hkey)
  · refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) le_sup_right
    have e3 : w ^ e = ((hc.unit⁻¹ : Rˣ) : R) * (eval y P - (eval y P - w ^ e * eval b P)) := by
      have : eval b P * ((hc.unit⁻¹ : Rˣ) : R) = 1 := by exact hc.mul_val_inv
      calc w ^ e = w ^ e * (eval b P * ((hc.unit⁻¹ : Rˣ) : R)) := by rw [this, mul_one]
        _ = _ := by ring
    rw [e3]
    exact Ideal.mul_mem_left _ _ (sub_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      (Ideal.mem_sup_right hkey))

theorem length_quotient_le_order_mul_pow [Infinite (ResidueField R)] {t : ℕ} (y : Fin (t + 1) → R)
    (hy : Ideal.span (Set.range y) = maximalIdeal R) {e : ℕ} (he : 1 ≤ e) {x : R}
    (hx : x ∈ maximalIdeal R ^ e) (hx' : x ∉ maximalIdeal R ^ (e + 1)) (q : ℕ) (A : Ideal R)
    (hxA : x ∈ A) (hmA : maximalIdeal R ^ q ≤ A) :
    Module.length R (R ⧸ A) ≤ (e : ℕ∞) * (q : ℕ∞) ^ t := by
  classical
  obtain ⟨w, z, i0, hz0, hspan, hxz⟩ := exists_linear_change_of_generators y hy he hx hx'
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => hspan ▸ Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
  let ex : Fin (t + 1) → ℕ := fun i => if i = i0 then 1 else q
  have h1 : Ideal.span {x} ⊔ Ideal.span (Set.range fun i => z i ^ ex i) ≤ A := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 hxA) (Ideal.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = i0
    · subst hi; simp [ex, hz0]
    · simp only [ex, if_neg hi]
      exact hmA (Ideal.pow_mem_pow (hzm i) q)
  have hprod : (∏ i, ((ex i : ℕ) : ℕ∞)) = (q : ℕ∞) ^ t := by
    rw [Fintype.prod_eq_mul_prod_compl i0]
    have h2 : ∀ i ∈ ({i0}ᶜ : Finset (Fin (t + 1))), ((ex i : ℕ) : ℕ∞) = q := fun i hi => by
      have : i ≠ i0 := by simpa using hi
      simp [ex, this]
    rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_compl,
      Finset.card_singleton, Fintype.card_fin]
    simp [ex]
  have h3 := length_quotient_pow_family_sup_le (t + 1) z ex (Ideal.span {x})
  have h4 := length_quotient_pow_family_sup_le 1 (fun _ => w) (fun _ => e) (Ideal.span (Set.range z))
  have e4 : Ideal.span (Set.range fun _ : Fin 1 => w ^ e) = Ideal.span {w ^ e} := by
    rw [Set.range_const]
  have e5 : Ideal.span (Set.range fun _ : Fin 1 => w) = Ideal.span {w} := by
    rw [Set.range_const]
  rw [e4, e5, sup_comm, ← hxz, sup_comm (Ideal.span (Set.range z)), hspan, length_quotient_maximalIdeal] at h4
  rw [hprod] at h3
  calc Module.length R (R ⧸ A) ≤ _ := length_quotient_le_of_le h1
    _ ≤ _ := h3
    _ ≤ (q : ℕ∞) ^ t * ((∏ _i : Fin 1, (e : ℕ∞)) * 1) := by gcongr
    _ = (e : ℕ∞) * (q : ℕ∞) ^ t := by simp [mul_comm]

lemma maximalIdeal_pow_le_of_multiplicative_filtration (a : ℕ → Ideal R) (ha_mul : ∀ i j, a i * a j ≤ a (i + j))
    (ha1 : maximalIdeal R ≤ a 1) : ∀ q, 1 ≤ q → maximalIdeal R ^ q ≤ a q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => simpa using ha1
  | succ q _ ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih ha1).trans (ha_mul q 1)

theorem izumiLinear_counting [Infinite (ResidueField R)] (t : ℕ) (y : Fin (t + 1) → R)
    (hy : Ideal.span (Set.range y) = maximalIdeal R)
    (a : ℕ → Ideal R) (ha_anti : Antitone a) (ha_mul : ∀ i j, a i * a j ≤ a (i + j))
    (ha1 : maximalIdeal R ≤ a 1)
    (C : ℕ) (hC : 0 < C) (P : (n : ℕ) → (Fin t → Fin (n + 1)) → R)
    (hP : ∀ n α, P n α ∈ a (n * C))
    (hind : ∀ n (c : (Fin t → Fin (n + 1)) → R), (∑ α, c α * P n α) ∈ a (n * C + 1) →
      ∀ α, c α ∈ maximalIdeal R) :
    ∀ (x : R) (e : ℕ), 1 ≤ e → x ∈ maximalIdeal R ^ e → x ∉ maximalIdeal R ^ (e + 1) →
      ∀ q, x ∈ a q → q < 2 * C * ((2 * C) ^ t + 1) * e := by
  classical
  intro x e he hx hx' q hxq
  by_contra hge
  push Not at hge
  set Q := e * (2 * C) ^ t + 1 with hQ
  set q0 := (Q + Q) * C with hq0
  have hq0le : q0 ≤ q := by
    refine le_trans ?_ hge
    rw [hq0, hQ]
    nlinarith [Nat.zero_le ((2 * C) ^ t)]
  have hq01 : 1 ≤ q0 := by rw [hq0]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hup := length_quotient_le_order_mul_pow y hy he hx hx' q0 (a q0) (ha_anti hq0le hxq) (maximalIdeal_pow_le_of_multiplicative_filtration a ha_mul ha1 q0 hq01)
  have hlow : ∀ n : ℕ, ((∑ k ∈ Finset.range n, (k + 1) ^ t : ℕ) : ℕ∞) ≤
      Module.length R (R ⧸ a (n * C)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : a (n * C + 1) ≤ a (n * C) := ha_anti (by omega)
      have h2 := length_add_card_le_of_independent h1 (P n) (hP n) (hind n)
      have h3 : Module.length R (R ⧸ a (n * C + 1)) ≤ Module.length R (R ⧸ a ((n + 1) * C)) :=
        length_quotient_le_of_le (ha_anti (by nlinarith))
      rw [Finset.sum_range_succ, Nat.cast_add]
      simp only [Fintype.card_fun, Fintype.card_fin] at h2
      calc _ ≤ Module.length R (R ⧸ a (n * C)) + (((n + 1) ^ t : ℕ) : ℕ∞) := add_le_add ih le_rfl
        _ ≤ _ := h2.trans h3
  have hl := hlow (Q + Q)
  rw [← hq0] at hl
  have hcomb : ((∑ k ∈ Finset.range (Q + Q), (k + 1) ^ t : ℕ) : ℕ∞) ≤ ((e * q0 ^ t : ℕ) : ℕ∞) := by
    exact_mod_cast hl.trans hup
  have hcomb' := Nat.cast_le.1 hcomb
  have hs := pow_le_sum_range_pow t Q
  have hlt : e * q0 ^ t < Q ^ (t + 1) := by
    calc e * q0 ^ t = (e * (2 * C) ^ t) * Q ^ t := by rw [hq0]; ring
      _ < Q * Q ^ t := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = Q ^ (t + 1) := by ring
  omega

end Foliation.AllRanks.Local.GoodLocus
