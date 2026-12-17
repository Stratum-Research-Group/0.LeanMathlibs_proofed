import Mathlib

open Finset

namespace Desingularization.LogResolution.PBasisDerivation

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [Algebra (ZMod p) R]

omit [Algebra (ZMod p) R] in
lemma natCast_pow_char (n : ℕ) : (n : R) ^ p = n := by
  have := map_natCast (frobenius R p) n
  rwa [frobenius_def] at this

lemma isUnit_natCast_of_not_dvd {n : ℕ} (h : ¬ p ∣ n) : IsUnit (n : R) := by
  have hz : (n : ZMod p) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
  simpa using (isUnit_iff_ne_zero.mpr hz).map (algebraMap (ZMod p) R)

lemma derivation_pow_char (D : Derivation (ZMod p) R R) (a : R) : D (a ^ p) = 0 := by
  rw [D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

lemma apply_pow_eq_mul_pow_sub_one (L : Module.End (ZMod p) R) (hL : ∀ x y, L (x * y) = x * L y + y * L x) (t : R) :
    ∀ n : ℕ, L (t ^ n) = n * t ^ (n - 1) * L t
  | 0 => by
      have h := hL 1 1
      simp only [mul_one] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linear_combination -h
  | n + 1 => by
      rw [pow_succ, hL, apply_pow_eq_mul_pow_sub_one L hL t n]
      rcases n with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]
        push_cast
        ring

lemma iterate_mul_eq_sum_choose (L : Module.End (ZMod p) R) (hL : ∀ x y, L (x * y) = x * L y + y * L x)
    (x y : R) : ∀ n : ℕ, (L ^ n) (x * y) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((L ^ ij.1) x * (L ^ ij.2) y)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (fun i j => (L ^ i) x * (L ^ j) y)]
    rw [pow_succ', Module.End.mul_apply, iterate_mul_eq_sum_choose L hL x y n, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [map_nsmul, hL, ← Nat.choose_symm_of_eq_add hij.symm, ← smul_add]
    simp only [pow_succ', Module.End.mul_apply]
    congr 1
    ring

lemma iterate_char_mul (L : Module.End (ZMod p) R) (hL : ∀ x y, L (x * y) = x * L y + y * L x)
    (x y : R) : (L ^ p) (x * y) = x * (L ^ p) y + y * (L ^ p) x := by
  rw [iterate_mul_eq_sum_choose L hL x y p, Finset.sum_eq_add_of_mem ((0 : ℕ), p) (p, 0) (by simp) (by simp)
    (by simp [hp.out.ne_zero])]
  · simp only [Nat.choose_zero_right, Nat.choose_self, one_smul, pow_zero, Module.End.one_apply]
    ring
  · rintro ⟨i, j⟩ hij ⟨h1, h2⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hi0 : i ≠ 0 := by rintro rfl; apply h1; simp at hij; simp [hij]
    have hj0 : j ≠ 0 := by rintro rfl; apply h2; simp at hij; simp [hij]
    rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff R p _).mpr
      (hp.out.dvd_choose_self hi0 (by omega)), zero_mul]

section
variable (L : Module.End (ZMod p) R) (hL : ∀ x y, L (x * y) = x * L y + y * L x)
  (τ : R) (hLτ : L τ = 1) (hLnat : ∀ n : ℕ, L n = 0)
include hL

include hLτ in
lemma iterate_pow_self_eq_factorial : ∀ k : ℕ, (L ^ k) (τ ^ k) = (k.factorial : R)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ L k, Module.End.mul_apply, apply_pow_eq_mul_pow_sub_one L hL τ (k + 1), hLτ, Nat.add_sub_cancel,
      mul_one, ← nsmul_eq_mul, map_nsmul, iterate_pow_self_eq_factorial k, Nat.factorial_succ, Nat.cast_mul,
      nsmul_eq_mul]

include hLτ hLnat in
lemma iterate_pow_eq_zero_of_lt (k m : ℕ) (h : k < m) : (L ^ m) (τ ^ k) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 + k := ⟨m - k - 1, by omega⟩
  rw [pow_add, pow_succ]
  simp only [Module.End.mul_apply]
  rw [iterate_pow_self_eq_factorial L hL τ hLτ, hLnat, map_zero]

end

section

lemma apply_one_eq_zero (L : Module.End (ZMod p) R) (hL : ∀ x y, L (x * y) = x * L y + y * L x) : L 1 = 0 := by
  have h := hL 1 1
  simp only [mul_one] at h
  linear_combination -h

def kerSubring (A : Subring R) (L : Module.End (ZMod p) R)
    (hL : ∀ x y, L (x * y) = x * L y + y * L x) : Subring R where
  carrier := {f | f ∈ A ∧ L f = 0}
  mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ =>
    ⟨A.mul_mem ha hb, by rw [hL, ha', hb', mul_zero, mul_zero, add_zero]⟩
  one_mem' := ⟨A.one_mem, apply_one_eq_zero L hL⟩
  add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨A.add_mem ha hb, by rw [map_add, ha', hb', add_zero]⟩
  zero_mem' := ⟨A.zero_mem, map_zero L⟩
  neg_mem' := fun ⟨ha, ha'⟩ => ⟨A.neg_mem ha, by rw [map_neg, ha', neg_zero]⟩

lemma mem_kerSubring {A : Subring R} {L : Module.End (ZMod p) R}
    {hL : ∀ x y, L (x * y) = x * L y + y * L x} {f : R} :
    f ∈ kerSubring A L hL ↔ f ∈ A ∧ L f = 0 := Iff.rfl

lemma iterate_mul_of_apply_eq_zero (L : Module.End (ZMod p) R) (hL : ∀ x y, L (x * y) = x * L y + y * L x)
    {c : R} (hc : L c = 0) (x : R) : ∀ n : ℕ, (L ^ n) (x * c) = c * (L ^ n) x
  | 0 => by simp [mul_comm]
  | n + 1 => by
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, iterate_mul_of_apply_eq_zero L hL hc x n, hL, hc,
      mul_zero, add_zero]

lemma iterate_mem_subring (A : Subring R) (L : Module.End (ZMod p) R) (hA : ∀ f ∈ A, L f ∈ A) :
    ∀ n : ℕ, ∀ f ∈ A, (L ^ n) f ∈ A
  | 0 => fun f hf => by simpa using hf
  | n + 1 => fun f hf => by
    rw [pow_succ', Module.End.mul_apply]; exact hA _ (iterate_mem_subring A L hA n f hf)

lemma coeff_eq_zero_of_sum_pow_mul_ker_eq_zero (L : Module.End (ZMod p) R) (hL : ∀ x y, L (x * y) = x * L y + y * L x)
    (τ : R) (hLτ : L τ = 1) (hLnat : ∀ n : ℕ, L n = 0)
    (hfact : ∀ n < p, IsUnit (n.factorial : R)) :
    ∀ n ≤ p, ∀ c : Fin p → R, (∀ k, L (c k) = 0) → (∀ k : Fin p, n ≤ (k : ℕ) → c k = 0) →
      ∑ k : Fin p, τ ^ (k : ℕ) * c k = 0 → ∀ k, c k = 0 := by
  intro n
  induction n with
  | zero => intro _ c _ h _ k; exact h k (Nat.zero_le _)
  | succ n ih =>
    intro hn c hcL h hs
    have hnp : n < p := by omega
    have key : c ⟨n, hnp⟩ * (n.factorial : R) = 0 := by
      have := congrArg (L ^ n) hs
      rw [map_sum, map_zero, Finset.sum_eq_single ⟨n, hnp⟩] at this
      · rwa [iterate_mul_of_apply_eq_zero L hL (hcL _), iterate_pow_self_eq_factorial L hL τ hLτ] at this
      · intro j _ hj
        rw [iterate_mul_of_apply_eq_zero L hL (hcL _)]
        rcases lt_or_gt_of_ne (fun e => hj (Fin.ext e)) with hlt | hgt
        · rw [iterate_pow_eq_zero_of_lt L hL τ hLτ hLnat _ _ hlt, mul_zero]
        · rw [h j hgt, zero_mul]
      · simp
    apply ih (by omega) c hcL _ hs
    intro i hi
    rcases Nat.lt_or_ge n i with hlt | hge
    · exact h i hlt
    · have : i = ⟨n, hnp⟩ := Fin.ext (by simp; omega)
      subst this
      exact ((hfact n hnp).mul_left_eq_zero).mp key

lemma exists_eq_sum_pow_mul_ker_of_iterate_eq_zero (A : Subring R) (L : Module.End (ZMod p) R)
    (hL : ∀ x y, L (x * y) = x * L y + y * L x) (τ : R) (hLτ : L τ = 1)
    (hLnat : ∀ n : ℕ, L n = 0) (hfact : ∀ n < p, IsUnit (n.factorial : R))
    (hA : ∀ f ∈ A, L f ∈ A) (hτA : τ ∈ A) (hpow : ∀ b : R, b ^ p ∈ A)
    (hLp : ∀ b : R, L (b ^ p) = 0) :
    ∀ n ≤ p, ∀ f ∈ A, (L ^ n) f = 0 → ∃ c : Fin p → R, (∀ k, c k ∈ A ∧ L (c k) = 0) ∧
      f = ∑ k : Fin p, τ ^ (k : ℕ) * c k ∧ ∀ k : Fin p, n ≤ (k : ℕ) → c k = 0 := by
  intro n
  induction n with
  | zero =>
    intro _ f _ hf
    simp only [pow_zero, Module.End.one_apply] at hf
    refine ⟨0, fun k => ⟨A.zero_mem, map_zero L⟩, ?_, fun _ _ => rfl⟩
    simp [hf]
  | succ n ih =>
    intro hn f hfA hf
    have hnp : n < p := by omega
    have hgA : (L ^ n) f ∈ A := iterate_mem_subring A L hA n f hfA
    have hg : L ((L ^ n) f) = 0 := by rw [← Module.End.mul_apply, ← pow_succ']; exact hf
    obtain ⟨w, hw⟩ : ∃ w : R, w * (n.factorial : R) = 1 := ⟨_, (hfact n hnp).val_inv_mul⟩
    have hwp : w ^ p * (n.factorial : R) = 1 := by
      have := congrArg (· ^ p) hw
      simp only [mul_pow, one_pow, natCast_pow_char] at this
      exact this
    have hwpow : w = w ^ p := by linear_combination (-w) * hwp + w ^ p * hw
    have hwA : w ∈ A := by rw [hwpow]; exact hpow w
    have hLw : L w = 0 := by rw [hwpow]; exact hLp w
    set e := w * (L ^ n) f with he
    have heA : e ∈ A := A.mul_mem hwA hgA
    have hLe : L e = 0 := by rw [he, hL, hg, hLw, mul_zero, mul_zero, add_zero]
    obtain ⟨c, hc, hfc, hz⟩ := ih (by omega) (f - τ ^ n * e)
      (A.sub_mem hfA (A.mul_mem (A.pow_mem hτA n) heA)) (by
        rw [map_sub, iterate_mul_of_apply_eq_zero L hL hLe, iterate_pow_self_eq_factorial L hL τ hLτ, he]
        linear_combination (-((L ^ n) f)) * hw)
    refine ⟨Function.update c ⟨n, hnp⟩ e, fun k => ?_, ?_, ?_⟩
    · by_cases hk : k = ⟨n, hnp⟩
      · subst hk; simp only [Function.update_self]; exact ⟨heA, hLe⟩
      · rw [Function.update_of_ne hk]; exact hc k
    · have hsum : ∑ k : Fin p, τ ^ (k : ℕ) * Function.update c ⟨n, hnp⟩ e k
          = ∑ k : Fin p, τ ^ (k : ℕ) * c k + τ ^ n * e := by
        rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨n, hnp⟩]
        · simp [hz ⟨n, hnp⟩ le_rfl]
        · intro j _ hj
          simp [Function.update_of_ne hj]
        · simp
      rw [hsum, ← hfc]
      ring
    · intro i hi
      rw [Function.update_of_ne (by intro e; subst e; simp at hi)]
      exact hz i (by omega)

lemma sum_eq_sum_sum_fin_cons {D : ℕ} (G : (Fin (D + 1) → Fin p) → R) :
    ∑ I, G I = ∑ k : Fin p, ∑ I' : Fin D → Fin p, G (Fin.cons k I') := by
  rw [← (Fin.consEquiv (fun _ => Fin p)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma prod_pow_fin_cons {D : ℕ} (τ : Fin (D + 1) → R) (k : Fin p) (I' : Fin D → Fin p) :
    (∏ i, τ i ^ ((Fin.cons k I' : Fin (D + 1) → Fin p) i : ℕ))
      = τ 0 ^ (k : ℕ) * ∏ i, τ i.succ ^ (I' i : ℕ) := by
  rw [Fin.prod_univ_succ]
  simp

lemma pow_char_coeff_eq_zero_of_sum_prod_pow_eq_zero : ∀ (D : ℕ) (L : Fin D → Module.End (ZMod p) R) (τ : Fin D → R),
    (∀ i x y, L i (x * y) = x * L i y + y * L i x) → (∀ i (b : R), L i (b ^ p) = 0) →
    (∀ i k, L i (τ k) = if i = k then 1 else 0) → (∀ i (n : ℕ), L i n = 0) →
    (∀ n < p, IsUnit (n.factorial : R)) →
    ∀ a : (Fin D → Fin p) → R, ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p = 0 → ∀ I, a I ^ p = 0
  | 0, L, τ, _, _, _, _, _, a, h, I => by
      rw [Fintype.sum_unique, Fin.prod_univ_zero, one_mul] at h
      rwa [Subsingleton.elim I (@default (Fin 0 → Fin p) Unique.instInhabited)]
  | D + 1, L, τ, hL, hLp, hLτ, hLnat, hfact, a, h, I => by
      have hc0 : ∀ k : Fin p, L 0 (∑ I' : Fin D → Fin p,
          (∏ i, τ i.succ ^ (I' i : ℕ)) * a (Fin.cons k I') ^ p) = 0 := fun k =>
        (mem_kerSubring.1 (Subring.sum_mem (kerSubring ⊤ (L 0) (hL 0)) fun I' _ =>
          Subring.mul_mem _ (Subring.prod_mem _ fun i _ => Subring.pow_mem _
            (mem_kerSubring.2 ⟨Subring.mem_top _, by simp [hLτ, (Fin.succ_ne_zero i).symm]⟩) _)
            (mem_kerSubring.2 ⟨Subring.mem_top _, hLp 0 _⟩))).2
      have hsum : ∑ k : Fin p, τ 0 ^ (k : ℕ) * ∑ I' : Fin D → Fin p,
          (∏ i, τ i.succ ^ (I' i : ℕ)) * a (Fin.cons k I') ^ p = 0 := by
        rw [← h, sum_eq_sum_sum_fin_cons]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        refine Finset.sum_congr rfl fun I' _ => ?_
        rw [prod_pow_fin_cons]
        ring
      have hck := coeff_eq_zero_of_sum_pow_mul_ker_eq_zero (L 0) (hL 0) (τ 0) (by simp [hLτ]) (hLnat 0) hfact p le_rfl _ hc0
        (fun k hk => absurd k.isLt (by omega)) hsum
      have := pow_char_coeff_eq_zero_of_sum_prod_pow_eq_zero D (fun i => L i.succ) (fun i => τ i.succ) (fun i => hL _) (fun i => hLp _)
        (fun i k => by simp [hLτ]) (fun i => hLnat _) hfact (fun I' => a (Fin.cons (I 0) I'))
        (hck (I 0)) (Fin.tail I)
      rwa [Fin.cons_self_tail] at this

lemma exists_eq_sum_prod_pow_mul_pow_char : ∀ (D : ℕ) (L : Fin D → Module.End (ZMod p) R) (τ : Fin D → R) (A : Subring R),
    (∀ i x y, L i (x * y) = x * L i y + y * L i x) → (∀ i (b : R), L i (b ^ p) = 0) →
    (∀ i k, L i (τ k) = if i = k then 1 else 0) → (∀ i (n : ℕ), L i n = 0) →
    (∀ n < p, IsUnit (n.factorial : R)) → (∀ i f, (L i ^ p) f = 0) →
    (∀ i k f, L i (L k f) = L k (L i f)) → (∀ i, ∀ f ∈ A, L i f ∈ A) → (∀ i, τ i ∈ A) →
    (∀ b : R, b ^ p ∈ A) → (∀ f ∈ A, (∀ i, L i f = 0) → ∃ b, f = b ^ p) →
    ∀ f ∈ A, ∃ a : (Fin D → Fin p) → R, f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p
  | 0, L, τ, A, _, _, _, _, _, _, _, _, _, _, hbot, f, hf => by
      obtain ⟨b, rfl⟩ := hbot f hf (fun i => i.elim0)
      exact ⟨fun _ => b, by rw [Fintype.sum_unique]; simp⟩
  | D + 1, L, τ, A, hL, hLp, hLτ, hLnat, hfact, hLpow, hcomm, hA, hτA, hpow, hbot, f, hf => by
      obtain ⟨c, hc, hfc, -⟩ := exists_eq_sum_pow_mul_ker_of_iterate_eq_zero A (L 0) (hL 0) (τ 0) (by simp [hLτ]) (hLnat 0) hfact
        (hA 0) (hτA 0) hpow (hLp 0) p le_rfl f hf (hLpow 0 f)
      have hrec : ∀ k, ∃ a' : (Fin D → Fin p) → R,
          c k = ∑ I', (∏ i, τ i.succ ^ (I' i : ℕ)) * a' I' ^ p := fun k =>
        exists_eq_sum_prod_pow_mul_pow_char D (fun i => L i.succ) (fun i => τ i.succ) (kerSubring A (L 0) (hL 0))
          (fun i => hL _) (fun i => hLp _) (fun i k => by simp [hLτ]) (fun i => hLnat _) hfact
          (fun i => hLpow _) (fun i k => hcomm _ _)
          (fun i g hg => mem_kerSubring.2 ⟨hA _ _ (mem_kerSubring.1 hg).1,
            by rw [hcomm, (mem_kerSubring.1 hg).2, map_zero]⟩)
          (fun i => mem_kerSubring.2 ⟨hτA _, by simp [hLτ, (Fin.succ_ne_zero i).symm]⟩)
          (fun b => mem_kerSubring.2 ⟨hpow b, hLp 0 b⟩)
          (fun g hg hg' => hbot g (mem_kerSubring.1 hg).1
            (fun i => Fin.cases (motive := fun i => L i g = 0) (mem_kerSubring.1 hg).2 hg' i))
          (c k) (mem_kerSubring.2 (hc k))
      choose a' ha' using hrec
      refine ⟨fun I => a' (I 0) (Fin.tail I), ?_⟩
      rw [hfc, sum_eq_sum_sum_fin_cons]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ha' k, mul_sum]
      refine Finset.sum_congr rfl fun I' _ => ?_
      rw [prod_pow_fin_cons]
      simp only [Fin.cons_zero, Fin.tail_cons]
      ring

end

def IsPBasisPowUnique (p : ℕ) {R : Type*} [CommRing R] {D : ℕ} (t : Fin D → R) : Prop :=
  (∀ f : R, ∃ a : (Fin D → Fin p) → R, f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p) ∧
  ∀ a : (Fin D → Fin p) → R, ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p = 0 → ∀ I, a I ^ p = 0

section
variable {D : ℕ}

def eqLocusSubring (E F : Module.End (ZMod p) R) (hE : ∀ x y, E (x * y) = x * E y + y * E x)
    (hF : ∀ x y, F (x * y) = x * F y + y * F x) : Subring R where
  carrier := {f | E f = F f}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [hE, hF, ha, hb]
  one_mem' := by simp only [Set.mem_ofPred_eq, apply_one_eq_zero E hE, apply_one_eq_zero F hF]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add] at *
    rw [ha, hb]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, map_neg] at *
    rw [ha]

lemma derivation_sum_smul_apply (c : Fin D → R) (d : Fin D → Derivation (ZMod p) R R) (x : R) :
    (∑ j, c j • d j) x = ∑ j, c j * d j x := by
  have : ∀ s : Finset (Fin D), (∑ j ∈ s, c j • d j) x = ∑ j ∈ s, c j * d j x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply,
        ih, smul_eq_mul]
  exact this _

lemma apply_eq_sum_mul_derivation_of_isPBasisPowUnique {t : Fin D → R} (hB : IsPBasisPowUnique p t) (d : Fin D → Derivation (ZMod p) R R)
    (hdt : ∀ i j, d j (t i) = if i = j then 1 else 0)
    (E : Module.End (ZMod p) R) (hE : ∀ x y, E (x * y) = x * E y + y * E x)
    (hEp : ∀ a : R, E (a ^ p) = 0) (f : R) : E f = ∑ j, E (t j) * d j f := by
  let δF : Derivation (ZMod p) R R := ∑ j, E (t j) • d j
  have hF : ∀ x y, (δF : Module.End (ZMod p) R) (x * y)
      = x * (δF : Module.End (ZMod p) R) y + y * (δF : Module.End (ZMod p) R) x := by
    intro x y; simp only [Derivation.coeFn_coe, δF.leibniz, smul_eq_mul]
  have hmem : f ∈ eqLocusSubring E (δF : Module.End (ZMod p) R) hE hF := by
    obtain ⟨a, rfl⟩ := hB.1 f
    refine Subring.sum_mem _ fun I _ => Subring.mul_mem _ (Subring.prod_mem _ fun i _ =>
      Subring.pow_mem _ ?_ _) ?_
    · show E (t i) = δF (t i)
      rw [derivation_sum_smul_apply]
      simp [hdt]
    · show E (a I ^ p) = δF (a I ^ p)
      rw [hEp, derivation_pow_char]
  have h : E f = δF f := hmem
  rw [h, derivation_sum_smul_apply]

lemma eq_zero_of_isUnit_jacobian_det {t τ : Fin D → R} (hB : IsPBasisPowUnique p t) (d : Fin D → Derivation (ZMod p) R R)
    (hdt : ∀ i j, d j (t i) = if i = j then 1 else 0)
    (hJ : IsUnit (Matrix.of fun i j => d j (τ i)).det)
    (E : Module.End (ZMod p) R) (hE : ∀ x y, E (x * y) = x * E y + y * E x)
    (hEp : ∀ a : R, E (a ^ p) = 0) (hEτ : ∀ m, E (τ m) = 0) (f : R) : E f = 0 := by
  set A : Matrix (Fin D) (Fin D) R := Matrix.of fun i j => d j (τ i) with hA
  have hv : A.mulVec (fun j => E (t j)) = 0 := by
    funext m
    rw [Pi.zero_apply, ← hEτ m, apply_eq_sum_mul_derivation_of_isPBasisPowUnique hB d hdt E hE hEp]
    simp [Matrix.mulVec, dotProduct, hA, mul_comm]
  have hv0 : (fun j => E (t j)) = 0 := by
    have := congrArg (A⁻¹.mulVec) hv
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJ, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  rw [apply_eq_sum_mul_derivation_of_isPBasisPowUnique hB d hdt E hE hEp]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [show E (t j) = 0 from congrFun hv0 j, zero_mul]

lemma mul_derivation_pow {t : Fin D → R} (d : Fin D → Derivation (ZMod p) R R)
    (hdt : ∀ i j, d j (t i) = if i = j then 1 else 0) (i j : Fin D) (n : ℕ) :
    t j * d j (t i ^ n) = (if j = i then (n : R) else 0) * t i ^ n := by
  rw [Derivation.leibniz_pow, hdt]
  by_cases h : j = i
  · subst h
    rcases n with _ | m
    · simp
    · simp only [if_true, smul_eq_mul, nsmul_eq_mul, mul_one, Nat.add_sub_cancel, pow_succ]
      ring
  · simp [h, Ne.symm h]

lemma mul_derivation_finset_prod_pow {t : Fin D → R} (d : Fin D → Derivation (ZMod p) R R)
    (hdt : ∀ i j, d j (t i) = if i = j then 1 else 0) (j : Fin D) (n : Fin D → ℕ)
    (s : Finset (Fin D)) :
    t j * d j (∏ i ∈ s, t i ^ n i) = (if j ∈ s then (n j : R) else 0) * ∏ i ∈ s, t i ^ n i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have e : t j * d j (t i ^ n i * ∏ k ∈ s, t k ^ n k)
        = t i ^ n i * (t j * d j (∏ k ∈ s, t k ^ n k))
          + (∏ k ∈ s, t k ^ n k) * (t j * d j (t i ^ n i)) := by
      rw [(d j).leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e, ih, mul_derivation_pow d hdt]
    by_cases hji : j = i
    · subst hji
      simp [hi]
      ring
    · simp [hji]
      ring

lemma exists_eq_pow_of_forall_derivation_eq_zero {t : Fin D → R} (hB : IsPBasisPowUnique p t) (d : Fin D → Derivation (ZMod p) R R)
    (hdt : ∀ i j, d j (t i) = if i = j then 1 else 0) {f : R} (hf : ∀ j, d j f = 0) :
    ∃ b : R, f = b ^ p := by
  obtain ⟨a, rfl⟩ := hB.1 f
  have key : ∀ j, ∑ I, (∏ i, t i ^ (I i : ℕ)) * (((I j : ℕ) : R) * a I) ^ p = 0 := by
    intro j
    have e : ∑ I, (∏ i, t i ^ (I i : ℕ)) * (((I j : ℕ) : R) * a I) ^ p
        = t j * d j (∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p) := by
      rw [map_sum, mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [(d j).leibniz, derivation_pow_char, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
        mul_left_comm, mul_derivation_finset_prod_pow d hdt j (fun i => (I i : ℕ)) Finset.univ, mul_pow,
        natCast_pow_char]
      simp only [Finset.mem_univ, if_true]
      ring
    rw [e, hf, mul_zero]
  have hcoef : ∀ I : Fin D → Fin p, I ≠ 0 → a I ^ p = 0 := by
    intro I hI
    obtain ⟨j, hj⟩ : ∃ j, I j ≠ 0 := by
      by_contra h; exact hI (funext fun j => not_not.mp fun hj => h ⟨j, hj⟩)
    have h := hB.2 _ (key j) I
    rw [mul_pow, natCast_pow_char] at h
    refine (isUnit_natCast_of_not_dvd (fun h' => hj (Fin.ext ?_))).mul_right_eq_zero.mp h
    exact Nat.eq_zero_of_dvd_of_lt h' (I j).isLt
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine ⟨a 0, ?_⟩
  rw [Finset.sum_eq_single 0]
  · simp
  · intro I _ hI
    rw [hcoef I hI, mul_zero]
  · simp

lemma iterate_eq_zero_of_apply_eq_zero (L : Module.End (ZMod p) R) {y : R} (hy : L y = 0) (n : ℕ) (hn : 1 ≤ n) :
    (L ^ n) y = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, Module.End.mul_apply, hy, map_zero]

theorem isPBasisPowUnique_of_isUnit_det {t τ : Fin D → R} (hB : IsPBasisPowUnique p t) (d : Fin D → Derivation (ZMod p) R R)
    (hdt : ∀ i j, d j (t i) = if i = j then 1 else 0)
    (hJ : IsUnit (Matrix.of fun i j => d j (τ i)).det) : IsPBasisPowUnique p τ := by
  set A : Matrix (Fin D) (Fin D) R := Matrix.of fun i j => d j (τ i) with hA
  have hJt : IsUnit A.transpose.det := by rwa [Matrix.det_transpose]
  set B := A.transpose⁻¹ with hBdef
  have hBA : B * A.transpose = 1 := Matrix.nonsing_inv_mul _ hJt
  have hAB : A.transpose * B = 1 := Matrix.mul_nonsing_inv _ hJt
  let δ : Fin D → Derivation (ZMod p) R R := fun i => ∑ j, B i j • d j
  let L : Fin D → Module.End (ZMod p) R := fun i => (δ i : R →ₗ[ZMod p] R)
  have hLapply : ∀ i x, L i x = ∑ j, B i j * d j x := fun i x => derivation_sum_smul_apply _ _ x
  have hL : ∀ i x y, L i (x * y) = x * L i y + y * L i x := by
    intro i x y; simp only [L, Derivation.coeFn_coe, (δ i).leibniz, smul_eq_mul]
  have hLp : ∀ i (b : R), L i (b ^ p) = 0 := fun i b => derivation_pow_char (δ i) b
  have hLnat : ∀ i (n : ℕ), L i n = 0 := fun i n => (δ i).map_natCast n
  have hLτ : ∀ i k, L i (τ k) = if i = k then 1 else 0 := by
    intro i k
    rw [hLapply]
    have := congrFun (congrFun hBA i) k
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]
    simp [hA]
  have hconst : ∀ i (c : Prop) [Decidable c], L i (if c then (1 : R) else 0) = 0 := by
    intro i c _
    split_ifs
    · exact apply_one_eq_zero _ (hL i)
    · exact map_zero _
  have hcomm : ∀ i k f, L i (L k f) = L k (L i f) := by
    intro i k f
    have := eq_zero_of_isUnit_jacobian_det hB d hdt hJ (L i * L k - L k * L i) (by
      intro x y
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hL, map_add]
      ring) (by
      intro a
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hLp, map_zero, sub_zero]) (by
      intro m
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hLτ, hconst, sub_zero]) f
    simpa [sub_eq_zero] using this
  have hLpow : ∀ i f, (L i ^ p) f = 0 := by
    intro i
    have hp1 : (L i ^ p) = L i ^ (p - 1) * L i := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    refine eq_zero_of_isUnit_jacobian_det hB d hdt hJ (L i ^ p) (iterate_char_mul (L i) (hL i)) ?_ ?_
    · intro a; rw [hp1, Module.End.mul_apply, hLp, map_zero]
    · intro m
      rw [hp1, Module.End.mul_apply, hLτ]
      exact iterate_eq_zero_of_apply_eq_zero (L i) (hconst i _) (p - 1) (by have := hp.out.two_le; omega)
  have hfact : ∀ n < p, IsUnit (n.factorial : R) := fun n hn =>
    isUnit_natCast_of_not_dvd (by rw [hp.out.dvd_factorial]; omega)
  have hbot : ∀ f ∈ (⊤ : Subring R), (∀ i, L i f = 0) → ∃ b, f = b ^ p := by
    intro f _ hf0
    apply exists_eq_pow_of_forall_derivation_eq_zero hB d hdt
    intro j
    have e : ∑ i, A i j * L i f = d j f := by
      simp only [hLapply, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ k, ∑ i, A i j * (B i k * d k f) = (if j = k then 1 else 0) * d k f := by
        intro k
        have := congrFun (congrFun hAB j) k
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        rw [← this, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.transpose_apply]
        ring
      simp [h1]
    rw [← e]
    simp [hf0]
  exact ⟨fun f => exists_eq_sum_prod_pow_mul_pow_char D L τ ⊤ hL hLp hLτ hLnat hfact hLpow hcomm (fun _ _ _ => Subring.mem_top _)
      (fun _ => Subring.mem_top _) (fun _ => Subring.mem_top _) hbot f (Subring.mem_top f),
    fun a ha I => pow_char_coeff_eq_zero_of_sum_prod_pow_eq_zero D L τ hL hLp hLτ hLnat hfact a ha I⟩

end

end Desingularization.LogResolution.PBasisDerivation
