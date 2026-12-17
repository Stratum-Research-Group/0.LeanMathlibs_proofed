import Desingularization.SemistableReduction.ImmediateRadicialExtensions.OrthogonalResidueLift
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GradedExtensions

open Desingularization.SemistableReduction.AlgClosedValuedFields.ImmediateExtensions

variable {p : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p] {v : Valuation K ℝ≥0} {a : ℕ}

def IsMonomialValue (p : ℕ) (v : Valuation K ℝ≥0) (x : Fin a → K) (γ : ℝ≥0) : Prop :=
  ∃ (I : Fin a → Fin p) (c : K), c ≠ 0 ∧ γ = v (basisMonomial x I) * v c ^ p

def IsValueIndependent (p : ℕ) (v : Valuation K ℝ≥0) (x : Fin a → K) : Prop :=
  (∀ i, x i ≠ 0) ∧ ∀ (I J : Fin a → Fin p) (c d : K), c ≠ 0 → d ≠ 0 →
    v (basisMonomial x I) * v c ^ p = v (basisMonomial x J) * v d ^ p → I = J

variable {x : Fin a → K}

lemma basisMonomial_ne_zero (hx : ∀ i, x i ≠ 0) {N : ℕ} (I : Fin a → Fin N) : basisMonomial x I ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx i)

lemma isMonomialValue_valuation_pow {e : K} (he : e ≠ 0) : IsMonomialValue p v x (v e ^ p) :=
  ⟨0, e, he, by rw [basisMonomial_zero, map_one, one_mul]⟩

lemma ne_zero_of_isMonomialValue (hx : ∀ i, x i ≠ 0) {γ : ℝ≥0} (h : IsMonomialValue p v x γ) : γ ≠ 0 := by
  obtain ⟨I, c, hc, rfl⟩ := h
  exact mul_ne_zero ((Valuation.ne_zero_iff v).2 (basisMonomial_ne_zero hx I))
    (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hc))

lemma isMonomialValue_mul (hx : ∀ i, x i ≠ 0) {γ δ : ℝ≥0} (h1 : IsMonomialValue p v x γ) (h2 : IsMonomialValue p v x δ) :
    IsMonomialValue p v x (γ * δ) := by
  obtain ⟨I, c, hc, rfl⟩ := h1
  obtain ⟨J, d, hd, rfl⟩ := h2
  obtain ⟨L, f, hf⟩ := exists_basisMonomial_mul_eq_pow_mul (y := x) I J
  have hf0 : f ≠ 0 := fun h => by
    rw [h, zero_pow hp.out.ne_zero, zero_mul] at hf
    exact mul_ne_zero (basisMonomial_ne_zero hx I) (basisMonomial_ne_zero hx J) hf
  refine ⟨L, f * c * d, mul_ne_zero (mul_ne_zero hf0 hc) hd, ?_⟩
  have : v (basisMonomial x I) * v (basisMonomial x J) = v (basisMonomial x L) * v f ^ p := by
    rw [← map_mul, hf, map_mul, map_pow, mul_comm]
  calc v (basisMonomial x I) * v c ^ p * (v (basisMonomial x J) * v d ^ p)
      = (v (basisMonomial x I) * v (basisMonomial x J)) * (v c ^ p * v d ^ p) := by ring
    _ = _ := by rw [this, map_mul, map_mul, mul_pow, mul_pow]; ring

lemma isMonomialValue_one : IsMonomialValue p v x 1 := by
  have := isMonomialValue_valuation_pow (p := p) (v := v) (x := x) (one_ne_zero (α := K))
  simpa using this

lemma isMonomialValue_pow (hx : ∀ i, x i ≠ 0) {γ : ℝ≥0} (h : IsMonomialValue p v x γ) (n : ℕ) : IsMonomialValue p v x (γ ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isMonomialValue_one
  | succ n ih => rw [pow_succ]; exact isMonomialValue_mul hx ih h

lemma isMonomialValue_inv (hx : ∀ i, x i ≠ 0) {γ : ℝ≥0} (h : IsMonomialValue p v x γ) : IsMonomialValue p v x γ⁻¹ := by
  have h0 := ne_zero_of_isMonomialValue hx h
  obtain ⟨I, c, hc, hγ⟩ := h
  have he : (basisMonomial x I * c ^ p)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (basisMonomial_ne_zero hx I) (pow_ne_zero _ hc))
  have hv : v (basisMonomial x I * c ^ p)⁻¹ = γ⁻¹ := by rw [map_inv₀, map_mul, map_pow, hγ]
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_lt.le).symm
  have key : γ⁻¹ = γ ^ (p - 1) * v (basisMonomial x I * c ^ p)⁻¹ ^ p := by
    rw [hv]
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, hp1⟩
    have hq' : p - 1 = q := by omega
    rw [hq', hq, pow_succ γ⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul]
  rw [key]
  exact isMonomialValue_mul hx (isMonomialValue_pow hx ⟨I, c, hc, hγ⟩ _) (isMonomialValue_valuation_pow he)

lemma isMonomialValue_zpow (hx : ∀ i, x i ≠ 0) {γ : ℝ≥0} (h : IsMonomialValue p v x γ) (n : ℤ) : IsMonomialValue p v x (γ ^ n) := by
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact isMonomialValue_pow hx h m
  | negSucc m => rw [zpow_negSucc]; exact isMonomialValue_inv hx (isMonomialValue_pow hx h _)

lemma isMonomialValue_of_pow (hx : ∀ i, x i ≠ 0) {γ : ℝ≥0} (hγ0 : γ ≠ 0) {m : ℕ} (hm0 : 0 < m) (hmp : m < p)
    (h1 : IsMonomialValue p v x (γ ^ m)) (h2 : IsMonomialValue p v x (γ ^ p)) : IsMonomialValue p v x γ := by
  have hcop : Nat.Coprime m p := Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (Nat.not_dvd_of_pos_of_lt hm0 hmp))
  have hb : (1 : ℤ) = m * Nat.gcdA m p + p * Nat.gcdB m p := by
    have := Nat.gcd_eq_gcd_ab m p
    rw [Nat.Coprime.gcd_eq_one hcop] at this
    exact_mod_cast this
  have : γ = (γ ^ m) ^ (Nat.gcdA m p) * (γ ^ p) ^ (Nat.gcdB m p) := by
    rw [← zpow_natCast γ m, ← zpow_natCast γ p, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hγ0, ← hb,
      zpow_one]
  rw [this]
  exact isMonomialValue_mul hx (isMonomialValue_zpow hx h1 _) (isMonomialValue_zpow hx h2 _)

theorem isValueIndependent_snoc (h : IsValueIndependent p v x) {g : K} (hg : g ≠ 0) (hno : ¬ IsMonomialValue p v x (v g)) :
    IsValueIndependent p v (Fin.snoc x g : Fin (a + 1) → K) := by
  have hx := h.1
  have hg0 : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  refine ⟨fun i => Fin.lastCases (by simpa using hg) (fun j => by simpa using hx j) i, ?_⟩
  have asym : ∀ (I J : Fin (a + 1) → Fin p) (c d : K), c ≠ 0 → d ≠ 0 →
      (I (Fin.last a) : ℕ) < J (Fin.last a) →
      v (basisMonomial (Fin.snoc x g : Fin (a + 1) → K) I) * v c ^ p =
        v (basisMonomial (Fin.snoc x g : Fin (a + 1) → K) J) * v d ^ p → False := by
    intro I J c d hc hd hlt heq
    rw [basisMonomial_snoc, basisMonomial_snoc] at heq
    simp only [map_mul, map_pow] at heq
    have hY : IsMonomialValue p v x (v (basisMonomial x (Fin.init J)) * v d ^ p) := ⟨_, d, hd, rfl⟩
    have hY0 := ne_zero_of_isMonomialValue hx hY
    have hji : v g ^ (J (Fin.last a) : ℕ) = v g ^ (I (Fin.last a) : ℕ) *
        v g ^ ((J (Fin.last a) : ℕ) - I (Fin.last a)) := by
      rw [← pow_add]; congr 1; omega
    have e1 : v g ^ (I (Fin.last a) : ℕ) * (v (basisMonomial x (Fin.init I)) * v c ^ p) =
        v g ^ (I (Fin.last a) : ℕ) * (v g ^ ((J (Fin.last a) : ℕ) - I (Fin.last a)) *
          (v (basisMonomial x (Fin.init J)) * v d ^ p)) := by
      calc _ = v g ^ (I (Fin.last a) : ℕ) * v (basisMonomial x (Fin.init I)) * v c ^ p := by ring
        _ = v g ^ (J (Fin.last a) : ℕ) * v (basisMonomial x (Fin.init J)) * v d ^ p := heq
        _ = _ := by rw [hji]; ring
    have e2 := (mul_left_cancel₀ (pow_ne_zero _ hg0) e1).symm
    have e3 : v g ^ ((J (Fin.last a) : ℕ) - I (Fin.last a)) =
        (v (basisMonomial x (Fin.init I)) * v c ^ p) * (v (basisMonomial x (Fin.init J)) * v d ^ p)⁻¹ := by
      rw [← e2, mul_inv_cancel_right₀ hY0]
    have hm : IsMonomialValue p v x (v g ^ ((J (Fin.last a) : ℕ) - I (Fin.last a))) := by
      rw [e3]; exact isMonomialValue_mul hx ⟨_, c, hc, rfl⟩ (isMonomialValue_inv hx hY)
    exact hno (isMonomialValue_of_pow hx hg0 (by omega) (by have := (J (Fin.last a)).2; omega) hm (isMonomialValue_valuation_pow hg))
  intro I J c d hc hd heq
  rcases lt_trichotomy (I (Fin.last a) : ℕ) (J (Fin.last a)) with hl | hl | hl
  · exact (asym I J c d hc hd hl heq).elim
  · have hl' : I (Fin.last a) = J (Fin.last a) := Fin.ext hl
    rw [basisMonomial_snoc, basisMonomial_snoc, hl'] at heq
    simp only [map_mul, map_pow, mul_assoc] at heq
    have := h.2 _ _ c d hc hd (mul_left_cancel₀ (pow_ne_zero _ hg0) heq)
    rw [← Fin.snoc_init_self I, ← Fin.snoc_init_self J, this, hl']
  · exact (asym J I d c hd hc hl heq.symm).elim

def intModFin (n : ℤ) : Fin p := ⟨(n % p).toNat, by
  have h1 := Int.emod_nonneg n (by exact_mod_cast hp.out.ne_zero : (p : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos n (by exact_mod_cast hp.out.pos : (0 : ℤ) < p)
  omega⟩

lemma prod_zpow_valuation_eq_mul_pow (hx : ∀ i, x i ≠ 0) (n : Fin a → ℤ) :
    ∏ i, v (x i) ^ n i = v (basisMonomial x (fun i => intModFin (p := p) (n i))) * v (∏ i, x i ^ (n i / p)) ^ p := by
  rw [basisMonomial, map_prod, map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h0 : v (x i) ≠ 0 := (Valuation.ne_zero_iff v).2 (hx i)
  rw [map_pow, map_zpow₀, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ h0]
  congr 1
  have := Int.emod_add_ediv_mul (n i) p
  have h1 := Int.emod_nonneg (n i) (by exact_mod_cast hp.out.ne_zero : (p : ℤ) ≠ 0)
  simp only [intModFin]
  rw [Int.toNat_of_nonneg h1]
  linarith

theorem valIndep_of_isValueIndependent (h : IsValueIndependent p v x) : Desingularization.MultiplicativelyIndependentValues v x := by
  refine ⟨h.1, ?_⟩
  have hx := h.1
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  suffices H : ∀ M, ∀ n : Fin a → ℤ, ∑ i, (n i).natAbs = M → ∏ i, v (x i) ^ n i = 1 → n = 0 from
    fun n hn => H _ n rfl hn
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro n hM hn
  have hc0 : (∏ i, x i ^ (n i / p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i)
  have hI := h.2 _ 0 _ 1 hc0 one_ne_zero
    (by rw [← prod_zpow_valuation_eq_mul_pow hx n, hn, basisMonomial_zero, map_one]; simp)
  have hdiv : ∀ i, n i = p * (n i / p) := fun i => by
    have h1 := congrArg (fun I : Fin a → Fin p => ((I i : ℕ) : ℤ)) hI
    simp only [intModFin, Pi.zero_apply, Fin.val_zero] at h1
    have := Int.emod_add_mul_ediv (n i) p
    have h2 := Int.emod_nonneg (n i) hpz
    omega
  set q : Fin a → ℤ := fun i => n i / p with hqdef
  have hq : ∏ i, v (x i) ^ q i = 1 := by
    have hpow : (∏ i, v (x i) ^ q i) ^ p = 1 := by
      rw [← Finset.prod_pow, ← hn]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast, ← zpow_mul]
      conv_rhs => rw [hdiv i]
      congr 1; ring
    exact (pow_left_inj₀ zero_le zero_le hp.out.ne_zero).1 (by rw [hpow, one_pow])
  by_cases hq0 : q = 0
  · funext i
    rw [hdiv i]
    have := congrFun hq0 i
    simp only [hqdef, Pi.zero_apply] at this
    rw [this, mul_zero, Pi.zero_apply]
  · exfalso
    have hMq : M = p * ∑ i, (q i).natAbs := by
      rw [← hM, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [hdiv i]
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    obtain ⟨i0, hi0⟩ : ∃ i, q i ≠ 0 := by
      by_contra hne; push Not at hne; exact hq0 (funext hne)
    have hpos : 0 < ∑ i, (q i).natAbs :=
      lt_of_lt_of_le (Int.natAbs_pos.2 hi0)
        (Finset.single_le_sum (f := fun i => (q i).natAbs) (fun i _ => Nat.zero_le _)
          (Finset.mem_univ i0))
    have hlt : ∑ i, (q i).natAbs < M := by
      rw [hMq]; have := hp.out.two_le; nlinarith
    exact hq0 (ih _ hlt q rfl hq)

lemma isValueIndependent_fin_zero (x : Fin 0 → K) : IsValueIndependent p v x :=
  ⟨fun i => i.elim0, fun _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩

theorem exists_isValueIndependent_forall_isMonomialValue (N : ℕ) (hN : ∀ (m : ℕ) (x : Fin m → K), Desingularization.MultiplicativelyIndependentValues v x → m ≤ N) :
    ∃ (a : ℕ) (x : Fin a → K), IsValueIndependent p v x ∧ ∀ g, g ≠ 0 → IsMonomialValue p v x (v g) := by
  suffices H : ∀ F (a : ℕ) (x : Fin a → K), N - a ≤ F → IsValueIndependent p v x →
      ∃ (a : ℕ) (x : Fin a → K), IsValueIndependent p v x ∧ ∀ g, g ≠ 0 → IsMonomialValue p v x (v g) from
    H N 0 Fin.elim0 (by omega) (isValueIndependent_fin_zero _)
  intro F
  induction F with
  | zero =>
    intro a x hF hx
    refine ⟨a, x, hx, fun g hg => ?_⟩
    by_contra hno
    have := hN _ _ (valIndep_of_isValueIndependent (isValueIndependent_snoc hx hg hno))
    omega
  | succ F ih =>
    intro a x hF hx
    by_cases hex : ∃ g, g ≠ 0 ∧ ¬ IsMonomialValue p v x (v g)
    · obtain ⟨g, hg, hno⟩ := hex
      exact ih (a + 1) _ (by omega) (isValueIndependent_snoc hx hg hno)
    · push Not at hex
      exact ⟨a, x, hx, hex⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields.GradedExtensions
