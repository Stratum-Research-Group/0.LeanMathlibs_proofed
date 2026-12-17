import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.OrthogonalityOfResidues
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.InitialForms

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ImmediateOrthogonality

variable {p : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p] {v : Valuation K ℝ≥0} {a : ℕ}

def valuationSubring (p : ℕ) (v : Valuation K ℝ≥0) (x : Fin a → K) (γ : ℝ≥0) : Prop :=
  ∃ (I : Fin a → Fin p) (c : K), c ≠ 0 ∧ γ = v (monomial x I) * v c ^ p

def primeValuation (p : ℕ) (v : Valuation K ℝ≥0) (x : Fin a → K) : Prop :=
  (∀ i, x i ≠ 0) ∧ ∀ (I J : Fin a → Fin p) (c d : K), c ≠ 0 → d ≠ 0 →
    v (monomial x I) * v c ^ p = v (monomial x J) * v d ^ p → I = J

variable {x : Fin a → K}

lemma monomial_ne_zero (hx : ∀ i, x i ≠ 0) {N : ℕ} (I : Fin a → Fin N) : monomial x I ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx i)

lemma initialForm_pow_char {e : K} (he : e ≠ 0) : valuationSubring p v x (v e ^ p) :=
  ⟨0, e, he, by rw [monomial_zero_eq_one, map_one, one_mul]⟩

lemma initialForm_ne_zero (hx : ∀ i, x i ≠ 0) {γ : ℝ≥0} (h : valuationSubring p v x γ) : γ ≠ 0 := by
  obtain ⟨I, c, hc, rfl⟩ := h
  exact mul_ne_zero ((Valuation.ne_zero_iff v).2 (monomial_ne_zero hx I))
    (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hc))

lemma initialForm_mul (hx : ∀ i, x i ≠ 0) {γ δ : ℝ≥0} (h1 : valuationSubring p v x γ) (h2 : valuationSubring p v x δ) :
    valuationSubring p v x (γ * δ) := by
  obtain ⟨I, c, hc, rfl⟩ := h1
  obtain ⟨J, d, hd, rfl⟩ := h2
  obtain ⟨L, f, hf⟩ := monomial_mul (y := x) I J
  have hf0 : f ≠ 0 := fun h => by
    rw [h, zero_pow hp.out.ne_zero, zero_mul] at hf
    exact mul_ne_zero (monomial_ne_zero hx I) (monomial_ne_zero hx J) hf
  refine ⟨L, f * c * d, mul_ne_zero (mul_ne_zero hf0 hc) hd, ?_⟩
  have key : v (monomial x I) * v (monomial x J) = v (monomial x L) * v f ^ p := by
    rw [← map_mul, hf, map_mul, map_pow, mul_comm]
  calc v (monomial x I) * v c ^ p * (v (monomial x J) * v d ^ p)
      = (v (monomial x I) * v (monomial x J)) * (v c ^ p * v d ^ p) := by ring
    _ = _ := by rw [key, map_mul, map_mul, mul_pow, mul_pow]; ring

lemma initialForm_one : valuationSubring p v x 1 := by
  have h1 := initialForm_pow_char (p := p) (v := v) (x := x) (one_ne_zero (α := K))
  simpa using h1

lemma initialForm_pow (hx : ∀ i, x i ≠ 0) {γ : ℝ≥0} (h : valuationSubring p v x γ) (n : ℕ) : valuationSubring p v x (γ ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact initialForm_one
  | succ n ih => rw [pow_succ]; exact initialForm_mul hx ih h

lemma initialForm_inv (hx : ∀ i, x i ≠ 0) {γ : ℝ≥0} (h : valuationSubring p v x γ) : valuationSubring p v x γ⁻¹ := by
  have h0 := initialForm_ne_zero hx h
  obtain ⟨I, c, hc, hγ⟩ := h
  have he : (monomial x I * c ^ p)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (monomial_ne_zero hx I) (pow_ne_zero _ hc))
  have hv : v (monomial x I * c ^ p)⁻¹ = γ⁻¹ := by rw [map_inv₀, map_mul, map_pow, hγ]
  have key : γ⁻¹ = γ ^ (p - 1) * v (monomial x I * c ^ p)⁻¹ ^ p := by
    rw [hv]
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_lt.le).symm⟩
    have hq' : p - 1 = q := by omega
    rw [hq', hq, pow_succ γ⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul]
  rw [key]
  exact initialForm_mul hx (initialForm_pow hx ⟨I, c, hc, hγ⟩ _) (initialForm_pow_char he)

lemma initialForm_zpow (hx : ∀ i, x i ≠ 0) {γ : ℝ≥0} (h : valuationSubring p v x γ) (n : ℤ) : valuationSubring p v x (γ ^ n) := by
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact initialForm_pow hx h m
  | negSucc m => rw [zpow_negSucc]; exact initialForm_inv hx (initialForm_pow hx h _)

lemma initialForm_eq_of_pow (hx : ∀ i, x i ≠ 0) {γ : ℝ≥0} (hγ0 : γ ≠ 0) {m : ℕ} (hm0 : 0 < m) (hmp : m < p)
    (h1 : valuationSubring p v x (γ ^ m)) (h2 : valuationSubring p v x (γ ^ p)) : valuationSubring p v x γ := by
  have hcop : Nat.Coprime m p := Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (Nat.not_dvd_of_pos_of_lt hm0 hmp))
  have hb : (1 : ℤ) = m * Nat.gcdA m p + p * Nat.gcdB m p := by
    have hg := Nat.gcd_eq_gcd_ab m p
    rw [Nat.Coprime.gcd_eq_one hcop] at hg
    exact_mod_cast hg
  have hγ : γ = (γ ^ m) ^ (Nat.gcdA m p) * (γ ^ p) ^ (Nat.gcdB m p) := by
    rw [← zpow_natCast γ m, ← zpow_natCast γ p, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hγ0, ← hb,
      zpow_one]
  rw [hγ]
  exact initialForm_mul hx (initialForm_zpow hx h1 _) (initialForm_zpow hx h2 _)

theorem monomialValuation_snoc (h : primeValuation p v x) {g : K} (hg : g ≠ 0) (hno : ¬ valuationSubring p v x (v g)) :
    primeValuation p v (Fin.snoc x g : Fin (a + 1) → K) := by
  have hx := h.1
  have hg0 : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  refine ⟨fun i => Fin.lastCases (by simpa using hg) (fun j => by simpa using hx j) i, ?_⟩
  have asym : ∀ (I J : Fin (a + 1) → Fin p) (c d : K), c ≠ 0 → d ≠ 0 →
      (I (Fin.last a) : ℕ) < J (Fin.last a) →
      v (monomial (Fin.snoc x g : Fin (a + 1) → K) I) * v c ^ p =
        v (monomial (Fin.snoc x g : Fin (a + 1) → K) J) * v d ^ p → False := by
    intro I J c d hc hd hlt heq
    rw [monomial_snoc, monomial_snoc] at heq
    simp only [map_mul, map_pow] at heq
    have hY : valuationSubring p v x (v (monomial x (Fin.init J)) * v d ^ p) := ⟨_, d, hd, rfl⟩
    have hY0 := initialForm_ne_zero hx hY
    have hji : v g ^ (J (Fin.last a) : ℕ) = v g ^ (I (Fin.last a) : ℕ) *
        v g ^ ((J (Fin.last a) : ℕ) - I (Fin.last a)) := by
      rw [← pow_add]; congr 1; omega
    have e1 : v g ^ (I (Fin.last a) : ℕ) * (v (monomial x (Fin.init I)) * v c ^ p) =
        v g ^ (I (Fin.last a) : ℕ) * (v g ^ ((J (Fin.last a) : ℕ) - I (Fin.last a)) *
          (v (monomial x (Fin.init J)) * v d ^ p)) := by
      calc _ = v g ^ (I (Fin.last a) : ℕ) * v (monomial x (Fin.init I)) * v c ^ p := by ring
        _ = v g ^ (J (Fin.last a) : ℕ) * v (monomial x (Fin.init J)) * v d ^ p := heq
        _ = _ := by rw [hji]; ring
    have e2 := (mul_left_cancel₀ (pow_ne_zero _ hg0) e1).symm
    have e3 : v g ^ ((J (Fin.last a) : ℕ) - I (Fin.last a)) =
        (v (monomial x (Fin.init I)) * v c ^ p) * (v (monomial x (Fin.init J)) * v d ^ p)⁻¹ := by
      rw [← e2, mul_inv_cancel_right₀ hY0]
    have hm : valuationSubring p v x (v g ^ ((J (Fin.last a) : ℕ) - I (Fin.last a))) := by
      rw [e3]; exact initialForm_mul hx ⟨_, c, hc, rfl⟩ (initialForm_inv hx hY)
    exact hno (initialForm_eq_of_pow hx hg0 (by omega) (by have := (J (Fin.last a)).2; omega) hm (initialForm_pow_char hg))
  intro I J c d hc hd heq
  rcases lt_trichotomy (I (Fin.last a) : ℕ) (J (Fin.last a)) with hl | hl | hl
  · exact (asym I J c d hc hd hl heq).elim
  · have hl' : I (Fin.last a) = J (Fin.last a) := Fin.ext hl
    rw [monomial_snoc, monomial_snoc, hl'] at heq
    simp only [map_mul, map_pow, mul_assoc] at heq
    have hInitEq := h.2 _ _ c d hc hd (mul_left_cancel₀ (pow_ne_zero _ hg0) heq)
    rw [← Fin.snoc_init_self I, ← Fin.snoc_init_self J, hInitEq, hl']
  · exact (asym J I d c hd hc hl heq.symm).elim

def fReduction (n : ℤ) : Fin p := ⟨(n % p).toNat, by
  have h1 := Int.emod_nonneg n (by exact_mod_cast hp.out.ne_zero : (p : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos n (by exact_mod_cast hp.out.pos : (0 : ℤ) < p)
  omega⟩

lemma exists_decomposition (hx : ∀ i, x i ≠ 0) (n : Fin a → ℤ) :
    ∏ i, v (x i) ^ n i = v (monomial x (fun i => fReduction (p := p) (n i))) * v (∏ i, x i ^ (n i / p)) ^ p := by
  rw [monomial, map_prod, map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h0 : v (x i) ≠ 0 := (Valuation.ne_zero_iff v).2 (hx i)
  rw [map_pow, map_zpow₀, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ h0]
  congr 1
  have he := Int.emod_add_ediv_mul (n i) p
  have h1 := Int.emod_nonneg (n i) (by exact_mod_cast hp.out.ne_zero : (p : ℤ) ≠ 0)
  simp only [fReduction]
  rw [Int.toNat_of_nonneg h1]
  linarith

variable {k : Type u} [Field k] [Algebra k K] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [CharP k p]

theorem linearIndependent_valuations_of_monomialValuation (h : primeValuation p v x) : IsValueIndependent k v x := by
  refine ⟨h.1, ?_⟩
  have hx := h.1
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  suffices H : ∀ M, ∀ (n : Fin a → ℤ) (γ : k), γ ≠ 0 → ∑ i, (n i).natAbs = M →
      ∏ i, v (x i) ^ n i = v (algebraMap k K γ) → n = 0 from
    fun n γ hγ hn => H _ n γ hγ rfl hn
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro n γ hγ hM hn
  obtain ⟨δ, hδ⟩ := Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.exists_pow_char k p 1 γ
  rw [pow_one] at hδ
  have hδ0 : δ ≠ 0 := by
    rintro rfl; apply hγ; rw [← hδ, zero_pow hp.out.ne_zero]
  have hd0 : algebraMap k K δ ≠ 0 := (map_ne_zero _).2 hδ0
  have hvγ : v (algebraMap k K γ) = v (algebraMap k K δ) ^ p := by rw [← hδ, map_pow, map_pow]
  have hc0 : (∏ i, x i ^ (n i / p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i)
  have hI := h.2 _ 0 _ _ hc0 hd0
    (by rw [← exists_decomposition hx n, hn, hvγ, monomial_zero_eq_one, map_one, one_mul])
  have hdiv : ∀ i, n i = p * (n i / p) := fun i => by
    have h1 := congrArg (fun I : Fin a → Fin p => ((I i : ℕ) : ℤ)) hI
    simp only [fReduction, Pi.zero_apply, Fin.val_zero] at h1
    have h3 := Int.emod_add_mul_ediv (n i) p
    have h2 := Int.emod_nonneg (n i) hpz
    omega
  set q : Fin a → ℤ := fun i => n i / p with hqdef
  have hq : ∏ i, v (x i) ^ q i = v (algebraMap k K δ) := by
    have hpow : (∏ i, v (x i) ^ q i) ^ p = v (algebraMap k K δ) ^ p := by
      rw [← Finset.prod_pow, ← hvγ, ← hn]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast, ← zpow_mul]
      conv_rhs => rw [hdiv i]
      congr 1; ring
    exact (pow_left_inj₀ zero_le zero_le hp.out.ne_zero).1 hpow
  by_cases hq0 : q = 0
  · funext i
    rw [hdiv i]
    have hqi := congrFun hq0 i
    simp only [hqdef, Pi.zero_apply] at hqi
    rw [hqi, mul_zero, Pi.zero_apply]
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
    exact hq0 (ih _ hlt q δ hδ0 rfl hq)

lemma monomialValuation_empty (x : Fin 0 → K) : primeValuation p v x :=
  ⟨fun i => i.elim0, fun _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩

theorem exists_orthogonal_extension (N : ℕ) (hN : ∀ (m : ℕ) (x : Fin m → K), IsValueIndependent k v x → m ≤ N) :
    ∃ (a : ℕ) (x : Fin a → K), primeValuation p v x ∧ ∀ g, g ≠ 0 → valuationSubring p v x (v g) := by
  suffices H : ∀ F (a : ℕ) (x : Fin a → K), N - a ≤ F → primeValuation p v x →
      ∃ (a : ℕ) (x : Fin a → K), primeValuation p v x ∧ ∀ g, g ≠ 0 → valuationSubring p v x (v g) from
    H N 0 Fin.elim0 (by omega) (monomialValuation_empty _)
  intro F
  induction F with
  | zero =>
    intro a x hF hx
    refine ⟨a, x, hx, fun g hg => ?_⟩
    by_contra hno
    have hle := hN _ _ (linearIndependent_valuations_of_monomialValuation (monomialValuation_snoc hx hg hno))
    omega
  | succ F ih =>
    intro a x hF hx
    by_cases hex : ∃ g, g ≠ 0 ∧ ¬ valuationSubring p v x (v g)
    · obtain ⟨g, hg, hno⟩ := hex
      exact ih (a + 1) _ (by omega) (monomialValuation_snoc hx hg hno)
    · push Not at hex
      exact ⟨a, x, hx, hex⟩
