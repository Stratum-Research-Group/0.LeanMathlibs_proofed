import LargeCharacteristic.Taylor
import LargeCharacteristic.PBasisExistence

namespace LargeCharacteristic

open MvPowerSeries

namespace TaylorConstruction

section Ideal

variable (τ R : Type*) [CommRing R]

def orderIdeal (m : ℕ) : Ideal (MvPowerSeries τ R) where
  carrier := {f | (m : ℕ∞) ≤ f.order}
  add_mem' {f g} hf hg := le_trans (le_min hf hg) MvPowerSeries.min_order_le_add
  zero_mem' := by simp
  smul_mem' c f hf := by
    show (m : ℕ∞) ≤ (c * f).order
    exact le_trans (le_trans hf le_add_self) MvPowerSeries.le_order_mul

variable {τ R}

theorem mem_orderIdeal {m : ℕ} {f : MvPowerSeries τ R} :
    f ∈ orderIdeal τ R m ↔ (m : ℕ∞) ≤ f.order := Iff.rfl

theorem orderIdeal_mono {m m' : ℕ} (h : m ≤ m') : orderIdeal τ R m' ≤ orderIdeal τ R m :=
  fun _ hf => le_trans (show (m : ℕ∞) ≤ m' by exact_mod_cast h) hf

theorem coeff_eq_zero_of_mem {m : ℕ} {f : MvPowerSeries τ R} (hf : f ∈ orderIdeal τ R m)
    {d : τ →₀ ℕ} (hd : d.degree < m) : coeff d f = 0 :=
  MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) hf)

theorem eq_of_forall_mem {f g : MvPowerSeries τ R} (h : ∀ n : ℕ, f - g ∈ orderIdeal τ R n) :
    f = g := by
  rw [← sub_eq_zero, ← MvPowerSeries.order_eq_top_iff, ENat.eq_top_iff_forall_ge]
  exact h

theorem charP (p : ℕ) [CharP R p] : CharP (MvPowerSeries τ R) p :=
  charP_of_injective_ringHom (f := (C : R →+* MvPowerSeries τ R))
    (fun x y h => by simpa using congrArg constantCoeff h) p

attribute [local instance] charP

theorem sub_pow_mem {p : ℕ} [Fact p.Prime] [CharP R p] {m : ℕ} {f g : MvPowerSeries τ R}
    (h : f - g ∈ orderIdeal τ R m) : f ^ p - g ^ p ∈ orderIdeal τ R (p * m) := by
  rw [← sub_pow_char, mem_orderIdeal]
  refine le_trans ?_ (MvPowerSeries.le_order_pow _)
  rw [Nat.cast_mul, ← nsmul_eq_mul]
  gcongr
  exact h

end Ideal

section Monomial

variable {S T : Type*} [CommRing S] [CommRing T] {ι : Type*}

theorem monomial_eq_pow_mul (p : ℕ) (c : ι → S) (ν : ι →₀ ℕ) :
    PBasis.monomial c ν = PBasis.monomial c (ν.mapRange (· / p) (Nat.zero_div p)) ^ p *
      PBasis.monomial c (ν.mapRange (· % p) (Nat.zero_mod p)) := by
  unfold PBasis.monomial
  have hκ : (ν.mapRange (· / p) (Nat.zero_div p)).support ⊆ ν.support := Finsupp.support_mapRange
  have hρ : (ν.mapRange (· % p) (Nat.zero_mod p)).support ⊆ ν.support := Finsupp.support_mapRange
  rw [Finsupp.prod_of_support_subset ν subset_rfl _ (fun _ _ => pow_zero _),
    Finsupp.prod_of_support_subset _ hκ _ (fun _ _ => pow_zero _),
    Finsupp.prod_of_support_subset _ hρ _ (fun _ _ => pow_zero _),
    ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Finsupp.mapRange_apply]
  rw [← pow_mul, ← pow_add, mul_comm, Nat.div_add_mod]

theorem map_monomial (f : S →+* T) (c : ι → S) (μ : ι →₀ ℕ) :
    f (PBasis.monomial c μ) = PBasis.monomial (f ∘ c) μ := by
  simp only [PBasis.monomial, Finsupp.prod, map_prod, map_pow, Function.comp]

end Monomial

section Construction

attribute [local instance] charP

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] {ι τ : Type*}
  {b : ι → R} (hb : IsPBasis p b)

noncomputable def expansion (x : R) : (ι →₀ ℕ) →₀ R :=
  (hb.isPGenerating x).choose

theorem expansion_restricted (x : R) :
    ∀ μ ∈ (expansion hb x).support, PBasis.IsRestricted p μ :=
  (hb.isPGenerating x).choose_spec.1

theorem combination_expansion (x : R) : PBasis.combination p b (expansion hb x) = x :=
  (hb.isPGenerating x).choose_spec.2

theorem expansion_eq {x : R} {a : (ι →₀ ℕ) →₀ R}
    (ha : ∀ μ ∈ a.support, PBasis.IsRestricted p μ) (h : PBasis.combination p b a = x) :
    expansion hb x = a :=
  hb.isPIndependent.eq_of_combination_eq (expansion_restricted hb x) ha
    (by rw [combination_expansion, h])

omit hb in
theorem combination_add (a a' : (ι →₀ ℕ) →₀ R) :
    PBasis.combination p b (a + a') = PBasis.combination p b a + PBasis.combination p b a' := by
  unfold PBasis.combination
  rw [Finsupp.sum_add_index']
  · intro μ; rw [zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]
  · intro μ c₁ c₂; rw [add_pow_char, add_mul]

theorem expansion_add (x y : R) :
    expansion hb (x + y) = expansion hb x + expansion hb y := by
  classical
  apply expansion_eq hb
  · intro μ hμ
    rcases Finset.mem_union.mp (Finsupp.support_add hμ) with h | h
    exacts [expansion_restricted hb x μ h, expansion_restricted hb y μ h]
  · rw [combination_add, combination_expansion, combination_expansion]

theorem expansion_pow_mul_monomial (c : R) (ν : ι →₀ ℕ) :
    expansion hb (c ^ p * PBasis.monomial b ν) =
      Finsupp.single (ν.mapRange (· % p) (Nat.zero_mod p))
        (c * PBasis.monomial b (ν.mapRange (· / p) (Nat.zero_div p))) := by
  apply expansion_eq hb
  · intro μ hμ
    have : μ = ν.mapRange (· % p) (Nat.zero_mod p) := by
      by_contra hne
      exact (Finsupp.mem_support_iff.mp hμ) (Finsupp.single_eq_of_ne hne)
    subst this
    intro i
    simp only [Finsupp.mapRange_apply]
    exact Nat.mod_lt _ (Fact.out : p.Prime).pos
  · rw [PBasis.combination_single (Fact.out : p.Prime).ne_zero, monomial_eq_pow_mul p b ν, mul_pow]
    ring

variable (b) in

noncomputable def target (s : Set ι) (u : s → τ) (i : ι) : MvPowerSeries τ R := by
  classical
  exact if h : i ∈ s then C (b i) + X (u ⟨i, h⟩) else C (b i)

omit [Fact p.Prime] [CharP R p] in
theorem target_sub_C_mem (s : Set ι) (u : s → τ) (i : ι) :
    target b s u i - C (b i) ∈ orderIdeal τ R 1 := by
  classical
  unfold target
  split_ifs with h
  · rw [add_sub_cancel_left, mem_orderIdeal, Nat.cast_one,
      MvPowerSeries.one_le_order_iff_constCoeff_eq_zero]
    simp
  · rw [sub_self]
    exact (orderIdeal τ R 1).zero_mem

noncomputable def approx (s : Set ι) (u : s → τ) : ℕ → R → MvPowerSeries τ R
  | 0, x => C x
  | n + 1, x => (expansion hb x).sum fun μ c =>
      approx s u n c ^ p * PBasis.monomial (target b s u) μ

end Construction

section Eval

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] {ι : Type*}
  {b : ι → R} (hb : IsPBasis p b) {Q : Type*} [CommRing Q]

omit [Fact p.Prime] [CharP R p] in
theorem monomial_pow {S : Type*} [CommRing S] (c : ι → S) (κ : ι →₀ ℕ) :
    PBasis.monomial c κ ^ p = PBasis.monomial (fun i => c i ^ p) κ := by
  simp only [PBasis.monomial, Finsupp.prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_mul, mul_comm]

noncomputable def evalExp (ψ : R →+* Q) (m : ι → Q) (x : R) : Q :=
  (expansion hb x).sum fun μ c => ψ c * PBasis.monomial m μ

variable (ψ : R →+* Q) (m : ι → Q)

theorem evalExp_add (x y : R) :
    evalExp hb ψ m (x + y) = evalExp hb ψ m x + evalExp hb ψ m y := by
  unfold evalExp
  rw [expansion_add, Finsupp.sum_add_index']
  · intro μ; rw [map_zero, zero_mul]
  · intro μ c₁ c₂; rw [map_add, add_mul]

theorem evalExp_zero : evalExp hb ψ m 0 = 0 := by
  have h := evalExp_add hb ψ m 0 0
  rw [add_zero] at h
  linear_combination -h

noncomputable def evalExpHom : R →+ Q where
  toFun := evalExp hb ψ m
  map_zero' := evalExp_zero hb ψ m
  map_add' := evalExp_add hb ψ m

variable {ψ m}

theorem evalExp_pow_mul_monomial (hψm : ∀ i, ψ (b i) = m i ^ p) (c : R) (ν : ι →₀ ℕ) :
    evalExp hb ψ m (c ^ p * PBasis.monomial b ν) = ψ c * PBasis.monomial m ν := by
  unfold evalExp
  rw [expansion_pow_mul_monomial, Finsupp.sum_single_index (by rw [map_zero, zero_mul]),
    map_mul, map_monomial, monomial_eq_pow_mul p m ν, monomial_pow]
  have : (⇑ψ ∘ b) = fun i => m i ^ p := funext hψm
  rw [this]
  ring

theorem evalExp_mul (hψm : ∀ i, ψ (b i) = m i ^ p) (x y : R) :
    evalExp hb ψ m (x * y) = evalExp hb ψ m x * evalExp hb ψ m y := by
  have hxy : x * y = (expansion hb x).sum fun μ c => (expansion hb y).sum fun ν c' =>
      (c * c') ^ p * PBasis.monomial b (μ + ν) := by
    conv_lhs => rw [← combination_expansion hb x, ← combination_expansion hb y]
    unfold PBasis.combination
    rw [Finsupp.sum_mul]
    congr 1
    funext μ c
    rw [Finsupp.mul_sum]
    congr 1
    funext ν c'
    rw [PBasis.monomial_add, mul_pow]
    ring
  have h1 : evalExp hb ψ m (x * y) = (expansion hb x).sum fun μ c => (expansion hb y).sum
      fun ν c' => ψ (c * c') * PBasis.monomial m (μ + ν) := by
    rw [hxy]
    change evalExpHom hb ψ m _ = _
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    exact evalExp_pow_mul_monomial hb hψm _ _
  rw [h1]
  unfold evalExp
  rw [Finsupp.sum_mul]
  congr 1
  funext μ c
  rw [Finsupp.mul_sum]
  congr 1
  funext ν c'
  rw [PBasis.monomial_add, map_mul]
  ring

theorem evalExp_one (hψm : ∀ i, ψ (b i) = m i ^ p) : evalExp hb ψ m 1 = 1 := by
  have h := evalExp_pow_mul_monomial hb hψm 1 0
  rwa [one_pow, PBasis.monomial_zero, PBasis.monomial_zero, mul_one, map_one, mul_one] at h

theorem evalExp_b (hψm : ∀ i, ψ (b i) = m i ^ p) (i : ι) : evalExp hb ψ m (b i) = m i := by
  have h := evalExp_pow_mul_monomial hb hψm 1 (Finsupp.single i 1)
  simpa [PBasis.monomial, Finsupp.prod_single_index] using h

end Eval

section Induction

attribute [local instance] charP

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] {ι τ : Type*}
  {b : ι → R} (hb : IsPBasis p b) (s : Set ι) (u : s → τ)

omit [CharP R p] in
theorem pow_sub_pow_mem [CharP R p] {n : ℕ} {f g : MvPowerSeries τ R}
    (h : f - g ∈ orderIdeal τ R (n + 1)) : f ^ p - g ^ p ∈ orderIdeal τ R (n + 1 + 1) := by
  refine orderIdeal_mono ?_ (sub_pow_mem h)
  have := (Fact.out : p.Prime).two_le
  nlinarith

theorem approx_succ_mk (n : ℕ) (ψ : R →+* MvPowerSeries τ R ⧸ orderIdeal τ R (n + 1 + 1))
    (hψ : ∀ x, ψ x = Ideal.Quotient.mk _ (approx hb s u n x ^ p)) (x : R) :
    Ideal.Quotient.mk _ (approx hb s u (n + 1) x) =
      evalExp hb ψ (fun i => Ideal.Quotient.mk _ (target b s u i)) x := by
  simp only [approx, evalExp, Finsupp.sum, map_sum, map_mul, hψ, map_monomial]
  rfl

theorem approx_spec (n : ℕ) :
    (∀ x y, approx hb s u n (x + y) - (approx hb s u n x + approx hb s u n y) ∈
      orderIdeal τ R (n + 1)) ∧
    (∀ x y, approx hb s u n (x * y) - approx hb s u n x * approx hb s u n y ∈
      orderIdeal τ R (n + 1)) ∧
    (approx hb s u n 1 - 1 ∈ orderIdeal τ R (n + 1)) ∧
    (∀ i, approx hb s u n (b i) - target b s u i ∈ orderIdeal τ R (n + 1)) := by
  induction n with
  | zero =>
    refine ⟨fun x y => ?_, fun x y => ?_, ?_, fun i => ?_⟩
    · simp [approx]
    · simp [approx]
    · simp [approx]
    · have := (orderIdeal τ R 1).neg_mem (target_sub_C_mem (b := b) s u i)
      rwa [neg_sub] at this
  | succ n ih =>
    obtain ⟨hadd, hmul, hone, hbi⟩ := ih
    let mk := Ideal.Quotient.mk (orderIdeal τ R (n + 1 + 1))
    have hψadd : ∀ x y, mk (approx hb s u n (x + y) ^ p) =
        mk (approx hb s u n x ^ p) + mk (approx hb s u n y ^ p) := by
      intro x y
      rw [← map_add, ← add_pow_char, Ideal.Quotient.eq]
      exact pow_sub_pow_mem (hadd x y)
    have hψmul : ∀ x y, mk (approx hb s u n (x * y) ^ p) =
        mk (approx hb s u n x ^ p) * mk (approx hb s u n y ^ p) := by
      intro x y
      rw [← map_mul, ← mul_pow, Ideal.Quotient.eq]
      exact pow_sub_pow_mem (hmul x y)
    have hψone : mk (approx hb s u n 1 ^ p) = 1 := by
      rw [← map_one mk, Ideal.Quotient.eq]
      have := pow_sub_pow_mem (p := p) hone
      rwa [one_pow] at this
    let ψ : R →+* MvPowerSeries τ R ⧸ orderIdeal τ R (n + 1 + 1) :=
      RingHom.mk' ⟨⟨fun x => mk (approx hb s u n x ^ p), hψone⟩, hψmul⟩ hψadd
    have hψ : ∀ x, ψ x = mk (approx hb s u n x ^ p) := fun _ => rfl
    have hψm : ∀ i, ψ (b i) = mk (target b s u i) ^ p := by
      intro i
      rw [hψ, ← map_pow, Ideal.Quotient.eq]
      exact pow_sub_pow_mem (hbi i)
    have key := approx_succ_mk hb s u n ψ hψ
    refine ⟨fun x y => ?_, fun x y => ?_, ?_, fun i => ?_⟩
    · rw [← Ideal.Quotient.eq, map_add, key, key, key, evalExp_add]
    · rw [← Ideal.Quotient.eq, map_mul, key, key, key, evalExp_mul hb hψm]
    · rw [← Ideal.Quotient.eq, map_one, key, evalExp_one hb hψm]
    · rw [← Ideal.Quotient.eq, key, evalExp_b hb hψm]

theorem approx_succ_sub_mem (n : ℕ) (x : R) :
    approx hb s u (n + 1) x - approx hb s u n x ∈ orderIdeal τ R (n + 1) := by
  induction n generalizing x with
  | zero =>
    have ht : ∀ μ, PBasis.monomial (target b s u) μ - C (PBasis.monomial b μ) ∈
        orderIdeal τ R 1 := by
      intro μ
      rw [← Ideal.Quotient.eq, map_monomial]
      have hc : Ideal.Quotient.mk (orderIdeal τ R 1) (C (PBasis.monomial b μ)) =
          ((Ideal.Quotient.mk (orderIdeal τ R 1)).comp (C : R →+* MvPowerSeries τ R))
            (PBasis.monomial b μ) := rfl
      rw [hc, map_monomial]
      congr 1
      funext i
      exact Ideal.Quotient.eq.mpr (target_sub_C_mem (b := b) s u i)
    have hCx : (C x : MvPowerSeries τ R) = (expansion hb x).sum fun μ c =>
        C c ^ p * C (PBasis.monomial b μ) := by
      conv_lhs => rw [← combination_expansion hb x]
      simp [PBasis.combination, Finsupp.sum, map_sum, map_mul, map_pow]
    have h : approx hb s u (0 + 1) x - approx hb s u 0 x = (expansion hb x).sum fun μ c =>
        C c ^ p * (PBasis.monomial (target b s u) μ - C (PBasis.monomial b μ)) := by
      show ((expansion hb x).sum fun μ c => C c ^ p * PBasis.monomial (target b s u) μ) - C x = _
      rw [hCx, ← Finsupp.sum_sub]
      congr 1
      funext μ c
      ring
    rw [h]
    exact Ideal.sum_mem _ fun μ _ => Ideal.mul_mem_left _ _ (ht μ)
  | succ n ih =>
    have h : approx hb s u (n + 1 + 1) x - approx hb s u (n + 1) x =
        (expansion hb x).sum fun μ c =>
          (approx hb s u (n + 1) c ^ p - approx hb s u n c ^ p) *
            PBasis.monomial (target b s u) μ := by
      show ((expansion hb x).sum fun μ c =>
          approx hb s u (n + 1) c ^ p * PBasis.monomial (target b s u) μ) -
        ((expansion hb x).sum fun μ c => approx hb s u n c ^ p * PBasis.monomial (target b s u) μ) = _
      rw [← Finsupp.sum_sub]
      congr 1
      funext μ c
      ring
    rw [h]
    exact Ideal.sum_mem _ fun μ _ => Ideal.mul_mem_right _ _ (pow_sub_pow_mem (ih _))

theorem approx_sub_mem {n m : ℕ} (h : n ≤ m) (x : R) :
    approx hb s u m x - approx hb s u n x ∈ orderIdeal τ R (n + 1) := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    have h1 := orderIdeal_mono (by omega : n + 1 ≤ m + 1) (approx_succ_sub_mem hb s u m x)
    have := Ideal.add_mem _ h1 ih
    rwa [sub_add_sub_cancel] at this

end Induction

section Limit

attribute [local instance] charP

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] {ι τ : Type*}
  {b : ι → R} (hb : IsPBasis p b) (s : Set ι) (u : s → τ)

noncomputable def taylorSeries (x : R) : MvPowerSeries τ R :=
  fun d => coeff d (approx hb s u d.degree x)

theorem taylorSeries_sub_mem (n : ℕ) (x : R) :
    taylorSeries hb s u x - approx hb s u n x ∈ orderIdeal τ R (n + 1) := by
  rw [mem_orderIdeal]
  apply MvPowerSeries.le_order
  intro d hd
  have hd' : d.degree < n + 1 := by exact_mod_cast hd
  have h1 : coeff d (taylorSeries hb s u x) = coeff d (approx hb s u d.degree x) := by
    rw [MvPowerSeries.coeff_apply]
    rfl
  have h2 := coeff_eq_zero_of_mem (approx_sub_mem hb s u (by omega : d.degree ≤ n) x)
    (d := d) (by omega)
  rw [map_sub, h1]
  rw [map_sub] at h2
  exact (sub_eq_zero.mp h2).symm ▸ sub_self _

theorem taylorSeries_eq {f g : R → MvPowerSeries τ R} (x : R)
    (h : ∀ n : ℕ, f x - g x ∈ orderIdeal τ R (n + 1)) : f x = g x :=
  eq_of_forall_mem fun n => orderIdeal_mono (Nat.le_succ n) (h n)

noncomputable def taylorRingHom : R →+* MvPowerSeries τ R :=
  RingHom.mk'
    ⟨⟨taylorSeries hb s u, by
        refine eq_of_forall_mem fun n => orderIdeal_mono (Nat.le_succ n) ?_
        have e : taylorSeries hb s u 1 - 1 =
            (taylorSeries hb s u 1 - approx hb s u n 1) + (approx hb s u n 1 - 1) := by ring
        rw [e]
        exact Ideal.add_mem _ (taylorSeries_sub_mem hb s u n 1) (approx_spec hb s u n).2.2.1⟩,
      fun x y => by
        refine eq_of_forall_mem fun n => orderIdeal_mono (Nat.le_succ n) ?_
        set T := taylorSeries hb s u
        set A := approx hb s u n
        have e : T (x * y) - T x * T y = (T (x * y) - A (x * y)) + (A (x * y) - A x * A y) -
            ((T x - A x) * T y + A x * (T y - A y)) := by ring
        rw [e]
        refine Ideal.sub_mem _ (Ideal.add_mem _ (taylorSeries_sub_mem hb s u n _)
          ((approx_spec hb s u n).2.1 x y)) (Ideal.add_mem _ ?_ ?_)
        · exact Ideal.mul_mem_right _ _ (taylorSeries_sub_mem hb s u n x)
        · exact Ideal.mul_mem_left _ _ (taylorSeries_sub_mem hb s u n y)⟩
    fun x y => by
      refine eq_of_forall_mem fun n => orderIdeal_mono (Nat.le_succ n) ?_
      show taylorSeries hb s u (x + y) - (taylorSeries hb s u x + taylorSeries hb s u y) ∈ _
      set T := taylorSeries hb s u
      set A := approx hb s u n
      have e : T (x + y) - (T x + T y) = (T (x + y) - A (x + y)) + (A (x + y) - (A x + A y)) -
          ((T x - A x) + (T y - A y)) := by ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.add_mem _ (taylorSeries_sub_mem hb s u n _)
        ((approx_spec hb s u n).1 x y))
        (Ideal.add_mem _ (taylorSeries_sub_mem hb s u n x) (taylorSeries_sub_mem hb s u n y))

theorem taylorRingHom_apply (x : R) : taylorRingHom hb s u x = taylorSeries hb s u x := rfl

theorem taylorRingHom_b (i : ι) : taylorRingHom hb s u (b i) = target b s u i := by
  refine eq_of_forall_mem fun n => orderIdeal_mono (Nat.le_succ n) ?_
  have e : taylorRingHom hb s u (b i) - target b s u i =
      (taylorSeries hb s u (b i) - approx hb s u n (b i)) +
        (approx hb s u n (b i) - target b s u i) := by
    rw [taylorRingHom_apply]; ring
  rw [e]
  exact Ideal.add_mem _ (taylorSeries_sub_mem hb s u n _) ((approx_spec hb s u n).2.2.2 i)

theorem isTaylorMap_taylorRingHom : IsTaylorMap b s u (taylorRingHom hb s u) where
  constantCoeff_apply x := by
    have h := taylorSeries_sub_mem hb s u 0 x
    rw [mem_orderIdeal, zero_add, Nat.cast_one,
      MvPowerSeries.one_le_order_iff_constCoeff_eq_zero, map_sub, sub_eq_zero] at h
    rw [taylorRingHom_apply, h]
    exact MvPowerSeries.constantCoeff_C x
  apply_of_mem i hi := by
    classical
    rw [taylorRingHom_b]
    unfold target
    rw [dif_pos hi]
  apply_of_not_mem i hi := by
    classical
    rw [taylorRingHom_b]
    unfold target
    rw [dif_neg hi]

end Limit

end TaylorConstruction

theorem TaylorConstruction.exists_isTaylorMap {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    [CharP R p] {ι τ : Type*} {b : ι → R} (hb : IsPBasis p b) (s : Set ι) (u : s → τ) :
    ∃ T, IsTaylorMap b s u T :=
  ⟨_, TaylorConstruction.isTaylorMap_taylorRingHom hb s u⟩

end LargeCharacteristic
