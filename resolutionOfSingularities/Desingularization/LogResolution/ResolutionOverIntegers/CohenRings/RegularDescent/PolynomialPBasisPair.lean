import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FormalEtaleLifts.PowerSeriesStrictLogChart
noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisPair

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

variable {p : ℕ} [hp : Fact p.Prime]

section

variable {N : ℕ}

def reducedExponent (δ : Fin N → Fin p) : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (δ i : ℕ))

def exponentMod (e : Fin N →₀ ℕ) : Fin N → Fin p := fun i => ⟨e i % p, Nat.mod_lt _ hp.out.pos⟩

def exponentDiv (p : ℕ) (e : Fin N →₀ ℕ) : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => e i / p)

@[simp] theorem reducedExponent_apply (δ : Fin N → Fin p) (i : Fin N) : reducedExponent δ i = δ i := rfl

@[simp] theorem exponentDiv_apply (e : Fin N →₀ ℕ) (i : Fin N) : exponentDiv p e i = e i / p := rfl

theorem smul_exponentDiv_add_reducedExponent (e : Fin N →₀ ℕ) : p • exponentDiv p e + reducedExponent (exponentMod (p := p) e) = e := by
  ext i; simp [exponentMod, Nat.div_add_mod]

theorem exponentDiv_exponentMod_of_eq {e g : Fin N →₀ ℕ} {δ : Fin N → Fin p} (h : p • g + reducedExponent δ = e) :
    exponentDiv p e = g ∧ exponentMod e = δ := by
  subst h
  have hlt : ∀ i, (δ i : ℕ) < p := fun i => (δ i).2
  constructor
  · ext i; simp only [exponentDiv_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, reducedExponent_apply]
    rw [Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt (hlt i), add_zero]
  · funext i; apply Fin.ext; simp [exponentMod, Nat.mod_eq_of_lt (hlt i)]

theorem eq_exponentMod_of_dvd {e : Fin N →₀ ℕ} {δ : Fin N → Fin p} (hle : reducedExponent δ ≤ e) (hd : ∀ i, p ∣ (e - reducedExponent δ) i) :
    δ = exponentMod e := by
  choose k hk using hd
  have h : p • (Finsupp.equivFunOnFinite.symm k) + reducedExponent δ = e := by
    ext i
    have := hk i
    simp only [Finsupp.tsub_apply] at this
    have hi := hle i
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_equivFunOnFinite_symm]
    omega
  exact ((exponentDiv_exponentMod_of_eq h).2).symm

end

section

variable {A : Type*} [CommRing A] {d N : ℕ}

def IsPBasisPair (p : ℕ) (t : Fin d → A) (y : Fin N → A) : Prop :=
  ∀ a : A, ∃! c : (Fin d → Fin p) × (Fin N → Fin p) → A,
    a = ∑ γ, c γ ^ p * (NilpotentLifting.monomial t γ.1 * NilpotentLifting.monomial y γ.2)

theorem monomial_append (t : Fin d → A) (y : Fin N → A) (α : Fin d → Fin p) (δ : Fin N → Fin p) :
    NilpotentLifting.monomial (Fin.append t y) (Fin.append α δ) = NilpotentLifting.monomial t α * NilpotentLifting.monomial y δ := by
  simp [NilpotentLifting.monomial, Fin.prod_univ_add]

theorem bijective_fin_append :
    Function.Bijective (fun γ : (Fin d → Fin p) × (Fin N → Fin p) => Fin.append γ.1 γ.2) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only at h
    have h1 : a = a' := funext fun i => by simpa using congrFun h (Fin.castAdd N i)
    have h2 : b = b' := funext fun i => by simpa using congrFun h (Fin.natAdd d i)
    rw [h1, h2]
  · intro γ
    exact ⟨(fun i => γ (Fin.castAdd N i), fun i => γ (Fin.natAdd d i)), Fin.append_castAdd_natAdd⟩

theorem isPBasis_append_of_isPBasisPair {t : Fin d → A} {y : Fin N → A} (h : IsPBasisPair p t y) :
    NilpotentLifting.IsPBasis p (Fin.append t y) := by
  have hs : ∀ c : (Fin (d + N) → Fin p) → A, ∑ γ, c γ ^ p * NilpotentLifting.monomial (Fin.append t y) γ =
      ∑ γ : (Fin d → Fin p) × (Fin N → Fin p),
        c (Fin.append γ.1 γ.2) ^ p * (NilpotentLifting.monomial t γ.1 * NilpotentLifting.monomial y γ.2) := by
    intro c
    rw [← bijective_fin_append.sum_comp]
    simp [monomial_append]
  intro a
  obtain ⟨c, hc, hu⟩ := h a
  refine ⟨fun γ => c (fun i => γ (Fin.castAdd N i), fun i => γ (Fin.natAdd d i)), ?_, ?_⟩
  · beta_reduce
    rw [hs]; simpa using hc
  · intro c' hc'
    rw [hs] at hc'
    have := hu (fun γ => c' (Fin.append γ.1 γ.2)) hc'
    funext γ
    rw [← this]
    simp only [Fin.append_castAdd_natAdd]

end

section

open MvPowerSeries

variable {B : Type*} [CommRing B] {d N : ℕ}

theorem prod_monomial_single (s : Finset (Fin N)) (f : Fin N → ℕ) :
    ∏ i ∈ s, (monomial (Finsupp.single i (f i)) (1 : B) : MvPowerSeries (Fin N) B) =
      monomial (∑ i ∈ s, Finsupp.single i (f i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero_one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, monomial_mul_monomial, one_mul]

theorem monomial_X_mvPowerSeries (δ : Fin N → Fin p) :
    NilpotentLifting.monomial (fun j => (X j : MvPowerSeries (Fin N) B)) δ = monomial (reducedExponent δ) 1 := by
  simp only [NilpotentLifting.monomial, X_pow_eq]
  rw [prod_monomial_single]
  have hex : ∑ i : Fin N, Finsupp.single i ((δ i : ℕ)) = reducedExponent δ := by
    ext i; simp [reducedExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [hex]

theorem monomial_C_mvPowerSeries {d : ℕ} (t : Fin d → B) (α : Fin d → Fin p) :
    NilpotentLifting.monomial (fun i => (C (t i) : MvPowerSeries (Fin N) B)) α = C (NilpotentLifting.monomial t α) := by
  simp [NilpotentLifting.monomial, map_prod, map_pow]

variable [CharP B p]

theorem coeff_pow_mul_monomial (c : MvPowerSeries (Fin N) B) (δ : Fin N → Fin p) (m : B)
    (e : Fin N →₀ ℕ) :
    coeff e (c ^ p * monomial (reducedExponent δ) m) = if δ = exponentMod e then coeff (exponentDiv p e) c ^ p * m else 0 := by
  have : ExpChar B p := ExpChar.prime hp.out
  rw [coeff_mul_monomial]
  have hq := smul_exponentDiv_add_reducedExponent (p := p) e
  split_ifs with hle hδ hδ
  · subst hδ
    have : e - reducedExponent (exponentMod (p := p) e) = p • exponentDiv p e := (eq_tsub_of_add_eq hq).symm
    rw [this, ← map_frobenius_expand p hp.out.ne_zero, coeff_map, coeff_expand_smul, frobenius_def]
  · by_cases hall : ∀ i, p ∣ (e - reducedExponent δ) i
    · exact absurd (eq_exponentMod_of_dvd hle hall) hδ
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      rw [← map_frobenius_expand p hp.out.ne_zero, coeff_map, coeff_expand_of_not_dvd _ _ _ hi, map_zero,
        zero_mul]
  · subst hδ; exact absurd (le_add_self.trans_eq hq) hle
  · rfl

end

section

open MvPowerSeries

variable {B : Type*} [CommRing B] [CharP B p] {d N : ℕ}

theorem C_mul_monomial (a b : B) (n : Fin N →₀ ℕ) :
    (C a : MvPowerSeries (Fin N) B) * monomial n b = monomial n (a * b) := by
  rw [← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add]

def mkPowerSeries (f : (Fin N →₀ ℕ) → B) : MvPowerSeries (Fin N) B := f

@[simp] theorem coeff_mkPowerSeries (f : (Fin N →₀ ℕ) → B) (g : Fin N →₀ ℕ) : coeff g (mkPowerSeries f) = f g := rfl

theorem coeff_sum_pow_mul_monomial_C_X (t : Fin d → B) (c : (Fin d → Fin p) × (Fin N → Fin p) → MvPowerSeries (Fin N) B)
    (e : Fin N →₀ ℕ) :
    coeff e (∑ γ, c γ ^ p * (NilpotentLifting.monomial (fun i => (C (t i) : MvPowerSeries (Fin N) B)) γ.1 *
      NilpotentLifting.monomial (fun j => (X j : MvPowerSeries (Fin N) B)) γ.2)) =
    ∑ α, coeff (exponentDiv p e) (c (α, exponentMod e)) ^ p * NilpotentLifting.monomial t α := by
  simp_rw [map_sum, monomial_C_mvPowerSeries, monomial_X_mvPowerSeries, C_mul_monomial, mul_one, coeff_pow_mul_monomial]
  rw [Fintype.sum_prod_type]
  simp

theorem isPBasisPair_mvPowerSeries {t : Fin d → B} (ht : NilpotentLifting.IsPBasis p t) :
    IsPBasisPair p (fun i => (C (t i) : MvPowerSeries (Fin N) B)) (fun j => X j) := by
  choose b hb using fun x : B => (ht x).exists
  intro a
  refine ⟨fun γ => mkPowerSeries (fun g => b (coeff (p • g + reducedExponent γ.2) a) γ.1), ?_, ?_⟩
  · ext e
    rw [coeff_sum_pow_mul_monomial_C_X]
    simp only [coeff_mkPowerSeries, smul_exponentDiv_add_reducedExponent]
    exact hb _
  · intro c' hc'
    funext ⟨α, δ⟩
    ext g
    have h1 := congrArg (coeff (p • g + reducedExponent δ)) hc'
    rw [coeff_sum_pow_mul_monomial_C_X] at h1
    obtain ⟨hq, hr⟩ := exponentDiv_exponentMod_of_eq (p := p) (rfl : p • g + reducedExponent δ = p • g + reducedExponent δ)
    rw [hq, hr] at h1
    have hu := (ht (coeff (p • g + reducedExponent δ) a)).unique h1 (hb _)
    exact congrFun hu α

theorem isPBasisOfRing_mvPowerSeries {t : Fin d → B} (ht : IsPBasisOfRing p t) :
    IsPBasisOfRing p (Fin.append (fun i => (C (t i) : MvPowerSeries (Fin N) B)) (fun j => X j)) :=
  isPBasis_append_of_isPBasisPair (isPBasisPair_mvPowerSeries ht)

end

section

open MvPolynomial

variable {B : Type*} [CommRing B] [CharP B p] {d N : ℕ}

theorem monomial_X_mvPolynomial (δ : Fin N → Fin p) :
    NilpotentLifting.monomial (fun j => (X j : MvPolynomial (Fin N) B)) δ = monomial (reducedExponent δ) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem monomial_C_mvPolynomial (t : Fin d → B) (α : Fin d → Fin p) :
    NilpotentLifting.monomial (fun i => (C (t i) : MvPolynomial (Fin N) B)) α = C (NilpotentLifting.monomial t α) := by
  simp [NilpotentLifting.monomial, map_prod, map_pow]

theorem map_monomial {A A' : Type*} [CommRing A] [CommRing A'] (φ : A →+* A') {n : ℕ} (f : Fin n → A)
    (α : Fin n → Fin p) : φ (NilpotentLifting.monomial f α) = NilpotentLifting.monomial (fun i => φ (f i)) α := by
  simp [NilpotentLifting.monomial, map_prod, map_pow]

theorem exists_mvPolynomial_eq_sum_pow_mul_monomial {t : Fin d → B} (ht : NilpotentLifting.IsPBasis p t) (a : MvPolynomial (Fin N) B) :
    ∃ c : (Fin d → Fin p) × (Fin N → Fin p) → MvPolynomial (Fin N) B,
      a = ∑ γ, c γ ^ p * (NilpotentLifting.monomial (fun i => (C (t i) : MvPolynomial (Fin N) B)) γ.1 *
        NilpotentLifting.monomial (fun j => (X j : MvPolynomial (Fin N) B)) γ.2) := by
  induction a using MvPolynomial.induction_on' with
  | monomial e b =>
    obtain ⟨β, hβ, -⟩ := ht b
    refine ⟨fun γ => if γ.2 = exponentMod e then monomial (exponentDiv p e) (β γ.1) else 0, ?_⟩
    simp_rw [monomial_C_mvPolynomial, monomial_X_mvPolynomial, MvPolynomial.C_mul_monomial, mul_one]
    rw [Fintype.sum_prod_type]
    simp only [ite_pow, zero_pow hp.out.ne_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, monomial_pow, monomial_mul, smul_exponentDiv_add_reducedExponent]
    rw [← map_sum, ← hβ]
  | add a b ha hb =>
    obtain ⟨c1, h1⟩ := ha
    obtain ⟨c2, h2⟩ := hb
    refine ⟨c1 + c2, ?_⟩
    simp only [Pi.add_apply, add_pow_char, add_mul, Finset.sum_add_distrib, ← h1, ← h2]

theorem isPBasisPair_mvPolynomial {t : Fin d → B} (ht : NilpotentLifting.IsPBasis p t) :
    IsPBasisPair p (fun i => (C (t i) : MvPolynomial (Fin N) B)) (fun j => X j) := by
  intro a
  obtain ⟨c, hc⟩ := exists_mvPolynomial_eq_sum_pow_mul_monomial ht a
  refine ⟨c, hc, fun c' hc' => ?_⟩
  let φ : MvPolynomial (Fin N) B →+* MvPowerSeries (Fin N) B := MvPolynomial.coeToMvPowerSeries.ringHom
  have key : ∀ c'' : (Fin d → Fin p) × (Fin N → Fin p) → MvPolynomial (Fin N) B,
      a = ∑ γ, c'' γ ^ p * (NilpotentLifting.monomial (fun i => (C (t i) : MvPolynomial (Fin N) B)) γ.1 *
        NilpotentLifting.monomial (fun j => (X j : MvPolynomial (Fin N) B)) γ.2) →
      φ a = ∑ γ, (fun γ => φ (c'' γ)) γ ^ p *
        (NilpotentLifting.monomial (fun i => (MvPowerSeries.C (t i) : MvPowerSeries (Fin N) B)) γ.1 *
        NilpotentLifting.monomial (fun j => (MvPowerSeries.X j : MvPowerSeries (Fin N) B)) γ.2) := by
    intro c'' h
    rw [h, map_sum]
    have e1 : ∀ i, φ (C (t i)) = MvPowerSeries.C (t i) := fun i => MvPolynomial.coe_C _
    have e2 : ∀ j, φ (X j) = MvPowerSeries.X j := fun j => MvPolynomial.coe_X _
    simp only [map_mul, map_pow, map_monomial, e1, e2]
  have hu := (isPBasisPair_mvPowerSeries (N := N) ht (φ a)).unique (key c' hc') (key c hc)
  funext γ
  exact MvPolynomial.coe_injective _ _ (congrFun hu γ)

theorem isPBasisOfRing_mvPolynomial {t : Fin d → B} (ht : IsPBasisOfRing p t) :
    IsPBasisOfRing p (Fin.append (fun i => (C (t i) : MvPolynomial (Fin N) B)) (fun j => X j)) :=
  isPBasis_append_of_isPBasisPair (isPBasisPair_mvPolynomial ht)

end

section

open MvPowerSeries

theorem isPBasis_of_subsingleton {A : Type*} [CommRing A] [Subsingleton A] {n : ℕ} (t : Fin n → A) :
    NilpotentLifting.IsPBasis p t :=
  fun _ => ⟨fun _ => 0, Subsingleton.elim _ _, fun _ _ => funext fun _ => Subsingleton.elim _ _⟩

theorem isPBasis_mk_of_ker_eq_span {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (hf : Function.Surjective f)
    (hker : RingHom.ker f = Ideal.span {(p : A)}) {n : ℕ} (t : Fin n → A)
    (h : NilpotentLifting.IsPBasis p (fun i => f (t i))) :
    NilpotentLifting.IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : A)}) (t i)) :=
  PowerSeriesStrictLogChart.isPBasis_of_ringEquiv ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hf))
    _ _ (fun _ => rfl) h

theorem natCast_quotient_span_self_eq_zero {S : Type*} [CommRing S] : ((p : ℕ) : S ⧸ Ideal.span {(p : S)}) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

theorem smodEq_span_pow_iff_dvd_sub {A : Type*} [CommRing A] (q : A) (n : ℕ) (a b : A) :
    a ≡ b [SMOD (Ideal.span {q} ^ n • ⊤ : Submodule A A)] ↔ q ^ n ∣ a - b := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

variable {S : Type*} [CommRing S] {d N : ℕ}

theorem isPBasis_mvPowerSeries_of_natCast_eq_zero {Q : Type*} [CommRing Q] (hQ : ((p : ℕ) : Q) = 0) {t : Fin d → Q}
    (ht : NilpotentLifting.IsPBasis p t) :
    NilpotentLifting.IsPBasis p (Fin.append (fun i => (C (t i) : MvPowerSeries (Fin N) Q)) (fun j => X j)) := by
  rcases subsingleton_or_nontrivial Q with hQs | hQn
  · have : Subsingleton (MvPowerSeries (Fin N) Q) := ⟨fun a b => ext fun _ => Subsingleton.elim _ _⟩
    exact isPBasis_of_subsingleton _
  · have : CharP Q p := (CharP.charP_iff_prime_eq_zero hp.out).2 hQ
    exact isPBasisOfRing_mvPowerSeries ht

theorem C_dvd_iff_dvd_coeff (a : S) (f : MvPowerSeries (Fin N) S) : C a ∣ f ↔ ∀ e, a ∣ coeff e f := by
  constructor
  · rintro ⟨g, rfl⟩ e
    rw [coeff_C_mul]; exact dvd_mul_right _ _
  · intro h
    choose q hq using h
    exact ⟨mkPowerSeries q, by ext e; rw [coeff_C_mul, coeff_mkPowerSeries, ← hq e]⟩

theorem mem_span_natCast_pow_iff_dvd_coeff (n : ℕ) (f : MvPowerSeries (Fin N) S) :
    f ∈ Ideal.span {((p : ℕ) : MvPowerSeries (Fin N) S)} ^ n ↔ ∀ e, (p : S) ^ n ∣ coeff e f := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← map_natCast (C (σ := Fin N) (R := S)) p, ← map_pow,
    C_dvd_iff_dvd_coeff]

theorem isAdicComplete_mvPowerSeries (hS : IsAdicComplete (Ideal.span {(p : S)}) S) :
    IsAdicComplete (Ideal.span {((p : ℕ) : MvPowerSeries (Fin N) S)}) (MvPowerSeries (Fin N) S) := by
  have hsm : ∀ (n : ℕ) (f g : MvPowerSeries (Fin N) S),
      f ≡ g [SMOD (Ideal.span {((p : ℕ) : MvPowerSeries (Fin N) S)} ^ n • ⊤ :
        Submodule (MvPowerSeries (Fin N) S) (MvPowerSeries (Fin N) S))] ↔
        ∀ e, (p : S) ^ n ∣ coeff e f - coeff e g := by
    intro n f g
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_span_natCast_pow_iff_dvd_coeff]
    simp only [map_sub]
  have H : IsHausdorff (Ideal.span {((p : ℕ) : MvPowerSeries (Fin N) S)}) (MvPowerSeries (Fin N) S) :=
    ⟨fun f hf => by
      ext e
      have h0 := hS.toIsHausdorff.haus (coeff e f) (fun n => (smodEq_span_pow_iff_dvd_sub _ n _ 0).2 (by
        simpa using (hsm n f 0).1 (hf n) e))
      simpa using h0⟩
  have P : IsPrecomplete (Ideal.span {((p : ℕ) : MvPowerSeries (Fin N) S)}) (MvPowerSeries (Fin N) S) :=
    ⟨fun f hf => by
      have hc : ∀ e, ∃ L : S, ∀ n, coeff e (f n) ≡ L [SMOD (Ideal.span {(p : S)} ^ n • ⊤ : Submodule S S)] := by
        intro e
        refine hS.toIsPrecomplete.prec (f := fun n => coeff e (f n)) ?_
        intro m n hmn
        rw [smodEq_span_pow_iff_dvd_sub]
        exact (hsm m _ _).1 (hf hmn) e
      choose L hL using hc
      refine ⟨mkPowerSeries L, fun n => ?_⟩
      rw [hsm]
      intro e
      rw [coeff_mkPowerSeries]
      exact (smodEq_span_pow_iff_dvd_sub _ _ _ _).1 (hL e n)⟩
  exact {}

theorem isSMulRegular_mvPowerSeries (hreg : IsSMulRegular S (p : S)) :
    IsSMulRegular (MvPowerSeries (Fin N) S) ((p : ℕ) : MvPowerSeries (Fin N) S) := by
  intro f g h
  ext e
  have h1 := congrArg (coeff e) h
  simp only [smul_eq_mul, ← map_natCast (C (σ := Fin N) (R := S)) p, coeff_C_mul] at h1
  exact hreg (by simpa [smul_eq_mul] using h1)

abbrev powerSeriesModP (N : ℕ) (S : Type*) [CommRing S] :
    MvPowerSeries (Fin N) S →+* MvPowerSeries (Fin N) (S ⧸ Ideal.span {(p : S)}) :=
  MvPowerSeries.map (Ideal.Quotient.mk _)

theorem powerSeriesModP_surjective : Function.Surjective (powerSeriesModP (p := p) N S) := by
  intro g
  choose q hq using fun e => Ideal.Quotient.mk_surjective (I := Ideal.span {(p : S)}) (coeff e g)
  exact ⟨mkPowerSeries q, by ext e; simp [hq]⟩

theorem ker_powerSeriesModP : RingHom.ker (powerSeriesModP (p := p) N S) = Ideal.span {((p : ℕ) : MvPowerSeries (Fin N) S)} := by
  ext f
  rw [RingHom.mem_ker, ← pow_one (Ideal.span {((p : ℕ) : MvPowerSeries (Fin N) S)}), mem_span_natCast_pow_iff_dvd_coeff,
    MvPowerSeries.ext_iff]
  simp [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem isPAdicPBasisPair_mvPowerSeries_C_append_X {t : Fin d → S} (hS : NilpotentLifting.IsPAdicPBasisPair p t) :
    NilpotentLifting.IsPAdicPBasisPair p (Fin.append (fun i => (C (t i) : MvPowerSeries (Fin N) S)) (fun j => X j)) := by
  obtain ⟨hreg, hcomp, hpb⟩ := hS
  refine ⟨isSMulRegular_mvPowerSeries hreg, isAdicComplete_mvPowerSeries hcomp, ?_⟩
  apply isPBasis_mk_of_ker_eq_span (powerSeriesModP N S) powerSeriesModP_surjective ker_powerSeriesModP
  have : (fun k => powerSeriesModP (p := p) N S (Fin.append (fun i => (C (t i) : MvPowerSeries (Fin N) S))
      (fun j => X j) k)) = Fin.append (fun i => C (Ideal.Quotient.mk (Ideal.span {(p : S)}) (t i)))
      (fun j => X j) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [powerSeriesModP]
  rw [this]
  exact isPBasis_mvPowerSeries_of_natCast_eq_zero natCast_quotient_span_self_eq_zero hpb

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisPair

end
