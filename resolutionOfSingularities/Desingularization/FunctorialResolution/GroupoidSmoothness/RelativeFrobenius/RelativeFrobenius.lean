import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
open TensorProduct MvPolynomial

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

namespace RelativeFrobenius

section

variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime]

theorem add_pow_prime_pow (hR : (p : R) = 0) (e : ℕ) (x y : R) :
    (x + y) ^ (p ^ e) = x ^ (p ^ e) + y ^ (p ^ e) := by
  induction e generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_prime_eq hp.out, hR]
    simp

def frobeniusPow (hR : (p : R) = 0) (e : ℕ) : R →+* R where
  toFun x := x ^ (p ^ e)
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow (pow_ne_zero _ hp.out.ne_zero)
  map_add' x y := add_pow_prime_pow p hR e x y

theorem frobeniusPow_apply (hR : (p : R) = 0) (e : ℕ) (x : R) : frobeniusPow p hR e x = x ^ (p ^ e) := rfl

theorem sub_pow_prime_pow (hR : (p : R) = 0) (e : ℕ) (x y : R) :
    (x - y) ^ (p ^ e) = x ^ (p ^ e) - y ^ (p ^ e) := by
  have h := add_pow_prime_pow p hR e (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem natCast_eq_zero_of_ringHom {T : Type*} [CommRing T] (f : R →+* T) (hR : (p : R) = 0) : (p : T) = 0 := by
  rw [← map_natCast f, hR, map_zero]

end

section

variable (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] (N e : ℕ)

def HasFrobeniusExpansion {B : Type*} [CommRing B] [Algebra (MvPolynomial (Fin N) k) B] (b : B) : Prop :=
  ∃ c : (Fin N → Fin (p ^ e)) → B,
    b = ∑ α, c α ^ (p ^ e) * ∏ i, (algebraMap (MvPolynomial (Fin N) k) B (X i)) ^ (α i : ℕ)

variable {B : Type*} [CommRing B] [Algebra (MvPolynomial (Fin N) k) B]

include k N in
theorem natCast_eq_zero_target : (p : B) = 0 := by
  have h : (p : MvPolynomial (Fin N) k) = 0 := CharP.cast_eq_zero _ p
  rw [← map_natCast (algebraMap (MvPolynomial (Fin N) k) B), h, map_zero]

theorem hasFrobeniusExpansion_zero : HasFrobeniusExpansion k p N e (0 : B) := by
  unfold HasFrobeniusExpansion
  refine ⟨0, ?_⟩
  simp [zero_pow (pow_ne_zero e hp.out.ne_zero)]

theorem hasFrobeniusExpansion_add {a b : B} (ha : HasFrobeniusExpansion k p N e a) (hb : HasFrobeniusExpansion k p N e b) : HasFrobeniusExpansion k p N e (a + b) := by
  unfold HasFrobeniusExpansion at *
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  refine ⟨c + d, ?_⟩
  have hB := natCast_eq_zero_target k p N (B := B)
  simp only [Pi.add_apply, add_pow_prime_pow p hB, add_mul, Finset.sum_add_distrib]

theorem hasFrobeniusExpansion_sum {ι : Type*} (s : Finset ι) (f : ι → B) (h : ∀ i ∈ s, HasFrobeniusExpansion k p N e (f i)) :
    HasFrobeniusExpansion k p N e (∑ i ∈ s, f i) := by
  exact Finset.sum_induction f (HasFrobeniusExpansion k p N e)
    (fun a b ha hb => hasFrobeniusExpansion_add k p N e ha hb)
    (hasFrobeniusExpansion_zero k p N e) h

theorem hasFrobeniusExpansion_term (c : B) (γ : Fin N → ℕ) :
    HasFrobeniusExpansion k p N e (c ^ (p ^ e) * ∏ i, (algebraMap (MvPolynomial (Fin N) k) B (X i)) ^ γ i) := by
  classical
  unfold HasFrobeniusExpansion
  have hq : 0 < p ^ e := pow_pos hp.out.pos e
  let α₀ : Fin N → Fin (p ^ e) := fun i => ⟨γ i % p ^ e, Nat.mod_lt _ hq⟩
  let u : B := c * ∏ i, (algebraMap (MvPolynomial (Fin N) k) B (X i)) ^ (γ i / p ^ e)
  refine ⟨fun α => if α = α₀ then u else 0, ?_⟩
  have h0 : (0 : B) ^ (p ^ e) = 0 := zero_pow hq.ne'
  simp only [ite_pow, h0, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [u, α₀, mul_pow, ← Finset.prod_pow, ← pow_mul, mul_assoc, ← Finset.prod_mul_distrib,
    ← pow_add]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.div_add_mod']

theorem hasFrobeniusExpansion_mul {a b : B} (ha : HasFrobeniusExpansion k p N e a) (hb : HasFrobeniusExpansion k p N e b) : HasFrobeniusExpansion k p N e (a * b) := by
  unfold HasFrobeniusExpansion at ha hb
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  rw [Finset.sum_mul_sum]
  refine hasFrobeniusExpansion_sum k p N e _ _ fun α _ =>
    hasFrobeniusExpansion_sum k p N e _ _ fun β _ => ?_
  have := hasFrobeniusExpansion_term k p N e (B := B) (c α * d β) (fun i => (α i : ℕ) + β i)
  convert this using 1
  simp only [mul_pow, pow_add, Finset.prod_mul_distrib]
  ring

theorem hasFrobeniusExpansion_algebraMap [PerfectField k] (f : MvPolynomial (Fin N) k) :
    HasFrobeniusExpansion k p N e (algebraMap (MvPolynomial (Fin N) k) B f) := by
  have hX : ∀ n : Fin N,
      HasFrobeniusExpansion k p N e (algebraMap (MvPolynomial (Fin N) k) B (X n)) := by
    intro n
    classical
    have := hasFrobeniusExpansion_term k p N e (B := B) 1 (fun i => if i = n then 1 else 0)
    simpa [pow_ite, Finset.prod_ite_eq', Fintype.prod_ite_eq'] using this
  induction f using MvPolynomial.induction_on with
  | C a =>
    have := hasFrobeniusExpansion_term k p N e (B := B)
      (algebraMap (MvPolynomial (Fin N) k) B (C ((iterateFrobeniusEquiv k p e).symm a))) 0
    convert this using 2
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, ← map_pow]
    congr 2
    rw [← iterateFrobeniusEquiv_def k p e a, RingEquiv.symm_apply_apply]
  | add f g hf hg =>
    rw [map_add]
    exact hasFrobeniusExpansion_add k p N e hf hg
  | mul_X f n hf =>
    rw [map_mul]
    exact hasFrobeniusExpansion_mul k p N e hf (hX n)

end

section

variable (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] (N e : ℕ)
variable {B : Type*} [CommRing B] [Algebra (MvPolynomial (Fin N) k) B]

theorem mem_adjoin_pow [Algebra.Etale (MvPolynomial (Fin N) k) B] (b : B) :
    b ∈ Algebra.adjoin (MvPolynomial (Fin N) k) (Set.range fun b : B => b ^ (p ^ e)) := by
  classical
  let C : Subalgebra (MvPolynomial (Fin N) k) B :=
    Algebra.adjoin (MvPolynomial (Fin N) k) (Set.range fun b : B => b ^ (p ^ e))
  show b ∈ C
  have hB : (p : B) = 0 := natCast_eq_zero_target k p N (B := B)
  have hpowC : ∀ x : B, x ^ (p ^ e) ∈ C := fun x => Algebra.subset_adjoin ⟨x, rfl⟩
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType (MvPolynomial (Fin N) k) B).out
  have hsC : Algebra.adjoin C (s : Set B) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin (MvPolynomial (Fin N) k) (s : Set B) := hs ▸ Algebra.mem_top
    exact (Algebra.adjoin_le (fun y hy => (Algebra.subset_adjoin hy : y ∈ Algebra.adjoin C (s : Set B))) :
      Algebra.adjoin (MvPolynomial (Fin N) k) (s : Set B) ≤
        (Algebra.adjoin C (s : Set B)).restrictScalars (MvPolynomial (Fin N) k)) hx
  haveI : Algebra.IsIntegral C B := ⟨fun x => IsIntegral.of_pow (pow_pos hp.out.pos e) (by
    have hx : x ^ (p ^ e) = algebraMap C B ⟨x ^ (p ^ e), hpowC x⟩ := rfl
    rw [hx]
    exact isIntegral_algebraMap)⟩
  haveI : Algebra.FiniteType C B :=
    Algebra.FiniteType.of_restrictScalars_finiteType (MvPolynomial (Fin N) k) C B
  haveI : Module.Finite C B := Algebra.IsIntegral.finite
  haveI : Algebra.FormallyUnramified C B :=
    Algebra.FormallyUnramified.of_restrictScalars (R := MvPolynomial (Fin N) k) (A := C) (B := B)
  have hD : ((p : ℕ) : B ⊗[C] B) = 0 :=
    natCast_eq_zero_of_ringHom p (Algebra.TensorProduct.includeLeftRingHom (R := C)) hB
  have key : ∀ x : B, (1 ⊗ₜ[C] x - x ⊗ₜ[C] 1 : B ⊗[C] B) ^ (p ^ e) = 0 := by
    intro x
    rw [sub_pow_prime_pow p hD e, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      one_pow]
    have hx : x ^ (p ^ e) = (⟨x ^ (p ^ e), hpowC x⟩ : C) • (1 : B) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [hx, TensorProduct.tmul_smul, TensorProduct.smul_tmul', sub_self]
  let I : Ideal (B ⊗[C] B) := Ideal.span ((fun x : B => (1 ⊗ₜ[C] x - x ⊗ₜ[C] 1 : B ⊗[C] B)) '' (s : Set B))
  have hIfg : I.FG := by
    refine ⟨s.image fun x : B => (1 ⊗ₜ[C] x - x ⊗ₜ[C] 1 : B ⊗[C] B), ?_⟩
    rw [Finset.coe_image]
  have hInil : IsNilpotent I := by
    rw [Ideal.FG.isNilpotent_iff_le_nilradical hIfg]
    rw [Ideal.span_le]
    rintro _ ⟨x, _, rfl⟩
    exact ⟨p ^ e, key x⟩
  have hext : (Algebra.TensorProduct.includeRight : B →ₐ[C] B ⊗[C] B) =
      Algebra.TensorProduct.includeLeft := by
    have h2 : (Ideal.Quotient.mkₐ C I).comp (Algebra.TensorProduct.includeRight : B →ₐ[C] B ⊗[C] B) =
        (Ideal.Quotient.mkₐ C I).comp Algebra.TensorProduct.includeLeft := by
      refine AlgHom.ext_of_adjoin_eq_top hsC fun x hx => ?_
      show Ideal.Quotient.mk I (1 ⊗ₜ[C] x) = Ideal.Quotient.mk I (x ⊗ₜ[C] 1)
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨x, hx, rfl⟩
    refine Algebra.FormallyUnramified.ext I hInil fun x => ?_
    exact AlgHom.congr_fun h2 x
  have hepi : Algebra.IsEpi C B := by
    rw [Algebra.isEpi_iff_forall_one_tmul_eq]
    intro x
    have := AlgHom.congr_fun hext x
    simpa only [Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.includeLeft_apply] using this
  obtain ⟨c, hc⟩ := (Algebra.isEpi_iff_surjective_algebraMap_of_finite).mp hepi b
  rw [← hc]
  exact c.2

theorem hasFrobeniusExpansion_of_etale [PerfectField k] [Algebra.Etale (MvPolynomial (Fin N) k) B] (b : B) :
    HasFrobeniusExpansion k p N e b := by
  have hb := mem_adjoin_pow k p N e b
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    have := hasFrobeniusExpansion_term k p N e (B := B) y 0
    simpa using this
  | algebraMap r => exact hasFrobeniusExpansion_algebraMap k p N e r
  | add x y _ _ hx hy => exact hasFrobeniusExpansion_add k p N e hx hy
  | mul x y _ _ hx hy => exact hasFrobeniusExpansion_mul k p N e hx hy

end

section

variable (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] (N e : ℕ)

def exponentVector {q : ℕ} (α : Fin N → Fin q) : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)

theorem exponentVector_apply {q : ℕ} (α : Fin N → Fin q) (i : Fin N) : exponentVector N α i = α i := rfl

theorem prod_X_pow_eq_monomial {q : ℕ} (α : Fin N → Fin q) :
    (∏ i, (X i : MvPolynomial (Fin N) k) ^ (α i : ℕ)) = monomial (exponentVector N α) 1 := by
  rw [MvPolynomial.monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [exponentVector_apply]

theorem pow_prime_pow_eq_sum (g : MvPolynomial (Fin N) k) :
    g ^ (p ^ e) = ∑ v ∈ g.support, monomial ((p ^ e) • v) (coeff v g ^ (p ^ e)) := by
  have hA : (p : MvPolynomial (Fin N) k) = 0 := CharP.cast_eq_zero _ p
  conv_lhs => rw [g.as_sum]
  rw [← frobeniusPow_apply p hA e, map_sum]
  simp only [frobeniusPow_apply, monomial_pow]

theorem coeff_pow_prime_pow_smul (g : MvPolynomial (Fin N) k) (γ : Fin N →₀ ℕ) :
    coeff ((p ^ e) • γ) (g ^ (p ^ e)) = coeff γ g ^ (p ^ e) := by
  classical
  rw [pow_prime_pow_eq_sum k p N e, coeff_sum]
  simp only [coeff_monomial]
  have hinj : ∀ v : Fin N →₀ ℕ, (p ^ e) • v = (p ^ e) • γ ↔ v = γ := by
    intro v
    constructor
    · intro h
      ext i
      have := congrArg (fun f => f i) h
      simp only [Finsupp.smul_apply, smul_eq_mul] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos e) this
    · rintro rfl
      rfl
  simp only [hinj]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, zero_pow (pow_ne_zero e hp.out.ne_zero)]

theorem coeff_pow_prime_pow_of_not_dvd (g : MvPolynomial (Fin N) k) (m : Fin N →₀ ℕ) (i : Fin N)
    (hi : ¬ p ^ e ∣ m i) : coeff m (g ^ (p ^ e)) = 0 := by
  rw [pow_prime_pow_eq_sum k p N e, coeff_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [coeff_monomial, if_neg]
  rintro rfl
  exact hi ⟨v i, by simp [Finsupp.smul_apply]⟩

theorem not_dvd_mul_add_sub {q a b g : ℕ} (ha : a < q) (hb : b < q) (hab : a ≠ b) (hle : b ≤ q * g + a) :
    ¬ q ∣ q * g + a - b := by
  intro hdvd
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := by
      rcases g with _ | g'
      · simp at hle
        omega
      · exact ⟨g', rfl⟩
    have h1 : q * (g' + 1) + a - b = q * g' + (q + a - b) := by
      rw [Nat.mul_succ, Nat.add_assoc, Nat.add_sub_assoc (by omega)]
    rw [h1] at hdvd
    have h3 : q ∣ q + a - b := (Nat.dvd_add_right (Dvd.intro g' rfl)).mp hdvd
    have h4 := Nat.le_of_dvd (by omega) h3
    omega
  · have h1 : q * g + a - b = q * g + (a - b) := Nat.add_sub_assoc (le_of_lt h) _
    rw [h1] at hdvd
    have h3 : q ∣ a - b := (Nat.dvd_add_right (Dvd.intro g rfl)).mp hdvd
    have h4 := Nat.le_of_dvd (by omega) h3
    omega

theorem polynomial_frobenius_expansion_unique (g : (Fin N → Fin (p ^ e)) → MvPolynomial (Fin N) k)
    (h : ∑ α, g α ^ (p ^ e) * ∏ i, (X i : MvPolynomial (Fin N) k) ^ (α i : ℕ) = 0) : g = 0 := by
  classical
  funext α
  ext v
  simp only [Pi.zero_apply, MvPolynomial.coeff_zero_apply]
  have h' := congrArg (coeff ((p ^ e) • v + exponentVector N α)) h
  simp only [coeff_sum, MvPolynomial.coeff_zero_apply, prod_X_pow_eq_monomial, coeff_mul_monomial', mul_one] at h'
  rw [Finset.sum_eq_single α] at h'
  · rw [if_pos le_add_self, add_tsub_cancel_right, coeff_pow_prime_pow_smul] at h'
    exact (pow_eq_zero_iff (pow_ne_zero e hp.out.ne_zero)).mp h'
  · intro β _ hβ
    split_ifs with hle
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ
      apply coeff_pow_prime_pow_of_not_dvd k p N e _ _ i
      have hle_i := Finsupp.le_def.mp hle i
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        exponentVector_apply] at hle_i ⊢
      exact not_dvd_mul_add_sub (α i).2 (β i).2 (fun h => hi (Fin.ext h).symm) hle_i
    · rfl
  · intro h
    exact absurd (Finset.mem_univ α) h

end

def FrobeniusPolynomials (k : Type u) [Field k] (_p N _e : ℕ) : Type u := MvPolynomial (Fin N) k

def FrobeniusTarget (B : Type*) (_p _e : ℕ) : Type _ := B

section

variable (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] (N e : ℕ)

instance instCommRingFrobeniusPolynomials : CommRing (FrobeniusPolynomials k p N e) := inferInstanceAs (CommRing (MvPolynomial (Fin N) k))

instance instIsNoetherianRingFrobeniusPolynomials : IsNoetherianRing (FrobeniusPolynomials k p N e) :=
  inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin N) k))

instance instAlgebraMvPolynomialFrobeniusPolynomials : Algebra (MvPolynomial (Fin N) k) (FrobeniusPolynomials k p N e) :=
  RingHom.toAlgebra (frobeniusPow p (CharP.cast_eq_zero (MvPolynomial (Fin N) k) p) e :
    MvPolynomial (Fin N) k →+* FrobeniusPolynomials k p N e)

theorem algebraMap_frobeniusPolynomials (r : MvPolynomial (Fin N) k) :
    algebraMap (MvPolynomial (Fin N) k) (FrobeniusPolynomials k p N e) r = (r ^ (p ^ e) : MvPolynomial (Fin N) k) := rfl

def basisMonomial (α : Fin N → Fin (p ^ e)) : FrobeniusPolynomials k p N e := (∏ i, (X i : MvPolynomial (Fin N) k) ^ (α i : ℕ) :)

theorem basisMonomial_linearIndependent : LinearIndependent (MvPolynomial (Fin N) k) (basisMonomial k p N e) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : ∑ α, g α ^ (p ^ e) * ∏ i, (X i : MvPolynomial (Fin N) k) ^ (α i : ℕ) = 0 := hg
  have := polynomial_frobenius_expansion_unique k p N e g h0
  intro α
  exact congrFun this α

theorem basisMonomial_span [PerfectField k] :
    ⊤ ≤ Submodule.span (MvPolynomial (Fin N) k) (Set.range (basisMonomial k p N e)) := by
  rintro y -
  obtain ⟨c, hc⟩ := hasFrobeniusExpansion_algebraMap k p N e (B := MvPolynomial (Fin N) k)
    (y : MvPolynomial (Fin N) k)
  have hy : y = ∑ α, c α • basisMonomial k p N e α := hc
  rw [hy]
  exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

def monomialBasis [PerfectField k] : Module.Basis (Fin N → Fin (p ^ e)) (MvPolynomial (Fin N) k) (FrobeniusPolynomials k p N e) :=
  Module.Basis.mk (basisMonomial_linearIndependent k p N e) (basisMonomial_span k p N e)

theorem monomialBasis_apply [PerfectField k] (α : Fin N → Fin (p ^ e)) : monomialBasis k p N e α = basisMonomial k p N e α := by
  rw [monomialBasis, Module.Basis.mk_apply]

variable {B : Type u} [CommRing B] [Algebra (MvPolynomial (Fin N) k) B]

instance instCommRingFrobeniusTarget : CommRing (FrobeniusTarget B p e) := inferInstanceAs (CommRing B)

instance instAlgebraFrobeniusPolynomialsFrobeniusTarget : Algebra (FrobeniusPolynomials k p N e) (FrobeniusTarget B p e) :=
  inferInstanceAs (Algebra (MvPolynomial (Fin N) k) B)

instance instAlgebraMvPolynomialFrobeniusTarget : Algebra (MvPolynomial (Fin N) k) (FrobeniusTarget B p e) :=
  ((algebraMap (FrobeniusPolynomials k p N e) (FrobeniusTarget B p e)).comp (algebraMap (MvPolynomial (Fin N) k) (FrobeniusPolynomials k p N e))).toAlgebra

instance instIsScalarTowerMvPolynomialFrobeniusPolynomialsFrobeniusTarget :
    IsScalarTower (MvPolynomial (Fin N) k) (FrobeniusPolynomials k p N e) (FrobeniusTarget B p e) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

def frobeniusTargetEquiv : FrobeniusTarget B p e ≃+* B := RingEquiv.refl B

def frobeniusAlgHom : B →ₐ[MvPolynomial (Fin N) k] FrobeniusTarget B p e :=
  { (frobeniusPow p (natCast_eq_zero_target k p N (B := B)) e : B →+* FrobeniusTarget B p e) with
    commutes' := fun r => by
      show (algebraMap (MvPolynomial (Fin N) k) B r) ^ (p ^ e) =
        algebraMap (MvPolynomial (Fin N) k) B (r ^ (p ^ e))
      rw [map_pow] }

def relativeFrobenius : FrobeniusPolynomials k p N e ⊗[MvPolynomial (Fin N) k] B →ₐ[FrobeniusPolynomials k p N e] FrobeniusTarget B p e :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (frobeniusAlgHom k p N e) fun _ _ => Commute.all _ _

theorem relativeFrobenius_tmul (y : FrobeniusPolynomials k p N e) (b : B) :
    relativeFrobenius k p N e (y ⊗ₜ b) = algebraMap (FrobeniusPolynomials k p N e) (FrobeniusTarget B p e) y * (frobeniusTargetEquiv p e).symm (b ^ (p ^ e)) := rfl

theorem frobeniusTargetEquiv_algebraMap_basisMonomial (α : Fin N → Fin (p ^ e)) :
    frobeniusTargetEquiv p e (algebraMap (FrobeniusPolynomials k p N e) (FrobeniusTarget B p e) (basisMonomial k p N e α)) =
      ∏ i, (algebraMap (MvPolynomial (Fin N) k) B (X i)) ^ (α i : ℕ) := by
  show algebraMap (MvPolynomial (Fin N) k) B (∏ i, (X i : MvPolynomial (Fin N) k) ^ (α i : ℕ)) = _
  rw [map_prod]
  simp only [map_pow]

theorem frobeniusTargetEquiv_relativeFrobenius_sum (d : (Fin N → Fin (p ^ e)) → B) :
    frobeniusTargetEquiv p e (relativeFrobenius k p N e (∑ α, basisMonomial k p N e α ⊗ₜ d α)) =
      ∑ α, d α ^ (p ^ e) * ∏ i, (algebraMap (MvPolynomial (Fin N) k) B (X i)) ^ (α i : ℕ) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [relativeFrobenius_tmul, map_mul, frobeniusTargetEquiv_algebraMap_basisMonomial,
    RingEquiv.apply_symm_apply, mul_comm]

end

section

variable (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] (N e : ℕ)
variable {B : Type u} [CommRing B] [Algebra (MvPolynomial (Fin N) k) B]

theorem pow_eq_relativeFrobenius (z : FrobeniusPolynomials k p N e ⊗[MvPolynomial (Fin N) k] B) :
    z ^ (p ^ e) = Algebra.TensorProduct.includeRight (frobeniusTargetEquiv p e (relativeFrobenius k p N e z)) := by
  have hT : ((p : ℕ) : FrobeniusPolynomials k p N e ⊗[MvPolynomial (Fin N) k] B) = 0 :=
    natCast_eq_zero_of_ringHom p (algebraMap (MvPolynomial (Fin N) k) _)
      (CharP.cast_eq_zero (MvPolynomial (Fin N) k) p)
  have hq : p ^ e ≠ 0 := pow_ne_zero e hp.out.ne_zero
  induction z using TensorProduct.induction_on with
  | zero => rw [zero_pow hq, map_zero, map_zero, map_zero]
  | tmul y b =>
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.includeRight_apply]
    let y' : MvPolynomial (Fin N) k := y
    have h1 : (y ^ (p ^ e) : FrobeniusPolynomials k p N e) = y' • (1 : FrobeniusPolynomials k p N e) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    have h2 : frobeniusTargetEquiv p e (relativeFrobenius k p N e (y ⊗ₜ b)) = y' • b ^ (p ^ e) := by
      rw [Algebra.smul_def]
      rfl
    rw [h1, h2, TensorProduct.smul_tmul]
  | add x y hx hy => rw [add_pow_prime_pow p hT, hx, hy, map_add, map_add, map_add]

theorem relativeFrobenius_surjective [PerfectField k] [Algebra.Etale (MvPolynomial (Fin N) k) B] :
    Function.Surjective (relativeFrobenius k p N e (B := B)) := by
  intro t
  obtain ⟨c, hc⟩ := hasFrobeniusExpansion_of_etale k p N e (frobeniusTargetEquiv p e t)
  refine ⟨∑ α, basisMonomial k p N e α ⊗ₜ c α, (frobeniusTargetEquiv p e).injective ?_⟩
  rw [frobeniusTargetEquiv_relativeFrobenius_sum, ← hc]

theorem relativeFrobenius_ker_isNilpotent [Algebra.Etale (MvPolynomial (Fin N) k) B] :
    IsNilpotent (RingHom.ker (relativeFrobenius k p N e (B := B) :
      FrobeniusPolynomials k p N e ⊗[MvPolynomial (Fin N) k] B →+* FrobeniusTarget B p e)) := by
  haveI : IsNoetherianRing (FrobeniusPolynomials k p N e ⊗[MvPolynomial (Fin N) k] B) :=
    Algebra.FiniteType.isNoetherianRing (FrobeniusPolynomials k p N e) _
  rw [Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)]
  intro z hz
  have hz' : relativeFrobenius k p N e z = 0 := hz
  exact mem_nilradical.mpr ⟨p ^ e, by rw [pow_eq_relativeFrobenius k p N e z, hz', map_zero, map_zero]⟩

theorem relativeFrobenius_injective [PerfectField k] [Algebra.Etale (MvPolynomial (Fin N) k) B] :
    Function.Injective (relativeFrobenius k p N e (B := B)) := by
  have hsurj := relativeFrobenius_surjective k p N e (B := B)
  have hnil := relativeFrobenius_ker_isNilpotent k p N e (B := B)
  haveI : Algebra.FormallySmooth (FrobeniusPolynomials k p N e) (FrobeniusTarget B p e) :=
    (inferInstance : Algebra.FormallySmooth (MvPolynomial (Fin N) k) B)
  let s := Algebra.FormallySmooth.liftOfSurjective
    (AlgHom.id (FrobeniusPolynomials k p N e) (FrobeniusTarget B p e))
    (relativeFrobenius k p N e) hsurj hnil
  have hs : ∀ t, relativeFrobenius k p N e (s t) = t := fun t =>
    AlgHom.congr_fun (Algebra.FormallySmooth.comp_liftOfSurjective _ _ hsurj hnil) t
  have hid : s.comp (relativeFrobenius k p N e) = AlgHom.id _ _ := by
    refine Algebra.FormallyUnramified.ext _ hnil fun x => ?_
    rw [Ideal.Quotient.eq]
    show relativeFrobenius k p N e (s (relativeFrobenius k p N e x) - x) = 0
    rw [map_sub, hs, sub_self]
  intro x y hxy
  have hx : s (relativeFrobenius k p N e x) = x := AlgHom.congr_fun hid x
  have hy : s (relativeFrobenius k p N e y) = y := AlgHom.congr_fun hid y
  rw [← hx, ← hy, hxy]

theorem frobenius_expansion_unique [PerfectField k] [Algebra.Etale (MvPolynomial (Fin N) k) B]
    (c c' : (Fin N → Fin (p ^ e)) → B)
    (h : ∑ α, c α ^ (p ^ e) * ∏ i, (algebraMap (MvPolynomial (Fin N) k) B (X i)) ^ (α i : ℕ) =
      ∑ α, c' α ^ (p ^ e) * ∏ i, (algebraMap (MvPolynomial (Fin N) k) B (X i)) ^ (α i : ℕ)) :
    c = c' := by
  have hinj := relativeFrobenius_injective k p N e (B := B)
  have h1 : (∑ α, basisMonomial k p N e α ⊗ₜ[MvPolynomial (Fin N) k] c α) =
      ∑ α, basisMonomial k p N e α ⊗ₜ[MvPolynomial (Fin N) k] c' α := by
    apply hinj
    apply (frobeniusTargetEquiv p e).injective
    rw [frobeniusTargetEquiv_relativeFrobenius_sum, frobeniusTargetEquiv_relativeFrobenius_sum, h]
  have h2 : (∑ α, basisMonomial k p N e α ⊗ₜ[MvPolynomial (Fin N) k] (c α - c' α)) = 0 := by
    simp only [TensorProduct.tmul_sub, Finset.sum_sub_distrib, h1, sub_self]
  have h3 := TensorProduct.sum_tmul_basis_left_eq_zero (monomialBasis k p N e)
    (Finsupp.equivFunOnFinite.symm (fun α => c α - c' α)) (by
      rw [Finsupp.sum_fintype _ _ (fun _ => TensorProduct.tmul_zero _ _)]
      simpa [monomialBasis_apply] using h2)
  funext α
  have := congrArg (fun f => f α) h3
  simpa [sub_eq_zero] using this

end

end RelativeFrobenius

theorem frobenius_basis_of_etale (k B : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [CommRing B] (N e : ℕ) [Algebra (MvPolynomial (Fin N) k) B]
    [Algebra.Etale (MvPolynomial (Fin N) k) B] :
    ∀ b : B, ∃! c : (Fin N → Fin (p ^ e)) → B, b = ∑ α, (c α) ^ (p ^ e) *
      ∏ i, (algebraMap (MvPolynomial (Fin N) k) B (MvPolynomial.X i)) ^ (α i : ℕ) := by
  intro b
  obtain ⟨c, hc⟩ := RelativeFrobenius.hasFrobeniusExpansion_of_etale k p N e b
  exact ⟨c, hc, fun c' hc' =>
    RelativeFrobenius.frobenius_expansion_unique k p N e c' c (hc'.symm.trans hc)⟩

end

end Desingularization.FunctorialResolution.GroupoidSmoothness
