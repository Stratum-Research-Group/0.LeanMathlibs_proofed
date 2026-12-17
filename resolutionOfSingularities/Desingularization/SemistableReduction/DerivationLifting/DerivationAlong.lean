import Desingularization.SemistableReduction.TaylorPolydiscs.TangentFiberInverseSubstitution
open MvPowerSeries

namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseCoordinateDerivation

section
variable {F Q : Type*} [CommRing F] [CommRing Q]

structure IsDerivationAlong (σ : F →+* Q) (D : F → Q) : Prop where
  add : ∀ x y, D (x + y) = D x + D y
  mul : ∀ x y, D (x * y) = σ x * D y + D x * σ y

variable {σ : F →+* Q} {D : F → Q}

lemma IsDerivationAlong.map_zero (h : IsDerivationAlong σ D) : D 0 = 0 := by
  have := h.add 0 0; rw [add_zero] at this; linear_combination -this

lemma IsDerivationAlong.map_one (h : IsDerivationAlong σ D) : D 1 = 0 := by
  have := h.mul 1 1; rw [mul_one, _root_.map_one, one_mul, mul_one] at this; linear_combination -this

lemma IsDerivationAlong.map_sum (h : IsDerivationAlong σ D) {ι : Type*} (s : Finset ι) (f : ι → F) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add, ih]

lemma IsDerivationAlong.map_pow (h : IsDerivationAlong σ D) (x : F) : ∀ n : ℕ, D (x ^ n) = (n : Q) * σ x ^ (n - 1) * D x
  | 0 => by simp [h.map_one]
  | n + 1 => by
    rw [pow_succ, h.mul, IsDerivationAlong.map_pow h x n, _root_.map_pow]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]; ring

lemma IsDerivationAlong.map_pow_char (p : ℕ) [CharP Q p] (h : IsDerivationAlong σ D) (x : F) : D (x ^ p) = 0 := by
  rw [h.map_pow, CharP.cast_eq_zero, zero_mul, zero_mul]

lemma IsDerivationAlong.map_prod (h : IsDerivationAlong σ D) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → F) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, D (f i) * ∏ j ∈ s.erase i, σ (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [h.map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, h.mul, ih, Finset.sum_insert ha, Finset.erase_insert ha, _root_.map_prod,
      Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun e => ha (e ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (fun e => ha (Finset.mem_of_mem_erase e))]
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def monomialPartialDeriv (u : ι → F) (I : ι → ℕ) (i : ι) : F :=
  (I i : F) * u i ^ (I i - 1) * ∏ m ∈ Finset.univ.erase i, u m ^ I m

lemma IsDerivationAlong.apply_prod_pow (h : IsDerivationAlong σ D) (u : ι → F) (I : ι → ℕ) :
    D (∏ m, u m ^ I m) = ∑ i, σ (monomialPartialDeriv u I i) * D (u i) := by
  rw [h.map_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.map_pow, monomialPartialDeriv, map_mul, map_mul, _root_.map_prod, map_natCast, _root_.map_pow]
  simp only [_root_.map_pow]
  ring

noncomputable def derivExpansionCoeff (p : ℕ) (u : ι → F) (a : (ι → Fin p) → F) (i : ι) : F :=
  ∑ I, a I ^ p * monomialPartialDeriv u (fun m => (I m : ℕ)) i

lemma IsDerivationAlong.apply_eq_sum_derivExpansionCoeff (p : ℕ) [CharP Q p] (h : IsDerivationAlong σ D) (u : ι → F) (a : (ι → Fin p) → F) (x : F)
    (hx : x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) :
    D x = ∑ i, σ (derivExpansionCoeff p u a i) * D (u i) := by
  rw [hx, h.map_sum]
  simp_rw [h.mul, h.map_pow_char p, mul_zero, zero_add, h.apply_prod_pow, derivExpansionCoeff, _root_.map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun I _ => ?_
  rw [map_mul]; ring

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseCoordinateDerivation

namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseCoordinateDerivation

section
variable {F : Type*} [Field F] {Q : Type*} [CommRing Q] {τ : Type*}

lemma eq_zero_of_mulVec_eq_zero {r : ℕ} (A : Matrix (Fin r) (Fin r) Q) (hA : IsUnit A.det)
    (v : Fin r → Q) (h : A.mulVec v = 0) : v = 0 := by
  have := congrArg (A⁻¹.mulVec) h
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

lemma degree_lt_of_add_eq {I J J' : τ →₀ ℕ} (h : J + J' = I) (hJ' : J' ≠ 0) :
    J.degree < I.degree := by
  have h1 : I.degree = J.degree + J'.degree := by rw [← h, map_add]
  have h2 : J'.degree ≠ 0 := fun e => hJ' ((Finsupp.degree_eq_zero_iff J').1 e)
  omega

theorem ringHom_ext_of_det_ne_zero (p : ℕ) [CharP Q p] (σ : F →+* Q) {r : ℕ} (u : Fin r → F)
    (hu : ∀ x, ∃ a : (Fin r → Fin p) → F, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (t : Fin r → F) (M : Matrix (Fin r) (Fin r) F) (hM : M.det ≠ 0)
    (hD : ∀ D, IsDerivationAlong σ D → ∀ a, D (t a) = ∑ i, σ (M a i) * D (u i))
    (φ₁ φ₂ : F →+* MvPowerSeries τ Q) (h₁ : ∀ x, constantCoeff (φ₁ x) = σ x)
    (h₂ : ∀ x, constantCoeff (φ₂ x) = σ x) (ht : ∀ a, φ₁ (t a) = φ₂ (t a)) : φ₁ = φ₂ := by
  classical
  have key : ∀ d (I : τ →₀ ℕ), I.degree = d → ∀ x, coeff I (φ₁ x) = coeff I (φ₂ x) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro I hI x
    by_cases hI0 : I = 0
    · subst hI0; rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h₁, h₂]
    set D : F → Q := fun x => coeff I (φ₁ x) - coeff I (φ₂ x) with hDdef
    have hDerivationAlong : IsDerivationAlong σ D := by
      refine ⟨fun x y => by simp only [hDdef, map_add]; ring, fun x y => ?_⟩
      simp only [hDdef, map_mul, coeff_mul]
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_add_of_mem (0, I) (I, 0) (by simp) (by simp)
        (by intro e; exact hI0 (congrArg Prod.fst e).symm)]
      · simp only [coeff_zero_eq_constantCoeff_apply, h₁, h₂]; ring
      · rintro ⟨J, J'⟩ hc ⟨h1, h2⟩
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc
        have hJ : J ≠ 0 := by
          rintro rfl; apply h1; simp only [zero_add] at hc; rw [hc]
        have hJ' : J' ≠ 0 := by
          rintro rfl; apply h2; simp only [add_zero] at hc; rw [hc]
        have e1 := ih _ (hI ▸ degree_lt_of_add_eq hc hJ') J rfl x
        have e2 := ih _ (hI ▸ degree_lt_of_add_eq ((add_comm J' J).trans hc) hJ) J' rfl y
        simp only [e1, e2, sub_self]
    have hDt : ∀ a, D (t a) = 0 := fun a => by simp [hDdef, ht a]
    have hU : IsUnit (M.map σ).det := by
      have : (M.map σ).det = σ M.det := by rw [RingHom.map_det]; rfl
      rw [this]; exact (isUnit_iff_ne_zero.2 hM).map σ
    have hv : (M.map σ).mulVec (fun i => D (u i)) = 0 := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      rw [← hD D hDerivationAlong a, hDt a]
    have hu0 : ∀ i, D (u i) = 0 := fun i => congrFun (eq_zero_of_mulVec_eq_zero _ hU _ hv) i
    obtain ⟨a, ha⟩ := hu x
    have := hDerivationAlong.apply_eq_sum_derivExpansionCoeff p u a x ha
    simp only [hu0, mul_zero, Finset.sum_const_zero] at this
    simpa [hDdef, sub_eq_zero] using this
  ext x I
  exact key _ I rfl x

theorem eq_C_constantCoeff_of_forall_exists_pow_eq (p : ℕ) [Fact p.Prime] {A R : Type*} [CommRing A] [CommRing R] [CharP R p]
    (φ : A →+* MvPowerSeries τ R) (x : A) (hx : ∀ N : ℕ, ∃ y, y ^ p ^ N = x) :
    φ x = C (constantCoeff (φ x)) := by
  classical
  have : CharP (MvPowerSeries τ R) p :=
    charP_of_injective_ringHom (f := (C : R →+* MvPowerSeries τ R)) C_injective p
  ext I
  by_cases hI : I = 0
  · subst hI; simp [coeff_zero_eq_constantCoeff_apply]
  rw [coeff_C, if_neg hI]
  obtain ⟨N, hN⟩ : ∃ N, I.degree < p ^ N := ⟨I.degree, Nat.lt_pow_self (Fact.out : p.Prime).one_lt⟩
  obtain ⟨y, rfl⟩ := hx N
  set g := φ y - C (constantCoeff (φ y)) with hgdef
  have hg : constantCoeff g = 0 := by simp [g]
  have : φ (y ^ p ^ N) = C (constantCoeff (φ y) ^ p ^ N) + g ^ p ^ N := by
    rw [map_pow, map_pow, ← add_pow_char_pow]; congr 1; simp [g]
  rw [this, map_add, coeff_C, if_neg hI, zero_add]
  apply coeff_of_lt_order
  refine lt_of_lt_of_le ?_ (le_order_pow_of_constantCoeff_eq_zero _ hg)
  exact_mod_cast hN

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseCoordinateDerivation
