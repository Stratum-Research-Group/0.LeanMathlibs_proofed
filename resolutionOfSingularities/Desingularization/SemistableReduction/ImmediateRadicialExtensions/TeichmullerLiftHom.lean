import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TeichmullerLiftAdditive
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def sumDigit (I J : Fin n → Fin p) : Fin n → Fin p :=
  fun i => ⟨((I i : ℕ) + J i) % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩

def sumCarry (I J : Fin n → Fin p) : Fin n → Fin p :=
  fun i => ⟨((I i : ℕ) + J i) / p, by
    have h2 := (Fact.out : p.Prime).two_le
    have h1 := (I i).2
    have h3 := (J i).2
    exact Nat.div_lt_of_lt_mul (by nlinarith)⟩

theorem prod_pow_mul_prod_pow_eq_sumDigit_sumCarry {M : Type*} [CommMonoid M] (t : Fin n → M) (I J : Fin n → Fin p) :
    (∏ i, t i ^ (I i : ℕ)) * ∏ i, t i ^ (J i : ℕ) =
      (∏ i, t i ^ (sumDigit I J i : ℕ)) * (∏ i, t i ^ (sumCarry I J i : ℕ)) ^ p := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sumDigit, sumCarry]
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  exact (Nat.mod_add_div' _ p).symm

def zeroExponent : Fin n → Fin p := fun _ => ⟨0, (Fact.out : p.Prime).pos⟩

end

section
variable {A : Type*} [CommRing A] {H : Type*} [Field H] {ℓ : H → A} {p : ℕ} {n : ℕ} {u : Fin n → H}
  {e : H → (Fin n → Fin p) → H} {π : A →+* H} {ν Nn : A → ℝ≥0} {vH : Valuation H ℝ≥0} {ϑ c : ℝ≥0}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] {σ : A →+* F}
  [CharP A p] [Fact p.Prime] [CharP H p] [CharP F p]

theorem basisMonomial_zeroExponent : basisMonomial u (zeroExponent (p := p)) = 1 := by simp [basisMonomial, zeroExponent]

theorem monomialProd_zeroExponent (ut : Fin n → A) : monomialProd p ut zeroExponent = 1 := by simp [monomialProd, zeroExponent]

theorem TeichmullerLimitData.teichmullerApprox_one (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (N : ℕ) : teichmullerApprox ℓ p u e N 1 = 1 := by
  have he1 : e 1 = Pi.single zeroExponent 1 := by
    have := pBasisCoeff_basisMonomial_mul_pow J.T.he J.huniq (zeroExponent (p := p)) (1 : H)
    rwa [basisMonomial_zeroExponent, one_pow, one_mul] at this
  induction N with
  | zero => exact J.h1
  | succ N ih =>
    rw [teichmullerApprox_succ, he1, Finset.sum_eq_single zeroExponent (fun I _ hI => by
      rw [Pi.single_eq_of_ne hI, J.teichmullerApprox_zero, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, ih, one_pow, mul_one, monomialProd_zeroExponent]

theorem TeichmullerLimitData.teichmullerLift_one (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) : teichmullerLift ℓ p u e σ 1 = 1 := by
  have := J.tendsto_teichmullerApprox 1
  simp only [J.teichmullerApprox_one, map_one] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

theorem TeichmullerLimitData.teichmullerLift_basisMonomial (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (E : Fin n → Fin p) :
    teichmullerLift ℓ p u e σ (basisMonomial u E) = σ (monomialProd p (ℓ ∘ u) E) := by
  have := J.teichmullerLift_basisMonomial_mul_pow E 1
  rwa [one_pow, mul_one, J.teichmullerLift_one, one_pow, mul_one] at this

theorem TeichmullerLimitData.teichmullerLift_sum (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) {ι : Type*} (s : Finset ι) (f : ι → H) :
    teichmullerLift ℓ p u e σ (∑ i ∈ s, f i) = ∑ i ∈ s, teichmullerLift ℓ p u e σ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, J.teichmullerLift_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, J.teichmullerLift_add, ih]

theorem basisMonomial_mul_basisMonomial (I J : Fin n → Fin p) :
    basisMonomial u I * basisMonomial u J = basisMonomial u (sumDigit I J) * basisMonomial u (sumCarry I J) ^ p := prod_pow_mul_prod_pow_eq_sumDigit_sumCarry u I J

theorem monomialProd_mul_monomialProd (ut : Fin n → A) (I J : Fin n → Fin p) :
    monomialProd p ut I * monomialProd p ut J = monomialProd p ut (sumDigit I J) * monomialProd p ut (sumCarry I J) ^ p := prod_pow_mul_prod_pow_eq_sumDigit_sumCarry ut I J

end

section
variable {A : Type*} [CommRing A] {H : Type*} [Field H] {ℓ : H → A} {p : ℕ} {n : ℕ} {u : Fin n → H}
  {e : H → (Fin n → Fin p) → H} {π : A →+* H} {ν Nn : A → ℝ≥0} {vH : Valuation H ℝ≥0} {ϑ c : ℝ≥0}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] {σ : A →+* F}
  [CharP A p] [Fact p.Prime] [CharP H p] [CharP F p]

theorem TeichmullerLimitData.teichmullerLift_mul (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (y z : H) :
    teichmullerLift ℓ p u e σ (y * z) = teichmullerLift ℓ p u e σ y * teichmullerLift ℓ p u e σ z := by
  set D : H → H → F := fun y z => teichmullerLift ℓ p u e σ (y * z) - teichmullerLift ℓ p u e σ y * teichmullerLift ℓ p u e σ z with hD
  set ut := ℓ ∘ u
  have hexp : ∀ y z : H, y * z =
      ∑ I, ∑ I', basisMonomial u (sumDigit I I') * (basisMonomial u (sumCarry I I') * (e y I * e z I')) ^ p := by
    intro y z
    conv_lhs => rw [J.T.he y, J.T.he z]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
    have hc := basisMonomial_mul_basisMonomial (u := u) I I'
    calc basisMonomial u I * e y I ^ p * (basisMonomial u I' * e z I' ^ p) = (basisMonomial u I * basisMonomial u I') * (e y I * e z I') ^ p := by
          ring
      _ = _ := by rw [hc]; ring
  have hstep : ∀ y z, D y z = ∑ I, ∑ I', σ (monomialProd p ut (sumDigit I I')) *
      (D (basisMonomial u (sumCarry I I')) (e y I * e z I') + σ (monomialProd p ut (sumCarry I I')) * D (e y I) (e z I')) ^ p := by
    intro y z
    simp only [hD]
    rw [hexp y z, J.teichmullerLift_sum]
    simp only [J.teichmullerLift_sum, J.teichmullerLift_basisMonomial_mul_pow]
    rw [J.teichmullerLift_eq_sum y, J.teichmullerLift_eq_sum z, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [J.teichmullerLift_basisMonomial]
    have hc : σ (monomialProd p ut I) * σ (monomialProd p ut I') =
        σ (monomialProd p ut (sumDigit I I')) * σ (monomialProd p ut (sumCarry I I')) ^ p := by
      rw [← map_mul, monomialProd_mul_monomialProd, map_mul, map_pow]
    rw [show teichmullerLift ℓ p u e σ (basisMonomial u (sumCarry I I') * (e y I * e z I')) - σ (monomialProd p ut (sumCarry I I')) * teichmullerLift ℓ p u e σ (e y I * e z I') +
        σ (monomialProd p ut (sumCarry I I')) * (teichmullerLift ℓ p u e σ (e y I * e z I') - teichmullerLift ℓ p u e σ (e y I) * teichmullerLift ℓ p u e σ (e z I')) =
        teichmullerLift ℓ p u e σ (basisMonomial u (sumCarry I I') * (e y I * e z I')) - σ (monomialProd p ut (sumCarry I I')) * (teichmullerLift ℓ p u e σ (e y I) * teichmullerLift ℓ p u e σ (e z I'))
        by ring, sub_pow_char]
    linear_combination (-(teichmullerLift ℓ p u e σ (e y I) ^ p * teichmullerLift ℓ p u e σ (e z I') ^ p)) * hc
  have hbase : ∀ y z, ‖D y z‖₊ ≤ ϑ * c * (vH y * vH z) := by
    intro y z
    have e1 : D y z = (teichmullerLift ℓ p u e σ (y * z) - σ (ℓ (y * z))) -
        ((teichmullerLift ℓ p u e σ y - σ (ℓ y)) * teichmullerLift ℓ p u e σ z + σ (ℓ y) * (teichmullerLift ℓ p u e σ z - σ (ℓ z))) + σ (ℓ (y * z) - ℓ y * ℓ z) := by
      simp only [hD, map_sub, map_mul]; ring
    have hg : π (ℓ (y * z) - ℓ y * ℓ z) = 0 := by simp [J.T.hπ]
    have h4 : ‖σ (ℓ (y * z) - ℓ y * ℓ z)‖₊ ≤ ϑ * c * (vH y * vH z) := by
      refine (J.hσ _).trans ((J.T.hker _ hg).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul' le_rfl ((J.T.hN.sub_le_max _ _).trans (max_le ?_ ?_))
      · refine (J.T.hNℓ _).trans ?_
        rw [map_mul]; exact le_mul_of_one_le_left zero_le J.T.hc
      · refine (J.T.hN.mul _ _).trans ((mul_le_mul' (J.T.hNℓ _) (J.T.hNℓ _)).trans ?_)
        exact le_mul_of_one_le_left zero_le J.T.hc
    rw [e1]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ?_ h4)
    refine (nnnorm_sub_le_max _ _).trans (max_le ?_ ((IsUltrametricDist.nnnorm_add_le_max _ _).trans
      (max_le ?_ ?_)))
    · exact (J.nnnorm_teichmullerLift_sub_le _).trans (by rw [map_mul])
    · rw [nnnorm_mul, J.nnnorm_teichmullerLift]
      calc ‖teichmullerLift ℓ p u e σ y - σ (ℓ y)‖₊ * vH z ≤ ϑ * c * vH y * vH z := mul_le_mul' (J.nnnorm_teichmullerLift_sub_le y) le_rfl
        _ = _ := by ring
    · rw [nnnorm_mul, J.hσℓ]
      calc vH y * ‖teichmullerLift ℓ p u e σ z - σ (ℓ z)‖₊ ≤ vH y * (ϑ * c * vH z) := mul_le_mul' le_rfl (J.nnnorm_teichmullerLift_sub_le z)
        _ = _ := by ring
  have hfin : ∀ y z, ‖D y z‖₊ = 0 := by
    intro y z
    refine eq_zero_of_self_improving_bound (p := p) (f := fun x : H × H => ‖D x.1 x.2‖₊)
      (M := fun x : H × H => vH x.1 * vH x.2) J.hr2 (fun B _ hB => ?_)
      (fun x => hbase x.1 x.2) (y, z)
    rintro ⟨y, z⟩
    simp only
    rw [hstep]
    refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun I _ => ?_
    refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun I' _ => ?_
    rw [nnnorm_mul, nnnorm_pow]
    have hK := (J.hσ _).trans (monomialProd_le_valuation_basisMonomial (u := u) J.T.hν vH J.T.hνℓ (sumDigit I I'))
    have hE := (J.hσ _).trans (monomialProd_le_valuation_basisMonomial (u := u) J.T.hν vH J.T.hνℓ (sumCarry I I'))
    have h1 := hB (basisMonomial u (sumCarry I I'), e y I * e z I')
    have h2 := hB (e y I, e z I')
    simp only at h1 h2
    have hin : ‖D (basisMonomial u (sumCarry I I')) (e y I * e z I') + σ (monomialProd p ut (sumCarry I I')) * D (e y I) (e z I')‖₊
        ≤ B * vH (basisMonomial u (sumCarry I I')) * (vH (e y I) * vH (e z I')) := by
      refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine h1.trans (le_of_eq ?_); rw [map_mul]; ring
      · rw [nnnorm_mul]
        refine (mul_le_mul' hE h2).trans (le_of_eq ?_); ring
    have hcar : vH (basisMonomial u I) * vH (basisMonomial u I') = vH (basisMonomial u (sumDigit I I')) * vH (basisMonomial u (sumCarry I I')) ^ p := by
      rw [← map_mul, basisMonomial_mul_basisMonomial, map_mul, map_pow]
    have hy := J.T.hbd y I
    have hz := J.T.hbd z I'
    rw [map_mul, map_pow] at hy hz
    calc ‖σ (monomialProd p ut (sumDigit I I'))‖₊ * ‖D (basisMonomial u (sumCarry I I')) (e y I * e z I') +
          σ (monomialProd p ut (sumCarry I I')) * D (e y I) (e z I')‖₊ ^ p
        ≤ vH (basisMonomial u (sumDigit I I')) * (B * vH (basisMonomial u (sumCarry I I')) * (vH (e y I) * vH (e z I'))) ^ p :=
          mul_le_mul' hK (pow_le_pow_left₀ zero_le hin p)
      _ = B ^ p * ((vH (basisMonomial u I) * vH (e y I) ^ p) * (vH (basisMonomial u I') * vH (e z I') ^ p)) := by
          rw [mul_pow, mul_pow, mul_pow]
          linear_combination (B ^ p * vH (e y I) ^ p * vH (e z I') ^ p) * hcar.symm
      _ ≤ B ^ p * ((c * vH y) * (c * vH z)) := mul_le_mul' le_rfl (mul_le_mul' hy hz)
      _ = c ^ 2 * B ^ p * (vH y * vH z) := by ring
  have := nnnorm_eq_zero.1 (hfin y z)
  simp only [hD] at this
  linear_combination this

noncomputable def TeichmullerLimitData.teichmullerLiftHom (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) : H →+* F where
  toFun := teichmullerLift ℓ p u e σ
  map_one' := J.teichmullerLift_one
  map_mul' := J.teichmullerLift_mul
  map_zero' := J.teichmullerLift_zero
  map_add' := J.teichmullerLift_add

theorem TeichmullerLimitData.teichmullerLiftHom_apply (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (y : H) : J.teichmullerLiftHom y = teichmullerLift ℓ p u e σ y := rfl

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields
