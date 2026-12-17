import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.LiftAdditivity
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds

section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def boundConstant (I J : Fin n → Fin p) : Fin n → Fin p :=
  fun i => ⟨((I i : ℕ) + J i) % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩

def coefficientE (I J : Fin n → Fin p) : Fin n → Fin p :=
  fun i => ⟨((I i : ℕ) + J i) / p, by
    have h2 := (Fact.out : p.Prime).two_le
    have h1 := (I i).2
    have h3 := (J i).2
    exact Nat.div_lt_of_lt_mul (by nlinarith)⟩

theorem add_eq_carry {M : Type*} [CommMonoid M] (t : Fin n → M) (I J : Fin n → Fin p) :
    (∏ i, t i ^ (I i : ℕ)) * ∏ i, t i ^ (J i : ℕ) =
      (∏ i, t i ^ (boundConstant I J i : ℕ)) * (∏ i, t i ^ (coefficientE I J i : ℕ)) ^ p := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [boundConstant, coefficientE]
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  exact (Nat.mod_add_div' _ p).symm

def basePoint : Fin n → Fin p := fun _ => ⟨0, (Fact.out : p.Prime).pos⟩

end

section
variable {A : Type*} [CommRing A] {H : Type*} [Field H] {ℓ : H → A} {p : ℕ} {n : ℕ} {u : Fin n → H}
  {e : H → (Fin n → Fin p) → H} {π : A →+* H} {ν Nn : A → ℝ≥0} {vH : Valuation H ℝ≥0} {ϑ c : ℝ≥0}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] {σ : A →+* F}
  [CharP A p] [Fact p.Prime] [CharP H p] [CharP F p]

theorem monomial_zero : monomial u (basePoint (p := p)) = 1 := by simp [monomial, basePoint]

theorem monomialCoeff_zero (ut : Fin n → A) : monomialA p ut basePoint = 1 := by simp [monomialA, basePoint]

theorem TransitionData.approxSeq_one (J : TransitionData ℓ p u e π ν Nn vH ϑ c σ) (N : ℕ) : phi ℓ p u e N 1 = 1 := by
  have he1 : e 1 = Pi.single basePoint 1 := by
    have := expansion_monomial J.T.he J.huniq (basePoint (p := p)) (1 : H)
    rwa [monomial_zero, one_pow, one_mul] at this
  induction N with
  | zero => exact J.h1
  | succ N ih =>
    rw [approxSeq_succ, he1, Finset.sum_eq_single basePoint (fun I _ hI => by
      rw [Pi.single_eq_of_ne hI, J.approxSeq_zero, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, ih, one_pow, mul_one, monomialCoeff_zero]

theorem TransitionData.lift_one (J : TransitionData ℓ p u e π ν Nn vH ϑ c σ) : liftMap ℓ p u e σ 1 = 1 := by
  have := J.tendsto 1
  simp only [J.approxSeq_one, map_one] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

theorem TransitionData.lift_monomial_eq (J : TransitionData ℓ p u e π ν Nn vH ϑ c σ) (E : Fin n → Fin p) :
    liftMap ℓ p u e σ (monomial u E) = σ (monomialA p (ℓ ∘ u) E) := by
  have := J.lift_monomial E 1
  rwa [one_pow, mul_one, J.lift_one, one_pow, mul_one] at this

theorem TransitionData.lift_sum (J : TransitionData ℓ p u e π ν Nn vH ϑ c σ) {ι : Type*} (s : Finset ι) (f : ι → H) :
    liftMap ℓ p u e σ (∑ i ∈ s, f i) = ∑ i ∈ s, liftMap ℓ p u e σ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, J.lift_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, J.map_add, ih]

theorem monomial_add_carry (I J : Fin n → Fin p) :
    monomial u I * monomial u J = monomial u (boundConstant I J) * monomial u (coefficientE I J) ^ p := add_eq_carry u I J

theorem monomialCoeff_add_carry (ut : Fin n → A) (I J : Fin n → Fin p) :
    monomialA p ut I * monomialA p ut J = monomialA p ut (boundConstant I J) * monomialA p ut (coefficientE I J) ^ p := add_eq_carry ut I J

end

section
variable {A : Type*} [CommRing A] {H : Type*} [Field H] {ℓ : H → A} {p : ℕ} {n : ℕ} {u : Fin n → H}
  {e : H → (Fin n → Fin p) → H} {π : A →+* H} {ν Nn : A → ℝ≥0} {vH : Valuation H ℝ≥0} {ϑ c : ℝ≥0}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] {σ : A →+* F}
  [CharP A p] [Fact p.Prime] [CharP H p] [CharP F p]

theorem TransitionData.map_mul (J : TransitionData ℓ p u e π ν Nn vH ϑ c σ) (y z : H) :
    liftMap ℓ p u e σ (y * z) = liftMap ℓ p u e σ y * liftMap ℓ p u e σ z := by
  set D : H → H → F := fun y z => liftMap ℓ p u e σ (y * z) - liftMap ℓ p u e σ y * liftMap ℓ p u e σ z with hD
  set ut := ℓ ∘ u
  have hexp : ∀ y z : H, y * z =
      ∑ I, ∑ I', monomial u (boundConstant I I') * (monomial u (coefficientE I I') * (e y I * e z I')) ^ p := by
    intro y z
    conv_lhs => rw [J.T.he y, J.T.he z]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
    have hc := monomial_add_carry (u := u) I I'
    calc monomial u I * e y I ^ p * (monomial u I' * e z I' ^ p) = (monomial u I * monomial u I') * (e y I * e z I') ^ p := by
          ring
      _ = _ := by rw [hc]; ring
  have hstep : ∀ y z, D y z = ∑ I, ∑ I', σ (monomialA p ut (boundConstant I I')) *
      (D (monomial u (coefficientE I I')) (e y I * e z I') + σ (monomialA p ut (coefficientE I I')) * D (e y I) (e z I')) ^ p := by
    intro y z
    simp only [hD]
    rw [hexp y z, J.lift_sum]
    simp only [J.lift_sum, J.lift_monomial]
    rw [J.map_eq y, J.map_eq z, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [J.lift_monomial_eq]
    have hc : σ (monomialA p ut I) * σ (monomialA p ut I') =
        σ (monomialA p ut (boundConstant I I')) * σ (monomialA p ut (coefficientE I I')) ^ p := by
      rw [← _root_.map_mul, monomialCoeff_add_carry, _root_.map_mul, map_pow]
    rw [show liftMap ℓ p u e σ (monomial u (coefficientE I I') * (e y I * e z I')) - σ (monomialA p ut (coefficientE I I')) * liftMap ℓ p u e σ (e y I * e z I') +
        σ (monomialA p ut (coefficientE I I')) * (liftMap ℓ p u e σ (e y I * e z I') - liftMap ℓ p u e σ (e y I) * liftMap ℓ p u e σ (e z I')) =
        liftMap ℓ p u e σ (monomial u (coefficientE I I') * (e y I * e z I')) - σ (monomialA p ut (coefficientE I I')) * (liftMap ℓ p u e σ (e y I) * liftMap ℓ p u e σ (e z I'))
        by ring, sub_pow_char]
    linear_combination (-(liftMap ℓ p u e σ (e y I) ^ p * liftMap ℓ p u e σ (e z I') ^ p)) * hc
  have hbase : ∀ y z, ‖D y z‖₊ ≤ ϑ * c * (vH y * vH z) := by
    intro y z
    have e1 : D y z = (liftMap ℓ p u e σ (y * z) - σ (ℓ (y * z))) -
        ((liftMap ℓ p u e σ y - σ (ℓ y)) * liftMap ℓ p u e σ z + σ (ℓ y) * (liftMap ℓ p u e σ z - σ (ℓ z))) + σ (ℓ (y * z) - ℓ y * ℓ z) := by
      simp only [hD, map_sub, _root_.map_mul]; ring
    have hg : π (ℓ (y * z) - ℓ y * ℓ z) = 0 := by simp [J.T.hπ]
    have h4 : ‖σ (ℓ (y * z) - ℓ y * ℓ z)‖₊ ≤ ϑ * c * (vH y * vH z) := by
      refine (J.hσ _).trans ((J.T.hker _ hg).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul' le_rfl ((J.T.hN.sub _ _).trans (max_le ?_ ?_))
      · refine (J.T.hNℓ _).trans ?_
        rw [_root_.map_mul]; exact le_mul_of_one_le_left zero_le J.T.hc
      · refine (J.T.hN.mul _ _).trans ((mul_le_mul' (J.T.hNℓ _) (J.T.hNℓ _)).trans ?_)
        exact le_mul_of_one_le_left zero_le J.T.hc
    rw [e1]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ?_ h4)
    refine (nnnorm_sub_le _ _).trans (max_le ?_ ((IsUltrametricDist.nnnorm_add_le_max _ _).trans
      (max_le ?_ ?_)))
    · exact (J.dist_lt _).trans (by rw [_root_.map_mul])
    · rw [nnnorm_mul, J.bijective]
      calc ‖liftMap ℓ p u e σ y - σ (ℓ y)‖₊ * vH z ≤ ϑ * c * vH y * vH z := mul_le_mul' (J.dist_lt y) le_rfl
        _ = _ := by ring
    · rw [nnnorm_mul, J.hσℓ]
      calc vH y * ‖liftMap ℓ p u e σ z - σ (ℓ z)‖₊ ≤ vH y * (ϑ * c * vH z) := mul_le_mul' le_rfl (J.dist_lt z)
        _ = _ := by ring
  have hfin : ∀ y z, ‖D y z‖₊ = 0 := by
    intro y z
    refine initial_eq_zero (p := p) (f := fun x : H × H => ‖D x.1 x.2‖₊)
      (M := fun x : H × H => vH x.1 * vH x.2) J.hr2 (fun B _ hB => ?_)
      (fun x => hbase x.1 x.2) (y, z)
    rintro ⟨y, z⟩
    simp only
    rw [hstep]
    refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun I _ => ?_
    refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun I' _ => ?_
    rw [nnnorm_mul, nnnorm_pow]
    have hK := (J.hσ _).trans (monomialCoeff_le (u := u) J.T.hν vH J.T.hνℓ (boundConstant I I'))
    have hE := (J.hσ _).trans (monomialCoeff_le (u := u) J.T.hν vH J.T.hνℓ (coefficientE I I'))
    have h1 := hB (monomial u (coefficientE I I'), e y I * e z I')
    have h2 := hB (e y I, e z I')
    simp only at h1 h2
    have hin : ‖D (monomial u (coefficientE I I')) (e y I * e z I') + σ (monomialA p ut (coefficientE I I')) * D (e y I) (e z I')‖₊
        ≤ B * vH (monomial u (coefficientE I I')) * (vH (e y I) * vH (e z I')) := by
      refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine h1.trans (le_of_eq ?_); rw [_root_.map_mul]; ring
      · rw [nnnorm_mul]
        refine (mul_le_mul' hE h2).trans (le_of_eq ?_); ring
    have hcar : vH (monomial u I) * vH (monomial u I') = vH (monomial u (boundConstant I I')) * vH (monomial u (coefficientE I I')) ^ p := by
      rw [← _root_.map_mul, monomial_add_carry, _root_.map_mul, map_pow]
    have hy := J.T.hbd y I
    have hz := J.T.hbd z I'
    rw [_root_.map_mul, map_pow] at hy hz
    calc ‖σ (monomialA p ut (boundConstant I I'))‖₊ * ‖D (monomial u (coefficientE I I')) (e y I * e z I') +
          σ (monomialA p ut (coefficientE I I')) * D (e y I) (e z I')‖₊ ^ p
        ≤ vH (monomial u (boundConstant I I')) * (B * vH (monomial u (coefficientE I I')) * (vH (e y I) * vH (e z I'))) ^ p :=
          mul_le_mul' hK (pow_le_pow_left₀ zero_le hin p)
      _ = B ^ p * ((vH (monomial u I) * vH (e y I) ^ p) * (vH (monomial u I') * vH (e z I') ^ p)) := by
          rw [mul_pow, mul_pow, mul_pow]
          linear_combination (B ^ p * vH (e y I) ^ p * vH (e z I') ^ p) * hcar.symm
      _ ≤ B ^ p * ((c * vH y) * (c * vH z)) := mul_le_mul' le_rfl (mul_le_mul' hy hz)
      _ = c ^ 2 * B ^ p * (vH y * vH z) := by ring
  have := nnnorm_eq_zero.1 (hfin y z)
  simp only [hD] at this
  linear_combination this

noncomputable def TransitionData.hom (J : TransitionData ℓ p u e π ν Nn vH ϑ c σ) : H →+* F where
  toFun := liftMap ℓ p u e σ
  map_one' := J.lift_one
  map_mul' := J.map_mul
  map_zero' := J.lift_zero
  map_add' := J.map_add

theorem TransitionData.hom_apply (J : TransitionData ℓ p u e π ν Nn vH ϑ c σ) (y : H) : J.hom y = liftMap ℓ p u e σ y := rfl

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds
