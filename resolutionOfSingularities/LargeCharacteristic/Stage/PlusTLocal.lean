import Desingularization.MathlibCompat.RingHom
import LargeCharacteristic.Stage.GeneralStep
import LargeCharacteristic.Stage.PhaseOneTwist
import LargeCharacteristic.Stage.QuotientParameters

noncomputable section

open LaurentPolynomial

namespace LargeCharacteristic

section PlusTLocalChar

variable (R : Type*) [CommRing R] (r : ℕ)

def plusTLocal_char : Multiplicative (Fin (r + 1) → ℤ) →* LaurentPolynomial (Laurent R r) where
  toFun v := LaurentPolynomial.C (Laurent.monomial (Fin.init (Multiplicative.toAdd v)) 1) *
    T (Multiplicative.toAdd v (Fin.last r))
  map_one' := by
    have h0 : Fin.init (Multiplicative.toAdd (1 : Multiplicative (Fin (r + 1) → ℤ))) = 0 := rfl
    have h1 : (Multiplicative.toAdd (1 : Multiplicative (Fin (r + 1) → ℤ))) (Fin.last r) = 0 := rfl
    rw [h0, h1, Laurent.monomial, ← AddMonoidAlgebra.one_def, map_one, T_zero, mul_one]
  map_mul' a b := by
    have h0 : Fin.init (Multiplicative.toAdd (a * b)) =
        Fin.init (Multiplicative.toAdd a) + Fin.init (Multiplicative.toAdd b) := rfl
    have h1 : (Multiplicative.toAdd (a * b)) (Fin.last r) =
        Multiplicative.toAdd a (Fin.last r) + Multiplicative.toAdd b (Fin.last r) := rfl
    have h2 : (Laurent.monomial (Fin.init (Multiplicative.toAdd a) + Fin.init (Multiplicative.toAdd b))
        (1 : R)) = Laurent.monomial (Fin.init (Multiplicative.toAdd a)) 1 *
          Laurent.monomial (Fin.init (Multiplicative.toAdd b)) 1 := by
      rw [Laurent.monomial, Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.single_mul_single,
        one_mul]
    rw [h0, h1, h2, map_mul, T_add]
    ring

def plusTLocal_lam : Laurent R (r + 1) →ₐ[R] LaurentPolynomial (Laurent R r) :=
  AddMonoidAlgebra.lift R (LaurentPolynomial (Laurent R r)) (Fin (r + 1) → ℤ) (plusTLocal_char R r)

variable {R r}

theorem plusTLocal_lam_single (v : Fin (r + 1) → ℤ) (a : R) :
    plusTLocal_lam R r (AddMonoidAlgebra.single v a) =
      LaurentPolynomial.C (Laurent.monomial (Fin.init v) a) * T (v (Fin.last r)) := by
  rw [plusTLocal_lam, AddMonoidAlgebra.lift_single]
  simp only [plusTLocal_char, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [Algebra.smul_def, ← mul_assoc, LaurentPolynomial.algebraMap_apply, ← map_mul]
  congr 2
  rw [Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

theorem plusTLocal_lam_apply (x : Laurent R (r + 1)) :
    plusTLocal_lam R r x = ∑ v ∈ x.coeff.support,
      LaurentPolynomial.C (Laurent.monomial (Fin.init v) (x.coeff v)) * T (v (Fin.last r)) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun v _ => plusTLocal_lam_single v _

theorem plusTLocal_lam_mapDomain (y : Laurent R r) :
    plusTLocal_lam R r (AddMonoidAlgebra.mapDomain AffineStage.StageFiltration.baseDegree y) =
      LaurentPolynomial.C y := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [AddMonoidAlgebra.mapDomain_add, map_add, hx, hy, map_add]
  | single l a =>
    rw [AddMonoidAlgebra.mapDomain_single, plusTLocal_lam_single]
    have h1 : Fin.init (AffineStage.StageFiltration.baseDegree l : Fin (r + 1) → ℤ) = l := by
      simp [AffineStage.StageFiltration.baseDegree]
    have h2 : (AffineStage.StageFiltration.baseDegree l : Fin (r + 1) → ℤ) (Fin.last r) = 0 := by
      simp [AffineStage.StageFiltration.baseDegree]
    rw [h1, h2, T_zero, mul_one, Laurent.monomial]

def plusTLocal_unitT : (Laurent R (r + 1))ˣ where
  val := AddMonoidAlgebra.single (Pi.single (Fin.last r) 1) 1
  inv := AddMonoidAlgebra.single (Pi.single (Fin.last r) (-1)) 1
  val_inv := by
    rw [AddMonoidAlgebra.single_mul_single, ← Pi.single_add, add_neg_cancel, Pi.single_zero,
      one_mul, ← AddMonoidAlgebra.one_def]
  inv_val := by
    rw [AddMonoidAlgebra.single_mul_single, ← Pi.single_add, neg_add_cancel, Pi.single_zero,
      one_mul, ← AddMonoidAlgebra.one_def]

theorem plusTLocal_unitT_zpow (n : ℤ) :
    ((plusTLocal_unitT ^ n : (Laurent R (r + 1))ˣ) : Laurent R (r + 1)) =
      AddMonoidAlgebra.single (Pi.single (Fin.last r) n) 1 := by
  induction n using Int.induction_on with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    change AddMonoidAlgebra.single _ _ * AddMonoidAlgebra.single _ _ = _
    rw [AddMonoidAlgebra.single_mul_single, ← Pi.single_add, one_mul]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change AddMonoidAlgebra.single _ _ * AddMonoidAlgebra.single _ _ = _
    rw [AddMonoidAlgebra.single_mul_single, ← Pi.single_add, one_mul, sub_eq_add_neg]

def plusTLocal_lamInv : LaurentPolynomial (Laurent R r) →+* Laurent R (r + 1) :=
  LaurentPolynomial.eval₂ (AddMonoidAlgebra.mapDomainRingHom R AffineStage.StageFiltration.baseDegree)
    plusTLocal_unitT

theorem plusTLocal_lamInv_lam (x : Laurent R (r + 1)) :
    plusTLocal_lamInv (plusTLocal_lam R r x) = x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single v a =>
    rw [plusTLocal_lam_single, plusTLocal_lamInv, eval₂_C_mul_T, plusTLocal_unitT_zpow,
      AddMonoidAlgebra.mapDomainRingHom_apply, Laurent.monomial, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [AffineStage.StageFiltration.baseDegree]
    · simp [AffineStage.StageFiltration.baseDegree, Fin.init, Fin.castSucc_ne_last]

theorem plusTLocal_lam_injective : Function.Injective (plusTLocal_lam R r) := by
  intro x y h
  rw [← plusTLocal_lamInv_lam x, ← plusTLocal_lamInv_lam y, h]

end PlusTLocalChar

namespace AffineStage

namespace StageFiltration

variable {R : Type*} [CommRing R] {r : ℕ} {st : AffineStage R r} (D : st.StageFiltration)

theorem plusTLocal_mem_plusIdeal_of (v : Fin (r + 1) → ℤ) {a : R} (ha : a ∈ st.J (Fin.init v))
    (y : st.algebra) (hy : y ∈ D.FF (-v (Fin.last r)))
    (hya : (y : Laurent R r) = Laurent.monomial (Fin.init v) a) : a ∈ D.plusIdeal v :=
  Ideal.mem_inf.2 ⟨ha, Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨y, hy, hya⟩)⟩

theorem plusTLocal_exists_of_mem_plusIdeal {v : Fin (r + 1) → ℤ} {a : R} (h : a ∈ D.plusIdeal v) :
    a ∈ st.J (Fin.init v) ∧ ∃ y ∈ D.FF (-v (Fin.last r)),
      (y : Laurent R r) = Laurent.monomial (Fin.init v) a := by
  obtain ⟨haJ, haF⟩ := Ideal.mem_inf.1 h
  obtain ⟨y, hy, hya⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 haF)
  exact ⟨haJ, y, hy, hya⟩

theorem plusTLocal_coeff_mem (x : D.plus) (v : Fin (r + 1) → ℤ) :
    (x : Laurent R (r + 1)).coeff v ∈ D.plusIdeal v :=
  x.2 v

def plusTLocal_term (x : D.plus) (v : Fin (r + 1) → ℤ) : st.algebra :=
  ⟨Laurent.monomial (Fin.init v) ((x : Laurent R (r + 1)).coeff v),
    st.monomial_mem_algebra (D.plusTLocal_exists_of_mem_plusIdeal (D.plusTLocal_coeff_mem x v)).1⟩

theorem plusTLocal_term_mem (x : D.plus) (v : Fin (r + 1) → ℤ) :
    D.plusTLocal_term x v ∈ D.FF (-v (Fin.last r)) := by
  obtain ⟨-, y, hy, hya⟩ := D.plusTLocal_exists_of_mem_plusIdeal (D.plusTLocal_coeff_mem x v)
  have h : D.plusTLocal_term x v = y := Subtype.ext hya.symm
  rw [h]
  exact hy

def plusTLocal_sum (x : D.plus) : LaurentPolynomial st.algebra :=
  ∑ v ∈ (x : Laurent R (r + 1)).coeff.support,
    LaurentPolynomial.C (D.plusTLocal_term x v) * T (v (Fin.last r))

theorem plusTLocal_incl_sum (x : D.plus) :
    phaseOneTwist_incl st.algebra (D.plusTLocal_sum x) =
      plusTLocal_lam R r (x : Laurent R (r + 1)) := by
  rw [plusTLocal_lam_apply, plusTLocal_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [phaseOneTwist_incl_C_mul_T]
  rfl

def plusTLocal_psi0 : D.plus →+* LaurentPolynomial st.algebra where
  toFun := D.plusTLocal_sum
  map_one' := phaseOneTwist_incl_injective (by
    rw [D.plusTLocal_incl_sum, map_one, OneMemClass.coe_one, map_one])
  map_mul' x y := phaseOneTwist_incl_injective (by
    rw [D.plusTLocal_incl_sum, map_mul, D.plusTLocal_incl_sum, D.plusTLocal_incl_sum,
      MulMemClass.coe_mul, map_mul])
  map_zero' := phaseOneTwist_incl_injective (by
    rw [D.plusTLocal_incl_sum, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' x y := phaseOneTwist_incl_injective (by
    rw [D.plusTLocal_incl_sum, map_add, D.plusTLocal_incl_sum, D.plusTLocal_incl_sum,
      AddMemClass.coe_add, map_add])

theorem plusTLocal_incl_psi0 (x : D.plus) :
    phaseOneTwist_incl st.algebra (D.plusTLocal_psi0 x) = plusTLocal_lam R r (x : Laurent R (r + 1)) :=
  D.plusTLocal_incl_sum x

theorem plusTLocal_psi0_injective : Function.Injective D.plusTLocal_psi0 := by
  intro x y h
  refine Subtype.ext (plusTLocal_lam_injective ?_)
  rw [← D.plusTLocal_incl_psi0, ← D.plusTLocal_incl_psi0, h]

theorem plusTLocal_incl_C (b : st.algebra) :
    phaseOneTwist_incl st.algebra (LaurentPolynomial.C b) = LaurentPolynomial.C (b : Laurent R r) := by
  have h := phaseOneTwist_incl_C_mul_T b 0
  rw [T_zero, T_zero, mul_one, mul_one] at h
  exact h

theorem plusTLocal_psi0_includeBase (b : st.algebra) :
    D.plusTLocal_psi0 (D.includeBase b) = LaurentPolynomial.C b := by
  refine phaseOneTwist_incl_injective ?_
  rw [D.plusTLocal_incl_psi0, plusTLocal_incl_C]
  exact plusTLocal_lam_mapDomain (b : Laurent R r)

theorem plusTLocal_psi0_plusT : D.plusTLocal_psi0 D.plusT = T 1 := by
  refine phaseOneTwist_incl_injective ?_
  rw [D.plusTLocal_incl_psi0]
  have h := phaseOneTwist_incl_C_mul_T (S := st.algebra) 1 1
  rw [map_one, one_mul, OneMemClass.coe_one, map_one, one_mul] at h
  rw [h]
  change plusTLocal_lam R r (AddMonoidAlgebra.single (Pi.single (Fin.last r) 1) 1) = _
  rw [plusTLocal_lam_single]
  have h0 : Fin.init (Pi.single (Fin.last r) (1 : ℤ) : Fin (r + 1) → ℤ) = 0 := by
    funext i
    simp [Fin.init, Fin.castSucc_ne_last]
  rw [h0, Pi.single_eq_same, Laurent.monomial, ← AddMonoidAlgebra.one_def, map_one, one_mul]

theorem plusTLocal_degreeMap_single (j' : Fin r) :
    D.degreeMap (Pi.single (Fin.castSucc j') 1) = Fin.snoc (Pi.single j' 1) (-(D.eps j' : ℤ)) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [degreeMap, Fin.init, Fin.castSucc_ne_last, Pi.single_apply, Fin.castSucc_inj]
  · simp [degreeMap, Fin.init, Pi.single_apply]

theorem plusTLocal_psi0_tau (M j : ℕ) (hM : 1 ≤ M) (j' : Fin r) :
    D.plusTLocal_psi0 (D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j'))) =
      LaurentPolynomial.C (st.tauElem j') * T (-(D.eps j' : ℤ)) := by
  refine phaseOneTwist_incl_injective ?_
  rw [D.plusTLocal_incl_psi0, phaseOneTwist_incl_C_mul_T]
  change plusTLocal_lam R r (AddMonoidAlgebra.mapDomain D.degreeMap
    (AddMonoidAlgebra.single (Pi.single (Fin.castSucc j') 1) 1)) = _
  rw [AddMonoidAlgebra.mapDomain_single, plusTLocal_lam_single, plusTLocal_degreeMap_single,
    Fin.init_snoc, Fin.snoc_last]
  rfl

theorem plusTLocal_psi0_coeff (x : D.plus) (c : ℤ) :
    (D.plusTLocal_psi0 x).coeff c = ∑ v ∈ (x : Laurent R (r + 1)).coeff.support,
      if v (Fin.last r) = c then D.plusTLocal_term x v else 0 := by
  change (D.plusTLocal_sum x).coeff c = _
  rw [plusTLocal_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem plusTLocal_psi0_coeff_mem (x : D.plus) (c : ℤ) :
    (D.plusTLocal_psi0 x).coeff c ∈ D.FF (-c) := by
  rw [D.plusTLocal_psi0_coeff]
  refine Ideal.sum_mem _ fun v _ => ?_
  split_ifs with h
  · rw [← h]
    exact D.plusTLocal_term_mem x v
  · exact Ideal.zero_mem _

theorem plusTLocal_exists_psi0_eq (i : ℤ) (f : st.algebra) (hf : f ∈ D.FF i) :
    ∃ y : D.plus, D.plusTLocal_psi0 y = LaurentPolynomial.C f * T (-i) := by
  have hmem : ∀ l, AddMonoidAlgebra.single (Fin.snoc l (-i) : Fin (r + 1) → ℤ)
      ((f : Laurent R r).coeff l) ∈ D.plus := by
    intro l
    refine (D.plusStage 1 0 le_rfl).monomial_mem_algebra ?_
    refine D.plusTLocal_mem_plusIdeal_of _ (by rw [Fin.init_snoc]; exact f.2 l)
      ⟨Laurent.component (f : Laurent R r) l, st.algebra_isGraded f f.2 l⟩ ?_ ?_
    · rw [Fin.snoc_last, neg_neg]
      exact D.FF_homogeneous i f hf l _
    · rw [Fin.init_snoc]
      rfl
  refine ⟨⟨∑ l ∈ (f : Laurent R r).coeff.support,
      AddMonoidAlgebra.single (Fin.snoc l (-i) : Fin (r + 1) → ℤ) ((f : Laurent R r).coeff l),
      Subalgebra.sum_mem _ fun l _ => hmem l⟩, ?_⟩
  refine phaseOneTwist_incl_injective ?_
  rw [D.plusTLocal_incl_psi0, phaseOneTwist_incl_C_mul_T]
  change plusTLocal_lam R r (∑ l ∈ (f : Laurent R r).coeff.support,
      AddMonoidAlgebra.single (Fin.snoc l (-i) : Fin (r + 1) → ℤ) ((f : Laurent R r).coeff l)) = _
  rw [map_sum]
  conv_rhs => rw [← phaseOneTwist_sum_component (f : Laurent R r), map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [plusTLocal_lam_single, Fin.init_snoc, Fin.snoc_last]
  rfl

end StageFiltration

end AffineStage

section PlusTLocalAdjoin

variable {O : Type*} [CommRing O] {e : ℕ}

def plusTLocal_adjoin (t : Fin e → O) (a : Fin e → ℕ) : Subalgebra O (LaurentPolynomial O) :=
  Algebra.adjoin O (insert (LaurentPolynomial.T 1)
    (Set.range fun i => LaurentPolynomial.C (t i) * LaurentPolynomial.T (-(a i : ℤ))))

theorem plusTLocal_adjoin_T_mem (t : Fin e → O) (a : Fin e → ℕ) :
    (T 1 : LaurentPolynomial O) ∈ plusTLocal_adjoin t a :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem plusTLocal_adjoin_gen_mem (t : Fin e → O) (a : Fin e → ℕ) (i : Fin e) :
    LaurentPolynomial.C (t i) * T (-(a i : ℤ)) ∈ plusTLocal_adjoin t a :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem plusTLocal_prod_T {ι : Type*} (s : Finset ι) (n : ι → ℤ) :
    ∏ k ∈ s, (T (n k) : LaurentPolynomial O) = T (∑ k ∈ s, n k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, T_zero]
  | insert k s hk ih => rw [Finset.prod_insert hk, Finset.sum_insert hk, ih, T_add]

theorem plusTLocal_T_mem_of_nonneg (t : Fin e → O) (a : Fin e → ℕ) (n : ℤ) (hn : 0 ≤ n) :
    (T n : LaurentPolynomial O) ∈ plusTLocal_adjoin t a := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have h : (T (m : ℤ) : LaurentPolynomial O) = T 1 ^ m := by rw [T_pow, mul_one]
  rw [h]
  exact pow_mem (plusTLocal_adjoin_T_mem t a) m

theorem plusTLocal_C_mul_T_mem (t : Fin e → O) (a : Fin e → ℕ) (i : ℤ) (z : O)
    (hz : z ∈ Ideal.span {y | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * (a k : ℤ) ∧
      ∏ k, t k ^ b k = y}) :
    LaurentPolynomial.C z * T (-i) ∈ plusTLocal_adjoin t a := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb, rfl⟩ := hy
    have hs : ∑ k, ((b k : ℕ) : ℤ) * -(a k : ℤ) = -∑ k, (b k : ℤ) * (a k : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h1 : ∏ k, (LaurentPolynomial.C (t k) * T (-(a k : ℤ))) ^ b k =
        LaurentPolynomial.C (∏ k, t k ^ b k) * T (-∑ k, (b k : ℤ) * (a k : ℤ)) := by
      simp only [mul_pow, Finset.prod_mul_distrib, map_prod, map_pow, T_pow]
      rw [plusTLocal_prod_T, hs]
    have h2 : LaurentPolynomial.C (∏ k, t k ^ b k) * T (-i) =
        (∏ k, (LaurentPolynomial.C (t k) * T (-(a k : ℤ))) ^ b k) *
          T (∑ k, (b k : ℤ) * (a k : ℤ) - i) := by
      rw [h1, mul_assoc, ← T_add]
      congr 2
      ring
    rw [h2]
    exact mul_mem (prod_mem fun k _ => pow_mem (plusTLocal_adjoin_gen_mem t a k) _)
      (plusTLocal_T_mem_of_nonneg t a _ (by linarith))
  | zero => rw [map_zero, zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_eq_mul, map_mul, mul_assoc]
    refine mul_mem ?_ hx
    rw [C_eq_algebraMap]
    exact Subalgebra.algebraMap_mem _ c

theorem plusTLocal_map_C_mul_T {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (b : A) (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ f (LaurentPolynomial.C b * T n) = LaurentPolynomial.C (f b) * T n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
  refine LaurentPolynomial.ext fun m => ?_
  rw [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

theorem plusTLocal_map_C {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (b : A) :
    AddMonoidAlgebra.mapRingHom ℤ f (LaurentPolynomial.C b) = LaurentPolynomial.C (f b) := by
  have h := plusTLocal_map_C_mul_T f b 0
  rw [T_zero, T_zero, mul_one, mul_one] at h
  exact h

end PlusTLocalAdjoin

namespace AffineStage

namespace StageFiltration

variable {R : Type*} [CommRing R] {r : ℕ} {st : AffineStage R r} (D : st.StageFiltration)
  (q : Ideal st.algebra) [q.IsPrime]

def plusTLocal_psi : D.plus →+* LaurentPolynomial (Localization.AtPrime q) :=
  (AddMonoidAlgebra.mapRingHom ℤ (algebraMap st.algebra (Localization.AtPrime q))).comp
    D.plusTLocal_psi0

theorem plusTLocal_psi_apply (x : D.plus) :
    D.plusTLocal_psi q x =
      AddMonoidAlgebra.mapRingHom ℤ (algebraMap st.algebra (Localization.AtPrime q)) (D.plusTLocal_psi0 x) :=
  rfl

variable {e : ℕ} (t : Fin e → st.algebra) (a : Fin e → ℕ)
  (hFF : ∀ i : ℤ, (D.FF i).map (algebraMap st.algebra (Localization.AtPrime q)) =
    Ideal.span {y | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * (a k : ℤ) ∧
      ∏ k, algebraMap st.algebra (Localization.AtPrime q) (t k) ^ b k = y})
include hFF

theorem plusTLocal_psi_mem (x : D.plus) :
    D.plusTLocal_psi q x ∈
      plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime q) (t i)) a := by
  have hx : D.plusTLocal_psi0 x = ∑ c ∈ (D.plusTLocal_psi0 x).coeff.support,
      LaurentPolynomial.C ((D.plusTLocal_psi0 x).coeff c) * T c := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (D.plusTLocal_psi0 x)]
    rw [Finsupp.sum]
    exact Finset.sum_congr rfl fun c _ => single_eq_C_mul_T _ _
  rw [plusTLocal_psi_apply, hx, map_sum]
  refine Subalgebra.sum_mem _ fun c _ => ?_
  rw [plusTLocal_map_C_mul_T]
  have hz : algebraMap st.algebra (Localization.AtPrime q) ((D.plusTLocal_psi0 x).coeff c) ∈
      Ideal.span {y | ∃ b : Fin e →₀ ℕ, -c ≤ ∑ k, (b k : ℤ) * (a k : ℤ) ∧
        ∏ k, algebraMap st.algebra (Localization.AtPrime q) (t k) ^ b k = y} := by
    rw [← hFF (-c)]
    exact Ideal.mem_map_of_mem _ (D.plusTLocal_psi0_coeff_mem x c)
  have h := plusTLocal_C_mul_T_mem (fun i => algebraMap st.algebra (Localization.AtPrime q) (t i)) a
    (-c) _ hz
  rwa [neg_neg] at h

def plusTLocal_psiA : D.plus →+*
    plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime q) (t i)) a :=
  (D.plusTLocal_psi q).codRestrict _ (D.plusTLocal_psi_mem q t a hFF)

theorem plusTLocal_coe_psiA (x : D.plus) :
    (D.plusTLocal_psiA q t a hFF x : LaurentPolynomial (Localization.AtPrime q)) = D.plusTLocal_psi q x :=
  rfl

theorem plusTLocal_psiA_includeBase (b : st.algebra) :
    D.plusTLocal_psiA q t a hFF (D.includeBase b) =
      algebraMap (Localization.AtPrime q) _ (algebraMap st.algebra (Localization.AtPrime q) b) := by
  refine Subtype.ext ?_
  rw [plusTLocal_coe_psiA, plusTLocal_psi_apply, plusTLocal_psi0_includeBase, plusTLocal_map_C,
    Subalgebra.coe_algebraMap, C_eq_algebraMap]

theorem plusTLocal_psiA_plusT :
    D.plusTLocal_psiA q t a hFF D.plusT = ⟨T 1, plusTLocal_adjoin_T_mem _ a⟩ := by
  refine Subtype.ext ?_
  rw [plusTLocal_coe_psiA, plusTLocal_psi_apply, plusTLocal_psi0_plusT]
  have h := plusTLocal_map_C_mul_T (algebraMap st.algebra (Localization.AtPrime q)) 1 1
  simp only [map_one, one_mul] at h
  exact h

theorem plusTLocal_psiA_tau (M j : ℕ) (hM : 1 ≤ M) (j' : Fin r) :
    (D.plusTLocal_psiA q t a hFF (D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j'))) :
      LaurentPolynomial (Localization.AtPrime q)) =
      LaurentPolynomial.C (algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j')) *
        T (-(D.eps j' : ℤ)) := by
  rw [plusTLocal_coe_psiA, plusTLocal_psi_apply, plusTLocal_psi0_tau, plusTLocal_map_C_mul_T]

attribute [irreducible] plusTLocal_psi0 plusTLocal_psi plusTLocal_psiA

end StageFiltration

end AffineStage

end LargeCharacteristic

end

noncomputable section

open LaurentPolynomial IsLocalRing

namespace LargeCharacteristic

section PlusTLocalQuotient

variable {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime] (x : A)
  (Pb : Ideal (A ⧸ Ideal.span {x})) [Pb.IsPrime]
  (hPb : Pb.comap (Ideal.Quotient.mk (Ideal.span {x})) = P)

def plusTLocal_quotTo :
    Localization.AtPrime P ⧸ Ideal.span {algebraMap A (Localization.AtPrime P) x} →+*
      Localization.AtPrime Pb :=
  Ideal.Quotient.lift _ (Localization.localRingHom P Pb (Ideal.Quotient.mk _) hPb.symm) (by
    intro z hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    rw [map_mul, Localization.localRingHom_to_map,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self x), map_zero, mul_zero])

theorem plusTLocal_quotTo_mk (y : A) :
    plusTLocal_quotTo P x Pb hPb (Ideal.Quotient.mk _ (algebraMap A _ y)) =
      algebraMap (A ⧸ Ideal.span {x}) (Localization.AtPrime Pb) (Ideal.Quotient.mk _ y) := by
  rw [plusTLocal_quotTo, Ideal.Quotient.lift_mk, Localization.localRingHom_to_map]

def plusTLocal_quotBase :
    A ⧸ Ideal.span {x} →+* Localization.AtPrime P ⧸ Ideal.span {algebraMap A (Localization.AtPrime P) x} :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (algebraMap A _)) (by
    intro z hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    rw [RingHom.comp_apply, map_mul, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), mul_zero])

theorem plusTLocal_quotBase_mk (y : A) :
    plusTLocal_quotBase P x (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (algebraMap A _ y) := by
  rw [plusTLocal_quotBase, Ideal.Quotient.lift_mk, RingHom.comp_apply]

def plusTLocal_quotFrom :
    Localization.AtPrime Pb →+*
      Localization.AtPrime P ⧸ Ideal.span {algebraMap A (Localization.AtPrime P) x} :=
  IsLocalization.lift (M := Pb.primeCompl) (g := plusTLocal_quotBase P x) (by
    rintro ⟨b, hb⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hy : y ∉ P := by
      rw [← hPb, Ideal.mem_comap]
      exact hb
    change IsUnit (plusTLocal_quotBase P x (Ideal.Quotient.mk _ y))
    rw [plusTLocal_quotBase_mk]
    exact (IsLocalization.map_units (Localization.AtPrime P) (⟨y, hy⟩ : P.primeCompl)).map _)

theorem plusTLocal_quotFrom_map (y : A) :
    plusTLocal_quotFrom P x Pb hPb
        (algebraMap (A ⧸ Ideal.span {x}) (Localization.AtPrime Pb) (Ideal.Quotient.mk _ y)) =
      Ideal.Quotient.mk _ (algebraMap A _ y) := by
  rw [plusTLocal_quotFrom, IsLocalization.lift_eq, plusTLocal_quotBase_mk]

def plusTLocal_quotEquiv :
    (Localization.AtPrime P ⧸ Ideal.span {algebraMap A (Localization.AtPrime P) x}) ≃+*
      Localization.AtPrime Pb :=
  RingEquiv.ofRingHom (plusTLocal_quotTo P x Pb hPb) (plusTLocal_quotFrom P x Pb hPb)
    (by
      refine IsLocalization.ringHom_ext Pb.primeCompl
        (Ideal.Quotient.ringHom_ext (RingHom.ext fun y => ?_))
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [plusTLocal_quotFrom_map, plusTLocal_quotTo_mk])
    (by
      refine Ideal.Quotient.ringHom_ext
        (IsLocalization.ringHom_ext P.primeCompl (RingHom.ext fun y => ?_))
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [plusTLocal_quotTo_mk, plusTLocal_quotFrom_map])

theorem plusTLocal_quotEquiv_mk (y : A) :
    plusTLocal_quotEquiv P x Pb hPb (Ideal.Quotient.mk _ (algebraMap A _ y)) =
      algebraMap (A ⧸ Ideal.span {x}) (Localization.AtPrime Pb) (Ideal.Quotient.mk _ y) :=
  plusTLocal_quotTo_mk P x Pb hPb y

end PlusTLocalQuotient

section PlusTLocalPoly

variable {C : Type*} [CommRing C] (Pb : Ideal C) [Pb.IsPrime] {Ab : Type*} [CommRing Ab] {σ : Type*}
  (eq : MvPolynomial σ Ab ≃+* C)

def plusTLocal_polyEquiv :
    Localization.AtPrime (Pb.comap eq) ≃+* Localization.AtPrime Pb :=
  IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (Pb.comap eq)) (Localization.AtPrime Pb)
    eq (eq.map_primeCompl_comap_eq Pb)

theorem plusTLocal_polyEquiv_map (f : MvPolynomial σ Ab) :
    plusTLocal_polyEquiv Pb eq (algebraMap _ _ f) = algebraMap _ _ (eq f) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ f

end PlusTLocalPoly

section PlusTLocalChain

variable {B : Type*} [CommRing B] (qp : Ideal B) [qp.IsPrime] (U : Submonoid B)
  {C : Type*} [CommRing C] [Algebra B C] [IsLocalization U C]
  (P : Ideal C) [P.IsPrime] (hP : P.comap (algebraMap B C) = qp)
include U hP

theorem plusTLocal_isLocalization_atPrime :
    IsLocalization.AtPrime (Localization.AtPrime P) qp := by
  have : IsScalarTower B C (Localization.AtPrime P) := IsScalarTower.of_algebraMap_eq' rfl
  have h := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (M := U) (S := C)
    (T := Localization.AtPrime P) P
  subst hP
  exact h

def plusTLocal_locEquiv : Localization.AtPrime qp ≃+* Localization.AtPrime P :=
  haveI := plusTLocal_isLocalization_atPrime qp U P hP
  (IsLocalization.algEquiv qp.primeCompl (Localization.AtPrime qp) (Localization.AtPrime P)).toRingEquiv

theorem plusTLocal_locEquiv_map (y : B) :
    plusTLocal_locEquiv qp U P hP (algebraMap B _ y) =
      algebraMap C (Localization.AtPrime P) (algebraMap B C y) := by
  have := plusTLocal_isLocalization_atPrime qp U P hP
  exact AlgEquiv.commutes
    (IsLocalization.algEquiv qp.primeCompl (Localization.AtPrime qp) (Localization.AtPrime P)) y

variable (xT : B) (Pb : Ideal (C ⧸ Ideal.span {algebraMap B C xT})) [Pb.IsPrime]
  (hPb : Pb.comap (Ideal.Quotient.mk _) = P)
  {Ab : Type*} [CommRing Ab] {σ : Type*}
  (eq : MvPolynomial σ Ab ≃+* C ⧸ Ideal.span {algebraMap B C xT})

def plusTLocal_chain :
    Localization.AtPrime (Pb.comap eq) ≃+*
      Localization.AtPrime qp ⧸ Ideal.span {algebraMap B (Localization.AtPrime qp) xT} :=
  (plusTLocal_polyEquiv Pb eq).trans
    ((plusTLocal_quotEquiv P (algebraMap B C xT) Pb hPb).symm.trans
      (Ideal.quotientEquiv _ _ (plusTLocal_locEquiv qp U P hP) (by
        rw [Ideal.map_span, Set.image_singleton]
        congr 2
        exact (plusTLocal_locEquiv_map qp U P hP xT).symm)).symm)

theorem plusTLocal_chain_map (f : MvPolynomial σ Ab) (y : B)
    (hf : eq f = Ideal.Quotient.mk _ (algebraMap B C y)) :
    plusTLocal_chain qp U P hP xT Pb hPb eq (algebraMap _ _ f) =
      Ideal.Quotient.mk _ (algebraMap B (Localization.AtPrime qp) y) := by
  rw [plusTLocal_chain, RingEquiv.trans_apply, RingEquiv.trans_apply,
    plusTLocal_polyEquiv_map, hf, RingEquiv.symm_apply_eq, RingEquiv.symm_apply_eq,
    Ideal.quotientEquiv_mk, plusTLocal_locEquiv_map, plusTLocal_quotEquiv_mk]

end PlusTLocalChain

end LargeCharacteristic

end

noncomputable section

open LaurentPolynomial IsLocalRing

namespace LargeCharacteristic

section PlusTLocalIndependence

variable {L : Type*} [CommRing L] (I J : Ideal L) {ι κ : Type*} [DecidableEq κ]

theorem plusTLocal_indep_comp (F : Finset ι) (G : Finset κ) (g : ι → κ) (hg : ∀ i ∈ F, g i ∈ G)
    (hinj : ∀ i ∈ F, ∀ i' ∈ F, g i = g i' → i = i') (v : κ → L)
    (hv : ∀ c : κ → L, ∑ k ∈ G, c k * v k ∈ I → ∀ k ∈ G, c k ∈ J)
    (c : ι → L) (hc : ∑ i ∈ F, c i * v (g i) ∈ I) : ∀ i ∈ F, c i ∈ J := by
  classical
  let c' : κ → L := fun k => ∑ i ∈ F with g i = k, c i
  have hsum : ∑ k ∈ G, c' k * v k = ∑ i ∈ F, c i * v (g i) := by
    rw [← Finset.sum_fiberwise_of_maps_to hg]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  intro i hi
  have h := hv c' (by rw [hsum]; exact hc) (g i) (hg i hi)
  have hci : c' (g i) = c i := by
    refine Finset.sum_eq_single_of_mem i (Finset.mem_filter.2 ⟨hi, rfl⟩) fun i' hi' hne => ?_
    exact absurd (hinj i' (Finset.mem_filter.1 hi').1 i hi (Finset.mem_filter.1 hi').2) hne
  rwa [hci] at h

end PlusTLocalIndependence

namespace AffineStage

namespace StageFiltration

variable {R : Type*} [CommRing R] {r : ℕ} {st : AffineStage R r} (D : st.StageFiltration)
  (q : Ideal st.algebra) [q.IsPrime] {e : ℕ} (t : Fin e → st.algebra) (a : Fin e → ℕ)
  (hFF : ∀ i : ℤ, (D.FF i).map (algebraMap st.algebra (Localization.AtPrime q)) =
    Ideal.span {y | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * (a k : ℤ) ∧
      ∏ k, algebraMap st.algebra (Localization.AtPrime q) (t k) ^ b k = y})
include hFF

theorem plusTLocal_gen_mem_map (k : Fin e) :
    algebraMap st.algebra (Localization.AtPrime q) (t k) ∈
      (D.FF (a k)).map (algebraMap st.algebra (Localization.AtPrime q)) := by
  rw [hFF]
  refine Ideal.subset_span ⟨Finsupp.single k 1, ?_, ?_⟩
  · rw [Finset.sum_eq_single k (fun k' _ hk' => by rw [Finsupp.single_eq_of_ne hk', Nat.cast_zero,
      zero_mul]) (fun h => absurd (Finset.mem_univ k) h)]
    simp
  · rw [Finset.prod_eq_single k (fun k' _ hk' => by rw [Finsupp.single_eq_of_ne hk', pow_zero])
      (fun h => absurd (Finset.mem_univ k) h)]
    simp

omit hFF in
theorem plusTLocal_psi_includeBase (b : st.algebra) :
    D.plusTLocal_psi q (D.includeBase b) =
      LaurentPolynomial.C (algebraMap st.algebra (Localization.AtPrime q) b) := by
  rw [plusTLocal_psi_apply, plusTLocal_psi0_includeBase, plusTLocal_map_C]

theorem plusTLocal_exists_frac (w : LaurentPolynomial (Localization.AtPrime q))
    (hw : w ∈ plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime q) (t i)) a) :
    ∃ (x : D.plus) (s : st.algebra), s ∈ q.primeCompl ∧
      w * LaurentPolynomial.C (algebraMap st.algebra (Localization.AtPrime q) s) = D.plusTLocal_psi q x := by
  induction hw using Algebra.adjoin_induction with
  | mem w hw =>
    rcases hw with rfl | ⟨k, rfl⟩
    · refine ⟨D.plusT, 1, q.primeCompl.one_mem, ?_⟩
      rw [map_one, map_one, mul_one, plusTLocal_psi_apply, plusTLocal_psi0_plusT]
      have h := plusTLocal_map_C_mul_T (algebraMap st.algebra (Localization.AtPrime q)) 1 1
      simp only [map_one, one_mul] at h
      exact h.symm
    · obtain ⟨⟨⟨f, hf⟩, s⟩, hfs⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl
        (Localization.AtPrime q)).1 (D.plusTLocal_gen_mem_map q t a hFF k)
      dsimp only at hfs
      obtain ⟨y, hy⟩ := D.plusTLocal_exists_psi0_eq (a k) f hf
      refine ⟨y, s, s.2, ?_⟩
      rw [plusTLocal_psi_apply, hy, plusTLocal_map_C_mul_T, ← hfs, map_mul]
      ring
  | algebraMap o =>
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl o
    refine ⟨D.includeBase b, s, s.2, ?_⟩
    rw [D.plusTLocal_psi_includeBase q b, ← C_eq_algebraMap, ← map_mul, IsLocalization.mk'_spec]
  | add w1 w2 hw1 hw2 ih1 ih2 =>
    obtain ⟨x1, s1, hs1, h1⟩ := ih1
    obtain ⟨x2, s2, hs2, h2⟩ := ih2
    refine ⟨x1 * D.includeBase s2 + x2 * D.includeBase s1, s1 * s2, q.primeCompl.mul_mem hs1 hs2, ?_⟩
    simp only [map_add, map_mul, D.plusTLocal_psi_includeBase q]
    rw [← h1, ← h2]
    ring
  | mul w1 w2 hw1 hw2 ih1 ih2 =>
    obtain ⟨x1, s1, hs1, h1⟩ := ih1
    obtain ⟨x2, s2, hs2, h2⟩ := ih2
    refine ⟨x1 * x2, s1 * s2, q.primeCompl.mul_mem hs1 hs2, ?_⟩
    simp only [map_mul]
    rw [← h1, ← h2]
    ring

theorem plusTLocal_isLocalization :
    letI := (D.plusTLocal_psiA q t a hFF).toAlgebra
    IsLocalization (q.primeCompl.map D.includeBase)
      (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime q) (t i)) a) := by
  let _ := (D.plusTLocal_psiA q t a hFF).toAlgebra
  have halg : ∀ x, algebraMap D.plus
      (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime q) (t i)) a) x =
      D.plusTLocal_psiA q t a hFF x := fun x => rfl
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, s, hs, rfl⟩
    rw [halg, plusTLocal_psiA_includeBase]
    exact (IsLocalization.map_units (Localization.AtPrime q) (⟨s, hs⟩ : q.primeCompl)).map _
  · intro z
    obtain ⟨x, s, hs, h⟩ := D.plusTLocal_exists_frac q t a hFF z.1 z.2
    refine ⟨(x, ⟨D.includeBase s, s, hs, rfl⟩), ?_⟩
    dsimp only
    rw [halg, halg]
    refine Subtype.ext ?_
    rw [MulMemClass.coe_mul, plusTLocal_coe_psiA, plusTLocal_coe_psiA, D.plusTLocal_psi_includeBase q]
    exact h
  · intro x y hxy
    rw [halg, halg] at hxy
    have h0 : AddMonoidAlgebra.mapRingHom ℤ (algebraMap st.algebra (Localization.AtPrime q))
        (D.plusTLocal_psi0 (x - y)) = 0 := by
      rw [← plusTLocal_psi_apply, map_sub, ← D.plusTLocal_coe_psiA q t a hFF x,
        ← D.plusTLocal_coe_psiA q t a hFF y, hxy, sub_self]
    have hc : ∀ c, ∃ m : q.primeCompl, (m : st.algebra) * (D.plusTLocal_psi0 (x - y)).coeff c = 0 := by
      intro c
      rw [← IsLocalization.map_eq_zero_iff q.primeCompl (Localization.AtPrime q)]
      have h := congrArg (fun p => p.coeff c) h0
      simpa only [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using h
    choose m hm using hc
    let s : st.algebra := ∏ c ∈ (D.plusTLocal_psi0 (x - y)).coeff.support, (m c : st.algebra)
    have hs : s ∈ q.primeCompl := prod_mem fun c _ => (m c).2
    have hkey : ∀ c, s * (D.plusTLocal_psi0 (x - y)).coeff c = 0 := by
      intro c
      by_cases hc : c ∈ (D.plusTLocal_psi0 (x - y)).coeff.support
      · change (∏ c ∈ (D.plusTLocal_psi0 (x - y)).coeff.support, (m c : st.algebra)) * _ = 0
        rw [← Finset.mul_prod_erase _ _ hc, mul_comm (m c : st.algebra), mul_assoc, hm c, mul_zero]
      · rw [Finsupp.notMem_support_iff.1 hc, mul_zero]
    have hzero : D.plusTLocal_psi0 (D.includeBase s * (x - y)) = 0 := by
      rw [map_mul, plusTLocal_psi0_includeBase, ← smul_eq_C_mul]
      refine LaurentPolynomial.ext fun c => ?_
      simpa using hkey c
    refine ⟨⟨D.includeBase s, s, hs, rfl⟩, ?_⟩
    have h := D.plusTLocal_psi0_injective (show D.plusTLocal_psi0 (D.includeBase s * (x - y)) =
      D.plusTLocal_psi0 0 by rw [hzero, map_zero])
    rw [mul_sub, sub_eq_zero] at h
    exact h

end StageFiltration

end AffineStage

end LargeCharacteristic

end

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

section PlusTLocalAbstract

variable {B : Type*} [CommRing B] (qp : Ideal B) [qp.IsPrime] (U : Submonoid B)
  (hU : Disjoint (U : Set B) qp)
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {e : ℕ} (t : Fin e → O)
  (ht : Ideal.span (Set.range t) = maximalIdeal O)
  (a : Fin e → ℕ)
  {A : Type*} [CommRing A] [Algebra O A] [Algebra B A] [IsLocalization U A]
  (hOP : (qp.map (algebraMap B A)).comap (algebraMap O A) = maximalIdeal O)
  (xT : B) (hxT : xT ∈ qp) (gen : {i // 0 < a i} → A)
  (φ : MvPolynomial {i // 0 < a i} (O ⧸ (Ideal.span (t '' {i | 0 < a i}))) ≃+* A ⧸ (Ideal.span {algebraMap B A xT}))
  (hφC : ∀ o : O, φ (MvPolynomial.C (Ideal.Quotient.mk _ o)) = Ideal.Quotient.mk _ (algebraMap O A o))
  (hφX : ∀ i, φ (MvPolynomial.X i) = Ideal.Quotient.mk _ (gen i))
include hU ht hOP hxT hφC hφX

open Classical in
theorem plusTLocal_abstract [IsLocalRing (O ⧸ (Ideal.span (t '' {i | 0 < a i})))]
    (hLocPoly : ∀ {s : ℕ} (Q : Ideal (MvPolynomial (Fin s) (O ⧸ (Ideal.span (t '' {i | 0 < a i}))))) [Q.IsPrime],
      Q.comap MvPolynomial.C = maximalIdeal (O ⧸ (Ideal.span (t '' {i | 0 < a i}))) →
      IsRegularLocalRing (Localization.AtPrime Q) ∧
        ∀ (α : Fin (Fintype.card {i // a i = 0}) → Localization.AtPrime Q) (β : Fin s → Localization.AtPrime Q),
          ∑ i, α i * algebraMap (MvPolynomial (Fin s) (O ⧸ (Ideal.span (t '' {i | 0 < a i})))) (Localization.AtPrime Q)
              (MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (t '' {i | 0 < a i})) (t ((Fintype.equivFin {i // a i = 0}).symm i)))) +
              ∑ k ∈ Finset.univ.filter (fun k => MvPolynomial.X k ∈ Q),
                β k * algebraMap (MvPolynomial (Fin s) (O ⧸ (Ideal.span (t '' {i | 0 < a i})))) (Localization.AtPrime Q) (MvPolynomial.X k) ∈
            maximalIdeal (Localization.AtPrime Q) ^ 2 →
          (∀ i, α i ∈ maximalIdeal (Localization.AtPrime Q)) ∧
            ∀ k, MvPolynomial.X k ∈ Q → β k ∈ maximalIdeal (Localization.AtPrime Q)) :
    IsRegularLocalRing (Localization.AtPrime qp ⧸ Ideal.span {algebraMap B (Localization.AtPrime qp) xT}) ∧
      ∀ {r : ℕ} (F : Finset (Fin r)) (z : Fin r → B) (κ : ∀ j ∈ F, Fin e)
        (_ : ∀ j₁ (h₁ : j₁ ∈ F) j₂ (h₂ : j₂ ∈ F), κ j₁ h₁ = κ j₂ h₂ → j₁ = j₂)
        (_ : ∀ j (hj : j ∈ F), z j ∈ qp ∧
          (a (κ j hj) = 0 → algebraMap B A (z j) = algebraMap O A (t (κ j hj))) ∧
          ∀ h : 0 < a (κ j hj), algebraMap B A (z j) = gen ⟨κ j hj, h⟩)
        (α : Fin r → (Localization.AtPrime qp ⧸ Ideal.span {algebraMap B (Localization.AtPrime qp) xT})),
        ∑ j ∈ F, α j * Ideal.Quotient.mk _ (algebraMap B (Localization.AtPrime qp) (z j)) ∈ ((maximalIdeal (Localization.AtPrime qp)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B (Localization.AtPrime qp) xT}))) ^ 2 →
        ∀ j ∈ F, α j ∈ ((maximalIdeal (Localization.AtPrime qp)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B (Localization.AtPrime qp) xT}))) := by
  classical
  have hPprime : (qp.map (algebraMap B A)).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint U A qp ‹_› hU
  have hPc : (qp.map (algebraMap B A)).comap (algebraMap B A) = qp := IsLocalization.under_map_of_isPrime_disjoint U A ‹_› hU
  have hTP : algebraMap B A xT ∈ (qp.map (algebraMap B A)) := Ideal.mem_map_of_mem _ hxT
  have hxsP : (Ideal.span {algebraMap B A xT}) ≤ (qp.map (algebraMap B A)) := (Ideal.span_singleton_le_iff_mem _).2 hTP
  have hPbprime : ((qp.map (algebraMap B A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hxsP)
  have hPb : ((qp.map (algebraMap B A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}))).comap (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT})) = (qp.map (algebraMap B A)) := Ideal.comap_map_mk hxsP
  obtain ⟨eqv, hC, hX⟩ : ∃ eqv : MvPolynomial (Fin (Fintype.card {i // 0 < a i})) (O ⧸ (Ideal.span (t '' {i | 0 < a i}))) ≃+* A ⧸ (Ideal.span {algebraMap B A xT}),
      (∀ o : O, eqv (MvPolynomial.C (Ideal.Quotient.mk _ o)) = Ideal.Quotient.mk _ (algebraMap O A o)) ∧
      ∀ (i : Fin e) (hi : 0 < a i), eqv (MvPolynomial.X (Fintype.equivFin {i // 0 < a i} ⟨i, hi⟩)) =
        Ideal.Quotient.mk _ (gen ⟨i, hi⟩) := by
    refine ⟨(MvPolynomial.renameEquiv (O ⧸ (Ideal.span (t '' {i | 0 < a i}))) (Fintype.equivFin {i // 0 < a i}).symm).toRingEquiv.trans φ,
      fun o => ?_, fun i hi => ?_⟩
    · rw [RingEquiv.trans_apply, ← hφC]
      exact congrArg φ (MvPolynomial.rename_C _ _)
    · rw [RingEquiv.trans_apply, ← hφX]
      refine congrArg φ ((MvPolynomial.rename_X _ _).trans ?_)
      rw [Equiv.symm_apply_apply]
  have hQC : (((qp.map (algebraMap B A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}))).comap eqv).comap MvPolynomial.C = maximalIdeal (O ⧸ (Ideal.span (t '' {i | 0 < a i}))) := by
    ext z
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.mem_comap, Ideal.mem_comap, hC o, ← Ideal.mem_comap, hPb, ← Ideal.mem_comap, hOP,
      ← quotientParameters_map_maximalIdeal, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    refine ⟨fun h => ⟨o, h, rfl⟩, ?_⟩
    rintro ⟨o', ho', he⟩
    rw [Ideal.Quotient.eq] at he
    have := (quotientParameters_le_maximalIdeal t ht a) he
    simpa using (maximalIdeal O).add_mem ho' (((maximalIdeal O).neg_mem_iff).2 this)
  obtain ⟨hregQ, hind⟩ := hLocPoly (((qp.map (algebraMap B A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}))).comap eqv) hQC
  let Φ := plusTLocal_chain qp U (qp.map (algebraMap B A)) hPc xT ((qp.map (algebraMap B A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}))) hPb eqv
  have hΦ : ∀ (f : MvPolynomial (Fin (Fintype.card {i // 0 < a i})) (O ⧸ (Ideal.span (t '' {i | 0 < a i})))) (y : B),
      eqv f = Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}) (algebraMap B A y) →
      Φ (algebraMap _ _ f) = Ideal.Quotient.mk _ (algebraMap B (Localization.AtPrime qp) y) :=
    fun f y hf => plusTLocal_chain_map qp U (qp.map (algebraMap B A)) hPc xT ((qp.map (algebraMap B A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}))) hPb eqv f y hf
  have hregq : IsRegularLocalRing (Localization.AtPrime qp ⧸ Ideal.span {algebraMap B (Localization.AtPrime qp) xT}) := IsRegularLocalRing.of_ringEquiv Φ
  refine ⟨hregq, ?_⟩
  intro r F z κ hκ hz α hα j₀ hj₀
  have hmax : ((maximalIdeal (Localization.AtPrime qp)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B (Localization.AtPrime qp) xT}))) = maximalIdeal (Localization.AtPrime qp ⧸ Ideal.span {algebraMap B (Localization.AtPrime qp) xT}) := quotientParameters_map_maximalIdeal _
  rw [hmax] at hα ⊢
  have hmQ : (maximalIdeal (Localization.AtPrime qp ⧸ Ideal.span {algebraMap B (Localization.AtPrime qp) xT})).map Φ.symm = maximalIdeal (Localization.AtPrime (((qp.map (algebraMap B A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}))).comap eqv)) :=
    map_ringEquiv_maximalIdeal Φ.symm
  have hmQ' : (maximalIdeal (Localization.AtPrime (((qp.map (algebraMap B A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}))).comap eqv))).map Φ = maximalIdeal (Localization.AtPrime qp ⧸ Ideal.span {algebraMap B (Localization.AtPrime qp) xT}) := map_ringEquiv_maximalIdeal Φ
  let g : Fin r → (Option (Fin (Fintype.card {i // a i = 0}) ⊕ Fin (Fintype.card {i // 0 < a i}))) := fun j =>
    if h : j ∈ F then
      (if h0 : a (κ j h) = 0 then some (Sum.inl (Fintype.equivFin {i // a i = 0} ⟨κ j h, h0⟩))
        else some (Sum.inr (Fintype.equivFin {i // 0 < a i} ⟨κ j h, Nat.pos_of_ne_zero h0⟩)))
    else none
  let v : (Option (Fin (Fintype.card {i // a i = 0}) ⊕ Fin (Fintype.card {i // 0 < a i}))) → Localization.AtPrime (((qp.map (algebraMap B A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}))).comap eqv) := fun o => o.elim 0 (Sum.elim
    (fun m => algebraMap (MvPolynomial (Fin (Fintype.card {i // 0 < a i})) (O ⧸ (Ideal.span (t '' {i | 0 < a i})))) (Localization.AtPrime (((qp.map (algebraMap B A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}))).comap eqv)) (MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (t '' {i | 0 < a i}))
      (t ((Fintype.equivFin {i // a i = 0}).symm m)))))
    (fun k => algebraMap (MvPolynomial (Fin (Fintype.card {i // 0 < a i})) (O ⧸ (Ideal.span (t '' {i | 0 < a i})))) (Localization.AtPrime (((qp.map (algebraMap B A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}))).comap eqv)) (MvPolynomial.X k)))
  let G : Finset (Option (Fin (Fintype.card {i // a i = 0}) ⊕ Fin (Fintype.card {i // 0 < a i}))) := ((Finset.univ : Finset (Fin (Fintype.card {i // a i = 0}))).disjSum
    (Finset.univ.filter fun k => MvPolynomial.X k ∈ (((qp.map (algebraMap B A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}))).comap eqv))).map Function.Embedding.some
  have hgj : ∀ j (hj : j ∈ F), g j = (if h0 : a (κ j hj) = 0 then
      some (Sum.inl (Fintype.equivFin {i // a i = 0} ⟨κ j hj, h0⟩))
      else some (Sum.inr (Fintype.equivFin {i // 0 < a i} ⟨κ j hj, Nat.pos_of_ne_zero h0⟩))) :=
    fun j hj => dif_pos hj
  have hgv : ∀ j ∈ F, Φ (v (g j)) = Ideal.Quotient.mk _ (algebraMap B (Localization.AtPrime qp) (z j)) ∧
      g j ∈ G := by
    intro j hj
    obtain ⟨hzq, hz0, hzp⟩ := hz j hj
    by_cases h0 : a (κ j hj) = 0
    · rw [hgj j hj, dif_pos h0]
      refine ⟨?_, Finset.mem_map_of_mem _ (Finset.inl_mem_disjSum.2 (Finset.mem_univ _))⟩
      change Φ (algebraMap _ _ (MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (t '' {i | 0 < a i}))
        (t ((Fintype.equivFin {i // a i = 0}).symm (Fintype.equivFin {i // a i = 0} ⟨κ j hj, h0⟩)))))) = _
      rw [Equiv.symm_apply_apply]
      exact hΦ _ _ ((hC _).trans (congrArg _ (hz0 h0).symm))
    · rw [hgj j hj, dif_neg h0]
      have hXe : eqv (MvPolynomial.X (Fintype.equivFin {i // 0 < a i} ⟨κ j hj, Nat.pos_of_ne_zero h0⟩)) =
          Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}) (algebraMap B A (z j)) :=
        (hX _ _).trans (congrArg _ (hzp _).symm)
      refine ⟨hΦ _ _ hXe, Finset.mem_map_of_mem _ (Finset.inr_mem_disjSum.2 (Finset.mem_filter.2
        ⟨Finset.mem_univ _, ?_⟩))⟩
      change eqv _ ∈ ((qp.map (algebraMap B A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT})))
      rw [hXe]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hzq)
  have hinj : ∀ j ∈ F, ∀ j' ∈ F, g j = g j' → j = j' := by
    intro j hj j' hj' h
    rw [hgj j hj, hgj j' hj'] at h
    apply hκ j hj j' hj'
    split_ifs at h <;> simp at h <;> exact h
  have hv : ∀ c : (Option (Fin (Fintype.card {i // a i = 0}) ⊕ Fin (Fintype.card {i // 0 < a i}))) → Localization.AtPrime (((qp.map (algebraMap B A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}))).comap eqv), ∑ k ∈ G, c k * v k ∈ maximalIdeal (Localization.AtPrime (((qp.map (algebraMap B A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}))).comap eqv)) ^ 2 →
      ∀ k ∈ G, c k ∈ maximalIdeal (Localization.AtPrime (((qp.map (algebraMap B A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}))).comap eqv)) := by
    intro c hc
    rw [Finset.sum_map, Finset.sum_disjSum] at hc
    obtain ⟨h1, h2⟩ := hind (fun m => c (some (Sum.inl m))) (fun k => c (some (Sum.inr k))) hc
    intro k hk
    obtain ⟨k', hk', rfl⟩ := Finset.mem_map.1 hk
    rcases k' with m | k'
    · exact h1 m
    · exact h2 k' (Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 hk')).2
  have hc : ∑ j ∈ F, Φ.symm (α j) * v (g j) ∈ maximalIdeal (Localization.AtPrime (((qp.map (algebraMap B A)).map (Ideal.Quotient.mk (Ideal.span {algebraMap B A xT}))).comap eqv)) ^ 2 := by
    have h1 : Φ.symm (∑ j ∈ F, α j * Ideal.Quotient.mk _ (algebraMap B (Localization.AtPrime qp) (z j))) =
        ∑ j ∈ F, Φ.symm (α j) * v (g j) := by
      change Φ.symm.toRingHom (∑ j ∈ F, _) = _
      rw [RingHom.map_finsetSum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [RingHom.map_mul]
      change Φ.symm (α j) * Φ.symm _ = _
      rw [← (hgv j hj).1, RingEquiv.symm_apply_apply]
    rw [← h1, ← hmQ, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hα
  have h := Ideal.mem_map_of_mem Φ (plusTLocal_indep_comp _ _ F G g (fun j hj => (hgv j hj).2) hinj v hv
    (fun j => Φ.symm (α j)) hc j₀ hj₀)
  rwa [RingEquiv.apply_symm_apply, hmQ'] at h

end PlusTLocalAbstract

end LargeCharacteristic

end

noncomputable section

universe u

open LaurentPolynomial IsLocalRing

namespace LargeCharacteristic

namespace AffineStage

namespace StageFiltration

variable {R : Type u} [CommRing R] {r : ℕ} {st : AffineStage R r} (D : st.StageFiltration)

theorem plusTLocal_tau_mem (qp : Ideal D.plus) [qp.IsPrime] {e : ℕ} (t : Fin e → st.algebra)
    (a : Fin e → ℕ)
    (hspan : Ideal.span (Set.range fun i =>
        algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) =
      maximalIdeal (Localization.AtPrime (qp.comap D.includeBase)))
    (hFF : ∀ i : ℤ, (D.FF i).map
        (algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase))) =
      Ideal.span {y | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * (a k : ℤ) ∧
        ∏ k, algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t k) ^ b k = y})
    (M j : ℕ) (hM : 1 ≤ M) (j' : Fin r)
    (h : D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j')) ∈ qp) :
    st.tauElem j' ∈ qp.comap D.includeBase := by
  by_contra hq
  have heps : D.eps j' = 0 := by
    by_contra hne
    apply hq
    have h1 : algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (st.tauElem j') ∈
        maximalIdeal (Localization.AtPrime (qp.comap D.includeBase)) := by
      have hmem := Ideal.mem_map_of_mem
        (algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase))) (D.tau_mem j')
      rw [hFF] at hmem
      refine (Ideal.span_le.2 ?_) hmem
      rintro y ⟨b, hb, rfl⟩
      have hex : ∃ k, b k ≠ 0 := by
        by_contra hall
        push Not at hall
        simp only [hall, Nat.cast_zero, zero_mul, Finset.sum_const_zero] at hb
        omega
      obtain ⟨k, hk⟩ := hex
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ ?_ _ (Nat.pos_of_ne_zero hk))
      rw [← hspan]
      exact Ideal.subset_span ⟨k, rfl⟩
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (Localization.AtPrime (qp.comap D.includeBase)) (qp.comap D.includeBase) _).1 h1
  have heq : D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j')) =
      D.includeBase (st.tauElem j') := by
    apply D.plusTLocal_psi0_injective
    rw [plusTLocal_psi0_tau, plusTLocal_psi0_includeBase, heps, Nat.cast_zero, neg_zero, T_zero,
      mul_one]
  rw [heq] at h
  exact hq h

set_option maxHeartbeats 1000000 in

theorem plusTLocal_comap_maximalIdeal (qp : Ideal D.plus) [qp.IsPrime] {e : ℕ} (t : Fin e → st.algebra)
    (a : Fin e → ℕ) (hFF : ∀ i : ℤ, (D.FF i).map
        (algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase))) =
      Ideal.span {y | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * (a k : ℤ) ∧
        ∏ k, algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t k) ^ b k = y}) :
    letI := (D.plusTLocal_psiA (qp.comap D.includeBase) t a hFF).toAlgebra
    (qp.map (algebraMap D.plus (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a))).comap (algebraMap (Localization.AtPrime (qp.comap D.includeBase)) (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a)) = maximalIdeal (Localization.AtPrime (qp.comap D.includeBase)) := by
  let _ := (D.plusTLocal_psiA (qp.comap D.includeBase) t a hFF).toAlgebra
  have hdisj : Disjoint (((qp.comap D.includeBase).primeCompl.map D.includeBase : Submonoid D.plus) :
      Set D.plus) (qp : Set D.plus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ h
    exact hs h
  have := D.plusTLocal_isLocalization (qp.comap D.includeBase) t a hFF
  have hPprime : (qp.map (algebraMap D.plus (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ _ qp ‹_› hdisj
  refine le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)) ?_
  intro x hx
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (qp.comap D.includeBase).primeCompl x
  have hb : D.includeBase b ∈ qp :=
    (IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime (qp.comap D.includeBase)) (qp.comap D.includeBase) b s).1 hx
  have h1 : algebraMap (Localization.AtPrime (qp.comap D.includeBase)) (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) (IsLocalization.mk' (Localization.AtPrime (qp.comap D.includeBase)) b s) *
      algebraMap (Localization.AtPrime (qp.comap D.includeBase)) (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) (algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) s) =
      algebraMap D.plus (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) (D.includeBase b) := by
    rw [← map_mul, IsLocalization.mk'_spec]
    exact (D.plusTLocal_psiA_includeBase (qp.comap D.includeBase) t a hFF b).symm
  have hprod := (congrArg (fun z => z ∈ qp.map (algebraMap D.plus (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a))) h1).mpr
    (Ideal.mem_map_of_mem (algebraMap D.plus (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a)) hb)
  refine Ideal.mem_comap.2 ((hPprime.mem_or_mem hprod).resolve_right fun hs => ?_)
  have hu : IsUnit (algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) s) := IsLocalization.map_units (Localization.AtPrime (qp.comap D.includeBase)) s
  exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem _ hs (hu.map (algebraMap (Localization.AtPrime (qp.comap D.includeBase)) (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a))))

set_option maxHeartbeats 2000000 in
open Classical in

theorem plusTLocal_main {k : Type*} [Field k] [Algebra k R] (M j : ℕ) (hM : 1 ≤ M)
    (qp : Ideal D.plus) [qp.IsPrime] (hT : D.plusT ∈ qp)
    (hreg : IsRegularLocalRing (Localization.AtPrime (qp.comap D.includeBase)))
    {e : ℕ} (t : Fin e → st.algebra) (a : Fin e → ℕ)
    (hspan : Ideal.span (Set.range fun i =>
        algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) =
      maximalIdeal (Localization.AtPrime (qp.comap D.includeBase)))
    (hdim : ringKrullDim (Localization.AtPrime (qp.comap D.includeBase)) = ((e : ℕ∞) : WithBot ℕ∞))
    (hFF : ∀ i : ℤ, (D.FF i).map
        (algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase))) =
      Ideal.span {y | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * (a k : ℤ) ∧
        ∏ k, algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t k) ^ b k = y})
    (ι : ∀ j', st.tauElem j' ∈ qp.comap D.includeBase → Fin e)
    (hι : ∀ j' (hj' : st.tauElem j' ∈ qp.comap D.includeBase),
      t (ι j' hj') = st.tauElem j' ∧ a (ι j' hj') = D.eps j')
    (hιinj : ∀ j₁ j₂ (h₁ : st.tauElem j₁ ∈ qp.comap D.includeBase)
      (h₂ : st.tauElem j₂ ∈ qp.comap D.includeBase), ι j₁ h₁ = ι j₂ h₂ → j₁ = j₂)
    (hPolyQuot : ∀ (O : Type u) [CommRing O] [Algebra k O] [IsRegularLocalRing O] {e : ℕ} (t : Fin e → O),
      Ideal.span (Set.range t) = maximalIdeal O → ringKrullDim O = ((e : ℕ∞) : WithBot ℕ∞) →
      ∀ (a : Fin e → ℕ), ∃ φ : MvPolynomial {i // 0 < a i} (O ⧸ Ideal.span (t '' {i | 0 < a i})) ≃+*
        (plusTLocal_adjoin t a ⧸ Ideal.span {(⟨LaurentPolynomial.T 1, plusTLocal_adjoin_T_mem t a⟩ :
          plusTLocal_adjoin t a)}),
        (∀ x : O, φ (MvPolynomial.C (Ideal.Quotient.mk _ x)) =
          Ideal.Quotient.mk _ (algebraMap O (plusTLocal_adjoin t a) x)) ∧
        ∀ i : {i // 0 < a i}, φ (MvPolynomial.X i) =
          Ideal.Quotient.mk _ (⟨_, plusTLocal_adjoin_gen_mem t a i⟩ : plusTLocal_adjoin t a))
    (hLocPoly : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {a : ℕ} (t : Fin a → A),
      Ideal.span (Set.range t) = maximalIdeal A → ((a : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim A →
      ∀ {s : ℕ} (Q : Ideal (MvPolynomial (Fin s) A)) [Q.IsPrime],
      Q.comap MvPolynomial.C = maximalIdeal A →
      IsRegularLocalRing (Localization.AtPrime Q) ∧
        ∀ (α : Fin a → Localization.AtPrime Q) (β : Fin s → Localization.AtPrime Q),
          ∑ i, α i * algebraMap (MvPolynomial (Fin s) A) (Localization.AtPrime Q) (MvPolynomial.C (t i)) +
              ∑ k ∈ Finset.univ.filter (fun k => MvPolynomial.X k ∈ Q),
                β k * algebraMap (MvPolynomial (Fin s) A) (Localization.AtPrime Q) (MvPolynomial.X k) ∈
            maximalIdeal (Localization.AtPrime Q) ^ 2 →
          (∀ i, α i ∈ maximalIdeal (Localization.AtPrime Q)) ∧
            ∀ k, MvPolynomial.X k ∈ Q → β k ∈ maximalIdeal (Localization.AtPrime Q)) :
    IsRegularLocalRing (Localization.AtPrime qp ⧸
        Ideal.span {algebraMap D.plus (Localization.AtPrime qp) D.plusT}) ∧
      ∀ α : Fin r → Localization.AtPrime qp ⧸
          Ideal.span {algebraMap D.plus (Localization.AtPrime qp) D.plusT},
        (∑ j' ∈ Finset.univ.filter
            (fun j' => D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j')) ∈ qp),
          α j' * Ideal.Quotient.mk _ (algebraMap D.plus (Localization.AtPrime qp)
            (D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j'))))) ∈
          ((maximalIdeal (Localization.AtPrime qp)).map
            (Ideal.Quotient.mk (Ideal.span {algebraMap D.plus (Localization.AtPrime qp) D.plusT}))) ^ 2 →
        ∀ j', D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j')) ∈ qp →
          α j' ∈ (maximalIdeal (Localization.AtPrime qp)).map
            (Ideal.Quotient.mk (Ideal.span {algebraMap D.plus (Localization.AtPrime qp) D.plusT})) := by
  have := hreg
  let _ : Algebra k (Localization.AtPrime (qp.comap D.includeBase)) :=
    ((algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase))).comp ((algebraMap R st.algebra).comp (algebraMap k R))).toAlgebra
  obtain ⟨φ, hφC, hφX⟩ := hPolyQuot (Localization.AtPrime (qp.comap D.includeBase)) (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) hspan hdim a
  let _ := (D.plusTLocal_psiA (qp.comap D.includeBase) t a hFF).toAlgebra
  have := D.plusTLocal_isLocalization (qp.comap D.includeBase) t a hFF
  have hdisj : Disjoint (((qp.comap D.includeBase).primeCompl.map D.includeBase : Submonoid D.plus) :
      Set D.plus) (qp : Set D.plus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ h
    exact hs h
  have hTalg : algebraMap D.plus (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) D.plusT = ⟨LaurentPolynomial.T 1, plusTLocal_adjoin_T_mem _ a⟩ :=
    D.plusTLocal_psiA_plusT (qp.comap D.includeBase) t a hFF
  have hTeq : Ideal.span {(⟨LaurentPolynomial.T 1, plusTLocal_adjoin_T_mem _ a⟩ : plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a)} = (Ideal.span {algebraMap D.plus (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) D.plusT}) :=
    (congrArg (fun z => Ideal.span ({z} : Set _)) hTalg).symm
  have hφC' : ∀ o : Localization.AtPrime (qp.comap D.includeBase), (φ.trans (Ideal.quotEquivOfEq hTeq)) (MvPolynomial.C (Ideal.Quotient.mk _ o)) =
      Ideal.Quotient.mk (Ideal.span {algebraMap D.plus (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) D.plusT}) (algebraMap (Localization.AtPrime (qp.comap D.includeBase)) (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) o) := fun o =>
    (RingEquiv.trans_apply _ _ _).trans
      ((congrArg (Ideal.quotEquivOfEq hTeq) (hφC o)).trans (Ideal.quotEquivOfEq_mk hTeq _))
  have hφX' : ∀ i : {i // 0 < a i}, (φ.trans (Ideal.quotEquivOfEq hTeq)) (MvPolynomial.X i) =
      Ideal.Quotient.mk (Ideal.span {algebraMap D.plus (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) D.plusT}) (⟨_, plusTLocal_adjoin_gen_mem _ a i⟩ : plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) := fun i =>
    (RingEquiv.trans_apply _ _ _).trans
      ((congrArg (Ideal.quotEquivOfEq hTeq) (hφX i)).trans (Ideal.quotEquivOfEq_mk hTeq _))
  have hAbloc : IsLocalRing (Localization.AtPrime (qp.comap D.includeBase) ⧸ Ideal.span ((fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) '' {i | 0 < a i})) := quotientParameters_isLocalRing _ hspan a
  have hOnoeth : IsNoetherianRing (Localization.AtPrime (qp.comap D.includeBase)) := hreg.toIsNoetherian
  have hAbnoeth : IsNoetherianRing (Localization.AtPrime (qp.comap D.includeBase) ⧸ Ideal.span ((fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) '' {i | 0 < a i})) := Ideal.Quotient.isNoetherianRing _
  obtain ⟨hregq, hind⟩ := plusTLocal_abstract qp ((qp.comap D.includeBase).primeCompl.map D.includeBase)
    hdisj (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) hspan a (A := plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) (D.plusTLocal_comap_maximalIdeal qp t a hFF) D.plusT hT
    (fun i => (⟨_, plusTLocal_adjoin_gen_mem _ a i⟩ : plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a)) (φ.trans (Ideal.quotEquivOfEq hTeq)) hφC' hφX'
    (fun Q _ hQ => hLocPoly (Localization.AtPrime (qp.comap D.includeBase) ⧸ Ideal.span ((fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) '' {i | 0 < a i})) _ (quotientParameters_span _ hspan a)
      (quotientParameters_dim _ hspan hdim a) Q hQ)
  refine ⟨hregq, fun α hα j₀ hj₀ => hind (Finset.univ.filter (fun j' => D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j')) ∈ qp))
    (fun j' => D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j')))
    (fun j' hj' => ι j' (D.plusTLocal_tau_mem qp t a hspan hFF M j hM j' (Finset.mem_filter.1 hj').2))
    (fun j₁ _ j₂ _ h => hιinj j₁ j₂ _ _ h) (fun j' hj' => ?_) α hα j₀
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₀⟩)⟩
  have hq' := D.plusTLocal_tau_mem qp t a hspan hFF M j hM j' (Finset.mem_filter.1 hj').2
  obtain ⟨hιt, hιa⟩ := hι j' hq'
  have hval : ((algebraMap D.plus (plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) (D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j'))) : plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) : LaurentPolynomial (Localization.AtPrime (qp.comap D.includeBase))) =
      LaurentPolynomial.C (algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t (ι j' hq'))) * T (-(a (ι j' hq') : ℤ)) := by
    change ((D.plusTLocal_psiA (qp.comap D.includeBase) t a hFF (D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j'))) : plusTLocal_adjoin (fun i => algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) a) :
      LaurentPolynomial (Localization.AtPrime (qp.comap D.includeBase))) = _
    rw [plusTLocal_psiA_tau, hιt, hιa]
  refine ⟨(Finset.mem_filter.1 hj').2, fun h0 => Subtype.ext ?_, fun hpos => Subtype.ext hval⟩
  rw [hval, h0, Nat.cast_zero, neg_zero, T_zero, mul_one, Subalgebra.coe_algebraMap, ← C_eq_algebraMap]

end StageFiltration

end AffineStage

end LargeCharacteristic

end
