import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Foundations.ValuationExtension
import LargeCharacteristic.CentreIdealFacts

noncomputable section

namespace LargeCharacteristic

open Polynomial

variable {E : Type*} [Field E]

abbrev RealValuation.integers (w : RealValuation E) : ValuationSubring E :=
  (AddValuation.toValuation w).valuationSubring

abbrev RealValuation.residueField (w : RealValuation E) : Type _ :=
  IsLocalRing.ResidueField w.integers

theorem RealValuation.mem_integers_iff (w : RealValuation E) (x : E) :
    x ∈ w.integers ↔ 0 ≤ w x := by
  rw [Valuation.mem_valuationSubring_iff, AddValuation.toValuation_apply]
  exact Iff.rfl

def IsAngularComponent (w : RealValuation E) (ac : Eˣ →* (w.residueField)ˣ) : Prop :=
  ∀ (u : Eˣ) (x : w.integers), (u : E) = x → w (x : E) = 0 →
    ((ac u : (w.residueField)ˣ) : w.residueField) = IsLocalRing.residue w.integers x

private theorem iF_wt_coe_of_ne (w : RealValuation E) {x : E} (hx : x ≠ 0) :
    ∃ r : ℝ, w x = (r : WithTop ℝ) := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff w).2 hx)
  exact ⟨r, hr.symm⟩

private theorem iF_ne_zero_of_coe (w : RealValuation E) {x : E} {r : ℝ}
    (h : w x = (r : WithTop ℝ)) : x ≠ 0 := by
  rintro rfl
  rw [AddValuation.map_zero] at h
  exact WithTop.top_ne_coe h

private theorem iF_le_add_coe {a r : ℝ} {c : WithTop ℝ} :
    ((a : ℝ) : WithTop ℝ) ≤ c + ((r : ℝ) : WithTop ℝ) ↔ ((a - r : ℝ) : WithTop ℝ) ≤ c := by
  induction c using WithTop.recTopCoe with
  | top => simp
  | coe c =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
    constructor <;> intro h <;> linarith

private theorem iF_levels {a b : ℝ} {c d : WithTop ℝ} (hc : ((a : ℝ) : WithTop ℝ) ≤ c)
    (hd : ((b : ℝ) : WithTop ℝ) ≤ d) (h : c + d = ((a + b : ℝ) : WithTop ℝ)) :
    c = (a : WithTop ℝ) ∧ d = (b : WithTop ℝ) := by
  induction c using WithTop.recTopCoe with
  | top => rw [WithTop.top_add] at h; exact absurd h WithTop.top_ne_coe
  | coe c =>
    induction d using WithTop.recTopCoe with
    | top => rw [WithTop.add_top] at h; exact absurd h WithTop.top_ne_coe
    | coe d =>
      rw [← WithTop.coe_add, WithTop.coe_inj] at h
      rw [WithTop.coe_le_coe] at hc hd
      constructor <;> (rw [WithTop.coe_inj]; linarith)

private theorem iF_sub_of_add_eq {r v : ℝ} {c : WithTop ℝ}
    (h : c + ((r : ℝ) : WithTop ℝ) = ((v : ℝ) : WithTop ℝ)) : c = ((v - r : ℝ) : WithTop ℝ) := by
  induction c using WithTop.recTopCoe with
  | top => simp at h
  | coe c =>
    rw [← WithTop.coe_add, WithTop.coe_inj] at h
    rw [WithTop.coe_inj]
    linarith

private theorem iF_eq_zero_of_add {c d : WithTop ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : c + d = 0) :
    c = 0 := by
  induction c using WithTop.recTopCoe with
  | top => simp at h
  | coe c =>
    induction d using WithTop.recTopCoe with
    | top => simp at h
    | coe d =>
      have h' : c + d = 0 := by exact_mod_cast h
      have hc' : 0 ≤ c := by exact_mod_cast hc
      have hd' : 0 ≤ d := by exact_mod_cast hd
      have : c = 0 := by linarith
      simp [this]

private theorem iF_mem_of_nonneg (w : RealValuation E) {x : E} (h : 0 ≤ w x) : x ∈ w.integers :=
  (RealValuation.mem_integers_iff w x).2 h

private theorem iF_eq_zero_of_unit (w : RealValuation E) (u : (w.integers)ˣ) :
    w ((u : w.integers) : E) = 0 := by
  have h1 := (RealValuation.mem_integers_iff w _).1 (u : w.integers).2
  have h2 := (RealValuation.mem_integers_iff w _).1 ((u⁻¹ : (w.integers)ˣ) : w.integers).2
  have hm : ((u : w.integers) : E) * (((u⁻¹ : (w.integers)ˣ) : w.integers) : E) = 1 := by
    exact congrArg (fun z : w.integers => (z : E)) (Units.mul_inv u)
  have h3 : w ((u : w.integers) : E) + w (((u⁻¹ : (w.integers)ˣ) : w.integers) : E) = 0 := by
    rw [← AddValuation.map_mul, hm, AddValuation.map_one]
  exact iF_eq_zero_of_add h1 h2 h3

private theorem iF_residue_eq_zero (w : RealValuation E) (x : w.integers) (hx : 0 < w (x : E)) :
    IsLocalRing.residue w.integers x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  rw [iF_eq_zero_of_unit w u] at hx
  exact lt_irrefl _ hx

private theorem iF_add_eq_self {a : ℝ} {c : WithTop ℝ}
    (h : c + ((a : ℝ) : WithTop ℝ) = ((a : ℝ) : WithTop ℝ)) : c = 0 := by
  have := iF_sub_of_add_eq h
  rw [sub_self, WithTop.coe_zero] at this
  exact this

private def iF_unitOf (w : RealValuation E) {x : E} (hx : w x = 0) : (w.integers)ˣ where
  val := ⟨x, iF_mem_of_nonneg w hx.ge⟩
  inv := ⟨x⁻¹, iF_mem_of_nonneg w (by rw [AddValuation.map_inv, hx, neg_zero])⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ (iF_ne_zero_of_coe w (r := 0) (by rw [hx, WithTop.coe_zero])))
  inv_val := Subtype.ext (inv_mul_cancel₀ (iF_ne_zero_of_coe w (r := 0) (by rw [hx, WithTop.coe_zero])))

theorem RealValuation.exists_isAngularComponent [IsAlgClosed E] (w : RealValuation E) :
    ∃ ac : Eˣ →* (w.residueField)ˣ, IsAngularComponent w ac := by
  classical
  have hroot : ∀ (u : (w.integers)ˣ) (n : ℕ), 0 < n → ∃ v : (w.integers)ˣ, v ^ n = u := by
    intro u n hn
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (((u : w.integers) : E)) hn
    have hu0 : w ((u : w.integers) : E) = 0 := iF_eq_zero_of_unit w u
    have huE : ((u : w.integers) : E) ≠ 0 := iF_ne_zero_of_coe w (r := 0) (by rw [hu0, WithTop.coe_zero])
    have hzne : z ≠ 0 := fun h0 => huE (by rw [← hz, h0, zero_pow hn.ne'])
    have hz0 : w z = 0 := by
      have h := congrArg w hz
      rw [AddValuation.map_pow, hu0] at h
      obtain ⟨r, hr⟩ := iF_wt_coe_of_ne w hzne
      rw [hr, ← WithTop.coe_nsmul, ← WithTop.coe_zero, WithTop.coe_inj, nsmul_eq_mul] at h
      rw [hr, ← WithTop.coe_zero, WithTop.coe_inj]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      exact (mul_eq_zero.1 h).resolve_left hn'
    refine ⟨iF_unitOf w hz0, Units.ext (Subtype.ext ?_)⟩
    rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow]
    exact hz
  have hdiv : ∀ {n : ℤ}, n ≠ 0 →
      Function.Surjective (fun a => n • a : Additive (w.integers)ˣ → Additive (w.integers)ˣ) := by
    intro n hn a
    obtain ⟨v, hv⟩ := hroot (Additive.toMul a) n.natAbs (Int.natAbs_pos.2 hn)
    rcases Int.natAbs_eq n with h | h
    · refine ⟨Additive.ofMul v, ?_⟩
      apply Additive.toMul.injective
      show Additive.toMul (n • Additive.ofMul v) = Additive.toMul a
      rw [toMul_zsmul, toMul_ofMul, h, zpow_natCast, hv]
    · refine ⟨Additive.ofMul v⁻¹, ?_⟩
      apply Additive.toMul.injective
      show Additive.toMul (n • Additive.ofMul v⁻¹) = Additive.toMul a
      rw [toMul_zsmul, toMul_ofMul, h, zpow_neg, zpow_natCast, inv_pow, inv_inv, hv]
  let _ : DivisibleBy (Additive (w.integers)ˣ) ℤ :=
    divisibleByOfSMulRightSurj (Additive (w.integers)ˣ) ℤ hdiv
  let f : Additive (w.integers)ˣ →+ Additive Eˣ :=
    MonoidHom.toAdditive (Units.map w.integers.subtype.toMonoidHom)
  have hf : Function.Injective f := by
    intro a b hab
    exact Units.map_injective (f := w.integers.subtype.toMonoidHom) Subtype.val_injective hab
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive (w.integers)ˣ)).extension_property_addMonoidHom
    f hf (AddMonoidHom.id _)
  refine ⟨{ toFun := fun u => Units.map (IsLocalRing.residue w.integers).toMonoidHom
              (Additive.toMul (h (Additive.ofMul u)))
            map_one' := ?_
            map_mul' := ?_ }, ?_⟩
  · rw [ofMul_one, map_zero, toMul_zero, map_one]
  · intro x y
    rw [ofMul_mul, map_add, toMul_add, map_mul]
  · intro u x hux hx0
    have hfu : f (Additive.ofMul (iF_unitOf w hx0)) = Additive.ofMul u := Units.ext hux.symm
    have hhu : h (Additive.ofMul u) = Additive.ofMul (iF_unitOf w hx0) := by
      rw [← hfu]
      exact DFunLike.congr_fun hh (Additive.ofMul (iF_unitOf w hx0))
    show ((Units.map (IsLocalRing.residue w.integers).toMonoidHom
      (Additive.toMul (h (Additive.ofMul u))) : (w.residueField)ˣ) : w.residueField) = _
    rw [hhu, toMul_ofMul, Units.coe_map]
    rfl

open scoped Classical in

def initialForm (w : RealValuation E) (ac : Eˣ →* (w.residueField)ˣ) (x : E) :
    AddMonoidAlgebra w.residueField ℝ :=
  if h : x = 0 then 0
  else AddMonoidAlgebra.single (WithTop.untopD (0 : ℝ) (w x)) ((ac (Units.mk0 x h) : (w.residueField)ˣ) :
    w.residueField)

open scoped Classical in

def initialFormAt (w : RealValuation E) (ac : Eˣ →* (w.residueField)ˣ) (a : ℝ) (x : E) :
    AddMonoidAlgebra w.residueField ℝ :=
  if w x = ((a : ℝ) : WithTop ℝ) then initialForm w ac x else 0

def initialPoly (w : RealValuation E) (ac : Eˣ →* (w.residueField)ˣ) (t : ℝ) (W : E[X]) :
    (AddMonoidAlgebra w.residueField ℝ)[X] :=
  ∑ i ∈ Finset.range (W.natDegree + 1), Polynomial.monomial i
    (initialFormAt w ac (WithTop.untopD (0 : ℝ) (gaussValue w t W) - (i : ℝ) * t) (W.coeff i))

theorem initialForm_noZeroDivisors (κ : Type*) [Field κ] : NoZeroDivisors (AddMonoidAlgebra κ ℝ) := by
  infer_instance

variable (w : RealValuation E) (ac : Eˣ →* (w.residueField)ˣ)

private theorem iF_eq_single {x : E} {r : ℝ} (hr : w x = (r : WithTop ℝ)) :
    initialForm w ac x = AddMonoidAlgebra.single r
      ((ac (Units.mk0 x (iF_ne_zero_of_coe w hr)) : (w.residueField)ˣ) : w.residueField) := by
  rw [initialForm, dif_neg (iF_ne_zero_of_coe w hr)]
  simp only [hr, WithTop.untopD_coe]

private theorem iF_zero : initialForm w ac 0 = 0 := by
  rw [initialForm, dif_pos rfl]

private theorem iF_at_zero (a : ℝ) : initialFormAt w ac a 0 = 0 := by
  unfold initialFormAt
  split_ifs <;> simp [iF_zero]

theorem initialForm_mul (x y : E) :
    initialForm w ac (x * y) = initialForm w ac x * initialForm w ac y := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_mul, iF_zero, zero_mul]
  by_cases hy : y = 0
  · subst hy
    rw [mul_zero, iF_zero, mul_zero]
  obtain ⟨r, hr⟩ := iF_wt_coe_of_ne w hx
  obtain ⟨s, hs⟩ := iF_wt_coe_of_ne w hy
  have hrs : w (x * y) = ((r + s : ℝ) : WithTop ℝ) := by
    rw [AddValuation.map_mul, hr, hs, WithTop.coe_add]
  rw [iF_eq_single w ac hrs, iF_eq_single w ac hr, iF_eq_single w ac hs,
    AddMonoidAlgebra.single_mul_single]
  congr 1
  have hu : Units.mk0 (x * y) (iF_ne_zero_of_coe w hrs) =
      Units.mk0 x (iF_ne_zero_of_coe w hr) * Units.mk0 y (iF_ne_zero_of_coe w hs) := Units.ext rfl
  rw [hu, map_mul, Units.val_mul]

theorem initialForm_ne_zero {x : E} (hx : x ≠ 0) : initialForm w ac x ≠ 0 := by
  obtain ⟨r, hr⟩ := iF_wt_coe_of_ne w hx
  rw [iF_eq_single w ac hr, Ne, AddMonoidAlgebra.single_eq_zero]
  exact Units.ne_zero _

private theorem iF_of_val_zero (hac : IsAngularComponent w ac) {x : E} (hx : w x = 0) :
    initialForm w ac x = AddMonoidAlgebra.single 0
      (IsLocalRing.residue w.integers ⟨x, iF_mem_of_nonneg w hx.ge⟩) := by
  have hx' : w x = ((0 : ℝ) : WithTop ℝ) := by rw [hx, WithTop.coe_zero]
  rw [iF_eq_single w ac hx']
  congr 1
  exact hac _ _ rfl hx

private theorem iF_at_eq (hac : IsAngularComponent w ac) {a : ℝ} {z : E}
    (hz : w z = (a : WithTop ℝ)) {x : E} (q : w.integers) (hq : (q : E) * z = x) :
    initialFormAt w ac a x = AddMonoidAlgebra.single a
      (IsLocalRing.residue w.integers q *
        ((ac (Units.mk0 z (iF_ne_zero_of_coe w hz)) : (w.residueField)ˣ) : w.residueField)) := by
  have hz0 := iF_ne_zero_of_coe w hz
  have hval : w x = w (q : E) + (a : WithTop ℝ) := by rw [← hq, AddValuation.map_mul, hz]
  have hq0 : 0 ≤ w (q : E) := (RealValuation.mem_integers_iff w _).1 q.2
  by_cases h : w (q : E) = 0
  · have hxa : w x = (a : WithTop ℝ) := by rw [hval, h, zero_add]
    have hqne : (q : E) ≠ 0 := iF_ne_zero_of_coe w (r := 0) (by rw [h, WithTop.coe_zero])
    rw [initialFormAt, if_pos hxa, iF_eq_single w ac hxa]
    congr 1
    have hu : Units.mk0 x (iF_ne_zero_of_coe w hxa) = Units.mk0 (q : E) hqne * Units.mk0 z hz0 :=
      Units.ext hq.symm
    rw [hu, map_mul, Units.val_mul, hac _ q rfl h]
  · have hpos : 0 < w (q : E) := lt_of_le_of_ne hq0 (Ne.symm h)
    have hxa : w x ≠ (a : WithTop ℝ) := by
      rw [hval]
      intro h'
      exact h (iF_add_eq_self h')
    rw [initialFormAt, if_neg hxa, iF_residue_eq_zero w q hpos, zero_mul]
    simp

private theorem iF_exists_quot {a : ℝ} {z : E} (hz : w z = (a : WithTop ℝ)) {x : E}
    (hx : ((a : ℝ) : WithTop ℝ) ≤ w x) : ∃ q : w.integers, (q : E) * z = x := by
  have hz0 := iF_ne_zero_of_coe w hz
  have hval : w (x / z) + (a : WithTop ℝ) = w x := by
    rw [← hz, ← AddValuation.map_mul, div_mul_cancel₀ x hz0]
  have h0 : 0 ≤ w (x / z) := by
    have h := hx
    rw [← hval, iF_le_add_coe, sub_self, WithTop.coe_zero] at h
    exact h
  exact ⟨⟨x / z, iF_mem_of_nonneg w h0⟩, div_mul_cancel₀ x hz0⟩

theorem initialFormAt_add (hac : IsAngularComponent w ac) {a : ℝ} {x y : E}
    (hx : ((a : ℝ) : WithTop ℝ) ≤ w x) (hy : ((a : ℝ) : WithTop ℝ) ≤ w y) :
    initialFormAt w ac a (x + y) = initialFormAt w ac a x + initialFormAt w ac a y := by
  by_cases hz : ∃ z : E, w z = (a : WithTop ℝ)
  · obtain ⟨z, hz⟩ := hz
    have hxy : ((a : ℝ) : WithTop ℝ) ≤ w (x + y) := AddValuation.map_le_add w hx hy
    obtain ⟨p, hp⟩ := iF_exists_quot w hz hx
    obtain ⟨q, hq⟩ := iF_exists_quot w hz hy
    have hpq : ((p + q : w.integers) : E) * z = x + y := by
      show ((p : E) + (q : E)) * z = x + y
      rw [add_mul, hp, hq]
    rw [iF_at_eq w ac hac hz p hp, iF_at_eq w ac hac hz q hq, iF_at_eq w ac hac hz (p + q) hpq,
      map_add, add_mul, AddMonoidAlgebra.single_add]
  · push Not at hz
    have h0 : ∀ u : E, initialFormAt w ac a u = 0 := fun u => by
      rw [initialFormAt, if_neg (hz u)]
    rw [h0, h0, h0, add_zero]

theorem initialFormAt_mul {a b : ℝ} {x y : E} (hx : ((a : ℝ) : WithTop ℝ) ≤ w x)
    (hy : ((b : ℝ) : WithTop ℝ) ≤ w y) :
    initialFormAt w ac a x * initialFormAt w ac b y = initialFormAt w ac (a + b) (x * y) := by
  unfold initialFormAt
  rw [AddValuation.map_mul]
  by_cases hab : w x + w y = ((a + b : ℝ) : WithTop ℝ)
  · obtain ⟨h1, h2⟩ := iF_levels hx hy hab
    rw [if_pos h1, if_pos h2, if_pos hab, initialForm_mul]
  · rw [if_neg hab]
    by_cases h1 : w x = (a : WithTop ℝ)
    · have h2 : w y ≠ (b : WithTop ℝ) := fun h2 => hab (by rw [h1, h2, WithTop.coe_add])
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private theorem iF_one : initialForm w ac 1 = 1 := by
  have h1 : w (1 : E) = ((0 : ℝ) : WithTop ℝ) := by rw [AddValuation.map_one, WithTop.coe_zero]
  rw [iF_eq_single w ac h1]
  have hu : Units.mk0 (1 : E) (iF_ne_zero_of_coe w h1) = 1 := Units.ext rfl
  rw [hu, map_one, Units.val_one]
  rfl

private theorem iF_pow (x : E) (n : ℕ) : initialForm w ac (x ^ n) = initialForm w ac x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, iF_one]
  | succ n ih => rw [pow_succ, pow_succ, initialForm_mul, ih]

private theorem iF_neg (hac : IsAngularComponent w ac) (x : E) :
    initialForm w ac (-x) = -initialForm w ac x := by
  have h1 : w (-1 : E) = 0 := by rw [AddValuation.map_neg, AddValuation.map_one]
  have hm : initialForm w ac (-1) = -1 := by
    rw [iF_of_val_zero w ac hac h1]
    show AddMonoidAlgebra.single 0 (IsLocalRing.residue w.integers (-1)) = -1
    rw [map_neg, map_one]
    simp [AddMonoidAlgebra.one_def]
  rw [neg_eq_neg_one_mul, initialForm_mul, hm, neg_one_mul]

private theorem iF_at_sum (hac : IsAngularComponent w ac) {a : ℝ} {ι : Type*} (s : Finset ι)
    (f : ι → E) (hf : ∀ i ∈ s, ((a : ℝ) : WithTop ℝ) ≤ w (f i)) :
    initialFormAt w ac a (∑ i ∈ s, f i) = ∑ i ∈ s, initialFormAt w ac a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iF_at_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      initialFormAt_add w ac hac (hf j (Finset.mem_insert_self j s))
        (AddValuation.map_le_sum w fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private def iP_at (a t : ℝ) (W : E[X]) : (AddMonoidAlgebra w.residueField ℝ)[X] :=
  ∑ i ∈ Finset.range (W.natDegree + 1), Polynomial.monomial i
    (initialFormAt w ac (a - (i : ℝ) * t) (W.coeff i))

private theorem iP_at_coeff (a t : ℝ) (W : E[X]) (k : ℕ) :
    (iP_at w ac a t W).coeff k = initialFormAt w ac (a - (k : ℝ) * t) (W.coeff k) := by
  rw [iP_at, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), iF_at_zero]

private theorem iP_at_zero (a t : ℝ) : iP_at w ac a t (0 : E[X]) = 0 :=
  Polynomial.ext fun k => by rw [iP_at_coeff, Polynomial.coeff_zero, iF_at_zero, Polynomial.coeff_zero]

private theorem iP_gauss_le (t : ℝ) (W : E[X]) (i : ℕ) :
    gaussValue w t W ≤ w (W.coeff i) + (((i : ℝ) * t : ℝ) : WithTop ℝ) := by
  by_cases hi : i ≤ W.natDegree
  · unfold gaussValue
    apply Finset.inf_le
    exact Finset.mem_range.2 (by omega)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), AddValuation.map_zero, WithTop.top_add]
    exact le_top

private theorem iP_le_gauss {t : ℝ} {W : E[X]} {c : WithTop ℝ}
    (h : ∀ i, c ≤ w (W.coeff i) + (((i : ℝ) * t : ℝ) : WithTop ℝ)) : c ≤ gaussValue w t W := by
  unfold gaussValue
  exact Finset.le_inf fun i _ => h i

private theorem iP_level {a t : ℝ} {W : E[X]} (ha : ((a : ℝ) : WithTop ℝ) ≤ gaussValue w t W)
    (i : ℕ) : ((a - (i : ℝ) * t : ℝ) : WithTop ℝ) ≤ w (W.coeff i) :=
  iF_le_add_coe.1 (ha.trans (iP_gauss_le w t W i))

private theorem iP_gauss_zero (t : ℝ) : gaussValue w t (0 : E[X]) = ⊤ :=
  top_unique (iP_le_gauss w fun i => by
    rw [Polynomial.coeff_zero, AddValuation.map_zero, WithTop.top_add])

private theorem iP_gauss_attained (t : ℝ) {W : E[X]} (hW : W ≠ 0) :
    ∃ (v : ℝ) (i : ℕ), gaussValue w t W = (v : WithTop ℝ) ∧
      w (W.coeff i) = ((v - (i : ℝ) * t : ℝ) : WithTop ℝ) := by
  have hlc : W.coeff W.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hW
  have hfin : gaussValue w t W ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (iP_gauss_le w t W W.natDegree)
    obtain ⟨r, hr⟩ := iF_wt_coe_of_ne w hlc
    rw [hr, ← WithTop.coe_add]
    exact WithTop.coe_ne_top
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 hfin
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf (Finset.range (W.natDegree + 1))
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ fun i : ℕ => w (W.coeff i) + (((i : ℝ) * t : ℝ) : WithTop ℝ)
  refine ⟨v, i, hv.symm, ?_⟩
  have hi' : w (W.coeff i) + (((i : ℝ) * t : ℝ) : WithTop ℝ) = (v : WithTop ℝ) := by
    rw [hv]
    exact hi.symm
  exact iF_sub_of_add_eq hi'

private theorem iP_mul_level {a a' t : ℝ} {W W' : E[X]}
    (ha : ((a : ℝ) : WithTop ℝ) ≤ gaussValue w t W) (ha' : ((a' : ℝ) : WithTop ℝ) ≤ gaussValue w t W')
    (k : ℕ) : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      (((a + a') - (k : ℝ) * t : ℝ) : WithTop ℝ) ≤ w (W.coeff p.1 * W'.coeff p.2) := by
  intro p hp
  have hk := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [AddValuation.map_mul]
  calc (((a + a') - (k : ℝ) * t : ℝ) : WithTop ℝ)
        = ((a - (p.1 : ℝ) * t : ℝ) : WithTop ℝ) + ((a' - (p.2 : ℝ) * t : ℝ) : WithTop ℝ) := by
          rw [← WithTop.coe_add, ← hk]
          congr 1
          push_cast
          ring
    _ ≤ _ := add_le_add (iP_level w ha p.1) (iP_level w ha' p.2)

private theorem iP_at_mul (hac : IsAngularComponent w ac) {a a' t : ℝ} {W W' : E[X]}
    (ha : ((a : ℝ) : WithTop ℝ) ≤ gaussValue w t W) (ha' : ((a' : ℝ) : WithTop ℝ) ≤ gaussValue w t W') :
    iP_at w ac (a + a') t (W * W') = iP_at w ac a t W * iP_at w ac a' t W' := by
  refine Polynomial.ext fun k => ?_
  rw [iP_at_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul,
    iF_at_sum w ac hac _ _ (iP_mul_level w ha ha' k)]
  apply Finset.sum_congr rfl
  intro p hp
  have hk := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [iP_at_coeff, iP_at_coeff, initialFormAt_mul w ac (iP_level w ha p.1) (iP_level w ha' p.2)]
  congr 1
  rw [← hk]
  push_cast
  ring

private theorem iP_at_ne_zero (t : ℝ) {W : E[X]} (hW : W ≠ 0) {v : ℝ}
    (hv : gaussValue w t W = (v : WithTop ℝ)) : iP_at w ac v t W ≠ 0 := by
  obtain ⟨v', i, hv', hi⟩ := iP_gauss_attained w t hW
  rw [hv] at hv'
  have hvv : v = v' := WithTop.coe_inj.1 hv'
  subst hvv
  intro h0
  have h := congrArg (fun P => Polynomial.coeff P i) h0
  simp only [iP_at_coeff, Polynomial.coeff_zero] at h
  rw [initialFormAt, if_pos hi] at h
  exact initialForm_ne_zero w ac (iF_ne_zero_of_coe w hi) h

private theorem iP_gauss_mul (hac : IsAngularComponent w ac) (t : ℝ) (W W' : E[X]) :
    gaussValue w t (W * W') = gaussValue w t W + gaussValue w t W' := by
  by_cases hW : W = 0
  · rw [hW, zero_mul, iP_gauss_zero, WithTop.top_add]
  by_cases hW' : W' = 0
  · rw [hW', mul_zero, iP_gauss_zero, WithTop.add_top]
  obtain ⟨v, -, hv, -⟩ := iP_gauss_attained w t hW
  obtain ⟨v', -, hv', -⟩ := iP_gauss_attained w t hW'
  rw [hv, hv', ← WithTop.coe_add]
  have hge : ((v + v' : ℝ) : WithTop ℝ) ≤ gaussValue w t (W * W') := by
    apply iP_le_gauss
    intro k
    rw [iF_le_add_coe, Polynomial.coeff_mul]
    exact AddValuation.map_le_sum w (iP_mul_level w hv.ge hv'.ge k)
  refine le_antisymm ?_ hge
  have hne : iP_at w ac (v + v') t (W * W') ≠ 0 := by
    have := initialForm_noZeroDivisors w.residueField
    rw [iP_at_mul w ac hac hv.ge hv'.ge]
    exact mul_ne_zero (iP_at_ne_zero w ac t hW hv) (iP_at_ne_zero w ac t hW' hv')
  obtain ⟨k, hk⟩ : ∃ k, (iP_at w ac (v + v') t (W * W')).coeff k ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Polynomial.ext fun k => by rw [h k, Polynomial.coeff_zero])
  rw [iP_at_coeff] at hk
  have hwk : w ((W * W').coeff k) = (((v + v') - (k : ℝ) * t : ℝ) : WithTop ℝ) := by
    by_contra h
    exact hk (by rw [initialFormAt, if_neg h])
  calc gaussValue w t (W * W') ≤ w ((W * W').coeff k) + (((k : ℝ) * t : ℝ) : WithTop ℝ) :=
        iP_gauss_le w t _ k
    _ = _ := by
        rw [hwk, ← WithTop.coe_add]
        congr 1
        ring

private theorem iP_XC0 {R : Type*} [CommRing R] (c : R) : (X - C c).coeff 0 = -c := by
  simp

private theorem iP_XC1 {R : Type*} [CommRing R] (c : R) : (X - C c).coeff 1 = 1 := by
  simp

private theorem iP_XC2 {R : Type*} [CommRing R] (c : R) (k : ℕ) : (X - C c).coeff (k + 2) = 0 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_of_ne_one (by omega), Polynomial.coeff_C, if_neg (by omega),
    sub_zero]

private theorem iP_gauss_XC (t : ℝ) (θ : E) :
    gaussValue w t (X - C θ) = min (w θ) ((t : ℝ) : WithTop ℝ) := by
  apply le_antisymm
  · apply le_min
    · have h := iP_gauss_le w t (X - C θ) 0
      rwa [iP_XC0, AddValuation.map_neg, Nat.cast_zero, zero_mul, WithTop.coe_zero, add_zero] at h
    · have h := iP_gauss_le w t (X - C θ) 1
      rwa [iP_XC1, AddValuation.map_one, Nat.cast_one, one_mul, zero_add] at h
  · apply iP_le_gauss
    intro k
    match k with
    | 0 =>
      rw [iP_XC0, AddValuation.map_neg, Nat.cast_zero, zero_mul, WithTop.coe_zero, add_zero]
      exact min_le_left _ _
    | 1 =>
      rw [iP_XC1, AddValuation.map_one, Nat.cast_one, one_mul, zero_add]
      exact min_le_right _ _
    | k + 2 =>
      rw [iP_XC2, AddValuation.map_zero, WithTop.top_add]
      exact le_top

theorem initialPoly_mul (hac : IsAngularComponent w ac) (t : ℝ) (W W' : E[X]) :
    initialPoly w ac t (W * W') = initialPoly w ac t W * initialPoly w ac t W' := by
  have hP : ∀ U : E[X], initialPoly w ac t U =
      iP_at w ac (WithTop.untopD (0 : ℝ) (gaussValue w t U)) t U := fun U => rfl
  by_cases hW : W = 0
  · subst hW
    rw [zero_mul, hP, iP_at_zero, zero_mul]
  by_cases hW' : W' = 0
  · subst hW'
    rw [mul_zero, hP (0 : E[X]), iP_at_zero, mul_zero]
  obtain ⟨v, -, hv, -⟩ := iP_gauss_attained w t hW
  obtain ⟨v', -, hv', -⟩ := iP_gauss_attained w t hW'
  have hvv : gaussValue w t (W * W') = ((v + v' : ℝ) : WithTop ℝ) := by
    rw [iP_gauss_mul w ac hac, hv, hv', WithTop.coe_add]
  rw [hP, hP W, hP W', hvv, hv, hv', WithTop.untopD_coe, WithTop.untopD_coe, WithTop.untopD_coe]
  exact iP_at_mul w ac hac hv.ge hv'.ge

theorem initialPoly_X_sub_C_of_eq (hac : IsAngularComponent w ac) {t : ℝ} {θ : E} (h : w θ = ((t : ℝ) : WithTop ℝ)) :
    initialPoly w ac t (X - C θ) = X - C (initialForm w ac θ) := by
  have hV : WithTop.untopD (0 : ℝ) (gaussValue w t (X - C θ)) = t := by
    rw [iP_gauss_XC, h, min_self, WithTop.untopD_coe]
  show iP_at w ac _ t _ = _
  rw [hV]
  refine Polynomial.ext fun k => ?_
  rw [iP_at_coeff]
  match k with
  | 0 =>
    rw [iP_XC0, iP_XC0, Nat.cast_zero, zero_mul, sub_zero, initialFormAt,
      if_pos (by rw [AddValuation.map_neg, h]), iF_neg w ac hac]
  | 1 =>
    rw [iP_XC1, iP_XC1, Nat.cast_one, one_mul, sub_self, initialFormAt,
      if_pos (by rw [AddValuation.map_one, WithTop.coe_zero]), iF_one]
  | k + 2 =>
    rw [iP_XC2, iP_XC2, iF_at_zero]

theorem initialPoly_X_sub_C_of_gt {t : ℝ} {θ : E} (h : ((t : ℝ) : WithTop ℝ) < w θ) :
    initialPoly w ac t (X - C θ) = X := by
  have hV : WithTop.untopD (0 : ℝ) (gaussValue w t (X - C θ)) = t := by
    rw [iP_gauss_XC, min_eq_right h.le, WithTop.untopD_coe]
  show iP_at w ac _ t _ = _
  rw [hV]
  refine Polynomial.ext fun k => ?_
  rw [iP_at_coeff]
  match k with
  | 0 =>
    rw [iP_XC0, Polynomial.coeff_X_zero, Nat.cast_zero, zero_mul, sub_zero, initialFormAt,
      if_neg (by rw [AddValuation.map_neg]; exact h.ne')]
  | 1 =>
    rw [iP_XC1, Polynomial.coeff_X_one, Nat.cast_one, one_mul, sub_self, initialFormAt,
      if_pos (by rw [AddValuation.map_one, WithTop.coe_zero]), iF_one]
  | k + 2 =>
    rw [iP_XC2, Polynomial.coeff_X_of_ne_one (by omega), iF_at_zero]

theorem initialPoly_X_sub_C_of_lt (hac : IsAngularComponent w ac) {t : ℝ} {θ : E} (h : w θ < ((t : ℝ) : WithTop ℝ)) :
    initialPoly w ac t (X - C θ) = -C (initialForm w ac θ) := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
  have hst : s < t := by rw [← hs] at h; exact_mod_cast h
  have hV : WithTop.untopD (0 : ℝ) (gaussValue w t (X - C θ)) = s := by
    rw [iP_gauss_XC, min_eq_left h.le, ← hs, WithTop.untopD_coe]
  show iP_at w ac _ t _ = _
  rw [hV]
  refine Polynomial.ext fun k => ?_
  rw [iP_at_coeff]
  match k with
  | 0 =>
    rw [iP_XC0, Polynomial.coeff_neg, Polynomial.coeff_C_zero, Nat.cast_zero, zero_mul, sub_zero,
      initialFormAt, if_pos (by rw [AddValuation.map_neg, hs]), iF_neg w ac hac]
  | 1 =>
    rw [iP_XC1, Polynomial.coeff_neg, Polynomial.coeff_C, if_neg one_ne_zero, neg_zero,
      Nat.cast_one, one_mul, initialFormAt, if_neg]
    rw [AddValuation.map_one, ← WithTop.coe_zero, WithTop.coe_inj]
    intro h'
    linarith
  | k + 2 =>
    rw [iP_XC2, Polynomial.coeff_neg, Polynomial.coeff_C, if_neg (by omega), neg_zero, iF_at_zero]

theorem initialFormAt_eval (hac : IsAngularComponent w ac) {t a : ℝ} {θ' : E}
    (hθ : w θ' = ((t : ℝ) : WithTop ℝ)) (W : E[X]) (ha : ((a : ℝ) : WithTop ℝ) ≤ gaussValue w t W) :
    initialFormAt w ac a (W.eval θ') =
      (∑ i ∈ Finset.range (W.natDegree + 1),
        Polynomial.monomial i (initialFormAt w ac (a - (i : ℝ) * t) (W.coeff i))).eval
          (initialForm w ac θ') := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_finsetSum]
  have hb : ∀ i ∈ Finset.range (W.natDegree + 1),
      ((a : ℝ) : WithTop ℝ) ≤ w (W.coeff i * θ' ^ i) := by
    intro i _
    have h1 := iP_level w ha i
    have h2 : w (θ' ^ i) = (((i : ℝ) * t : ℝ) : WithTop ℝ) := by
      rw [AddValuation.map_pow, hθ, ← WithTop.coe_nsmul, nsmul_eq_mul]
    rw [AddValuation.map_mul, h2, iF_le_add_coe]
    exact h1
  rw [iF_at_sum w ac hac _ _ hb]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : w (θ' ^ i) = (((i : ℝ) * t : ℝ) : WithTop ℝ) := by
    rw [AddValuation.map_pow, hθ, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hm := initialFormAt_mul w ac (iP_level w ha i) h2.ge
  rw [sub_add_cancel] at hm
  rw [Polynomial.eval_monomial, ← hm]
  congr 1
  rw [initialFormAt, if_pos h2, iF_pow]

section PowerSeries

variable {σ k : Type*} [Fintype σ] [Field k]

private theorem iS_mem_std {ω : σ → ℝ} (hω' : ∀ s, 0 ≤ ω s) (a : ℝ) (g : MvPowerSeries σ k) :
    g ∈ (Centre.standard (k := k) ω hω').ideal a ↔
      ∀ b, MvPowerSeries.coeff b g ≠ 0 → a ≤ exponentWeight ω b :=
  (Centre.standard (k := k) ω hω').mem_ideal_iff (φ := AlgEquiv.refl) (fun _ => rfl) a g

private theorem iS_weight_nonneg {ω : σ → ℝ} (hω : ∀ s, 0 < ω s) (b : σ →₀ ℕ) :
    0 ≤ exponentWeight ω b :=
  Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (hω s).le

private theorem iS_weight_eq (ω : σ → ℝ) (b : σ →₀ ℕ) :
    Finsupp.weight ω b = exponentWeight ω b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype b (fun i c => c • ω i) (fun i => zero_smul ℕ (ω i))]
  simp only [exponentWeight, nsmul_eq_mul]

private theorem iS_gap {ω : σ → ℝ} (hω : ∀ s, 0 < ω s) (a : ℝ) :
    ∃ a', a < a' ∧ ∀ b : σ →₀ ℕ, a < exponentWeight ω b → a' ≤ exponentWeight ω b := by
  classical
  have hfin : {b : σ →₀ ℕ | exponentWeight ω b ≤ a + 1}.Finite := by
    let B : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => ⌈(a + 1) / ω s⌉₊
    refine (Set.finite_Iic B).subset fun b hb => ?_
    rw [Set.mem_Iic, Finsupp.le_def]
    intro s
    have h1 : (b s : ℝ) * ω s ≤ exponentWeight ω b :=
      Finset.single_le_sum (f := fun s => (b s : ℝ) * ω s)
        (fun s _ => mul_nonneg (Nat.cast_nonneg _) (hω s).le) (Finset.mem_univ s)
    have h2 : (b s : ℝ) ≤ (a + 1) / ω s := by
      rw [le_div_iff₀ (hω s)]
      exact h1.trans hb
    have h3 : b s ≤ ⌈(a + 1) / ω s⌉₊ := by exact_mod_cast h2.trans (Nat.le_ceil _)
    simpa [B] using h3
  let T : Finset ℝ := insert (a + 1)
    ((hfin.toFinset.filter fun b => a < exponentWeight ω b).image (exponentWeight ω))
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  refine ⟨T.min' hT, ?_, ?_⟩
  · rcases Finset.mem_insert.1 (Finset.min'_mem T hT) with h | h
    · rw [h]
      linarith
    · obtain ⟨b, hb, hbx⟩ := Finset.mem_image.1 h
      rw [← hbx]
      exact (Finset.mem_filter.1 hb).2
  · intro b hb
    by_cases hb1 : exponentWeight ω b ≤ a + 1
    · apply Finset.min'_le
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hb1, hb⟩, rfl⟩
    · exact (Finset.min'_le T (a + 1) (Finset.mem_insert_self _ _)).trans (not_le.1 hb1).le

private theorem iS_ge {ω : σ → ℝ} (hω : ∀ s, 0 < ω s) (φ : MvPowerSeries σ k →+* E)
    (hφ : ∀ (g : MvPowerSeries σ k) (a : ℝ), ((a : WithTop ℝ) ≤ w (φ g) ↔
      g ∈ (Centre.standard ω fun s => (hω s).le).ideal a))
    {g : MvPowerSeries σ k} {a : ℝ}
    (h : ∀ b, MvPowerSeries.coeff b g ≠ 0 → a ≤ exponentWeight ω b) :
    ((a : ℝ) : WithTop ℝ) ≤ w (φ g) :=
  (hφ g a).2 ((iS_mem_std _ a g).2 h)

private theorem iS_le {ω : σ → ℝ} (hω : ∀ s, 0 < ω s) (φ : MvPowerSeries σ k →+* E)
    (hφ : ∀ (g : MvPowerSeries σ k) (a : ℝ), ((a : WithTop ℝ) ≤ w (φ g) ↔
      g ∈ (Centre.standard ω fun s => (hω s).le).ideal a))
    {g : MvPowerSeries σ k} {b : σ →₀ ℕ} (hb : MvPowerSeries.coeff b g ≠ 0) :
    w (φ g) ≤ ((exponentWeight ω b : ℝ) : WithTop ℝ) := by
  by_contra h
  rw [not_le] at h
  obtain ⟨a', ha', ha'w⟩ : ∃ a' : ℝ, exponentWeight ω b < a' ∧ ((a' : ℝ) : WithTop ℝ) ≤ w (φ g) := by
    cases hv : w (φ g) with
    | top => exact ⟨exponentWeight ω b + 1, by linarith, le_top⟩
    | coe r =>
      rw [hv] at h
      exact ⟨r, by exact_mod_cast h, le_rfl⟩
  have := (iS_mem_std _ a' g).1 ((hφ g a').1 ha'w) b hb
  linarith

private theorem iS_eq {ω : σ → ℝ} (hω : ∀ s, 0 < ω s) (φ : MvPowerSeries σ k →+* E)
    (hφ : ∀ (g : MvPowerSeries σ k) (a : ℝ), ((a : WithTop ℝ) ≤ w (φ g) ↔
      g ∈ (Centre.standard ω fun s => (hω s).le).ideal a))
    {g : MvPowerSeries σ k} {b : σ →₀ ℕ} {a : ℝ} (hb : MvPowerSeries.coeff b g ≠ 0)
    (hba : exponentWeight ω b = a)
    (h : ∀ b, MvPowerSeries.coeff b g ≠ 0 → a ≤ exponentWeight ω b) :
    w (φ g) = ((a : ℝ) : WithTop ℝ) := by
  refine le_antisymm ?_ (iS_ge w hω φ hφ h)
  have := iS_le w hω φ hφ hb
  rwa [hba] at this

private theorem iS_monomial_eq (b : σ →₀ ℕ) (c : k) :
    (MvPowerSeries.monomial b c : MvPowerSeries σ k) =
      MvPowerSeries.C c * ∏ s, MvPowerSeries.X s ^ b s := by
  classical
  rw [centreIdeal_prod_X_pow]
  ext m
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
  split_ifs <;> simp

private theorem iS_prod (s : Finset σ) (f : σ → E) (n : σ → ℕ) :
    initialForm w ac (∏ i ∈ s, f i ^ n i) = ∏ i ∈ s, initialForm w ac (f i) ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, iF_one]
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, initialForm_mul, iF_pow, ih]

private theorem iS_term (hac : IsAngularComponent w ac) {ω : σ → ℝ} (hω : ∀ s, 0 < ω s)
    (φ : MvPowerSeries σ k →+* E)
    (hφ : ∀ (g : MvPowerSeries σ k) (a : ℝ), ((a : WithTop ℝ) ≤ w (φ g) ↔
      g ∈ (Centre.standard ω fun s => (hω s).le).ideal a))
    (ρ : k →+* w.residueField)
    (hρ : ∀ (c : k) (x : w.integers), (x : E) = φ (MvPowerSeries.C c) →
      ρ c = IsLocalRing.residue w.integers x)
    (b : σ →₀ ℕ) {c : k} (hc : c ≠ 0) :
    initialForm w ac (φ (MvPowerSeries.monomial b c)) =
      (algebraMap w.residueField (AddMonoidAlgebra w.residueField ℝ)) (ρ c) *
        ∏ s, initialForm w ac (φ (MvPowerSeries.X s)) ^ b s := by
  classical
  have hC : w (φ (MvPowerSeries.C c)) = 0 := by
    have h0 : MvPowerSeries.coeff (0 : σ →₀ ℕ) (MvPowerSeries.C c : MvPowerSeries σ k) ≠ 0 := by
      rw [MvPowerSeries.coeff_C, if_pos rfl]
      exact hc
    have := iS_eq w hω φ hφ (g := MvPowerSeries.C c) (a := 0) h0 (exponentWeight_zero ω)
      (fun b _ => iS_weight_nonneg hω b)
    rwa [WithTop.coe_zero] at this
  rw [iS_monomial_eq, map_mul, map_prod, initialForm_mul]
  simp only [map_pow]
  rw [iS_prod w ac]
  congr 1
  rw [iF_of_val_zero w ac hac hC]
  have hr := hρ c ⟨φ (MvPowerSeries.C c), iF_mem_of_nonneg w hC.ge⟩ rfl
  rw [← hr]
  rfl

theorem initialFormAt_eq_eval₂_weightPart (hac : IsAngularComponent w ac) {ω : σ → ℝ}
    (hω : ∀ s, 0 < ω s) (φ : MvPowerSeries σ k →+* E)
    (hφ : ∀ (g : MvPowerSeries σ k) (a : ℝ), ((a : WithTop ℝ) ≤ w (φ g) ↔
      g ∈ (Centre.standard ω fun s => (hω s).le).ideal a))
    (ρ : k →+* w.residueField)
    (hρ : ∀ (c : k) (x : w.integers), (x : E) = φ (MvPowerSeries.C c) →
      ρ c = IsLocalRing.residue w.integers x)
    {g : MvPowerSeries σ k} {a : ℝ} (ha : ((a : ℝ) : WithTop ℝ) ≤ w (φ g)) (P : MvPolynomial σ k)
    (hP : ∀ b, MvPolynomial.coeff b P =
      if exponentWeight ω b = a then MvPowerSeries.coeff b g else 0) :
    initialFormAt w ac a (φ g) =
      MvPolynomial.eval₂ ((algebraMap w.residueField (AddMonoidAlgebra w.residueField ℝ)).comp ρ)
        (fun s => initialForm w ac (φ (MvPowerSeries.X s))) P := by
  classical
  have hω' : ∀ s, 0 ≤ ω s := fun s => (hω s).le
  have hsupp : ∀ b, MvPowerSeries.coeff b g ≠ 0 → a ≤ exponentWeight ω b :=
    (iS_mem_std hω' a g).1 ((hφ g a).1 ha)
  have hPcoeff : ∀ b, MvPowerSeries.coeff b (P : MvPowerSeries σ k) =
      if exponentWeight ω b = a then MvPowerSeries.coeff b g else 0 := fun b => by
    rw [MvPolynomial.coeff_coe, hP]
  have hPa : ((a : ℝ) : WithTop ℝ) ≤ w (φ (P : MvPowerSeries σ k)) := iS_ge w hω φ hφ fun b hb => by
    rw [hPcoeff] at hb
    split_ifs at hb with h
    · exact h.ge
    · exact absurd rfl hb
  obtain ⟨a', haa', hgap⟩ := iS_gap hω a
  have hR : ((a' : ℝ) : WithTop ℝ) ≤ w (φ (g - (P : MvPowerSeries σ k))) := iS_ge w hω φ hφ fun b hb => by
    rw [map_sub, hPcoeff] at hb
    split_ifs at hb with h
    · exact absurd (sub_self _) hb
    · rw [sub_zero] at hb
      exact hgap b (lt_of_le_of_ne (hsupp b hb) (Ne.symm h))
  have hR0 : initialFormAt w ac a (φ (g - (P : MvPowerSeries σ k))) = 0 := by
    rw [initialFormAt, if_neg]
    intro h
    rw [h] at hR
    exact absurd (WithTop.coe_le_coe.1 hR) (not_le.2 haa')
  have hsplit : φ g = φ (P : MvPowerSeries σ k) + φ (g - (P : MvPowerSeries σ k)) := by
    rw [← map_add]
    congr 1
    ring
  rw [hsplit, initialFormAt_add w ac hac hPa (le_trans (WithTop.coe_le_coe.2 haa'.le) hR), hR0,
    add_zero, MvPolynomial.eval₂_eq']
  have hPsum : (P : MvPowerSeries σ k) = ∑ b ∈ P.support, MvPowerSeries.monomial b (P.coeff b) := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial]
  have hmon : ∀ b ∈ P.support, w (φ (MvPowerSeries.monomial b (P.coeff b))) = (a : WithTop ℝ) := by
    intro b hb
    have hb0 : P.coeff b ≠ 0 := MvPolynomial.mem_support_iff.1 hb
    have hba : exponentWeight ω b = a := by
      by_contra h
      exact hb0 (by rw [hP, if_neg h])
    refine iS_eq w hω φ hφ (b := b) ?_ hba fun b' hb' => ?_
    · rw [MvPowerSeries.coeff_monomial, if_pos rfl]
      exact hb0
    · rw [MvPowerSeries.coeff_monomial] at hb'
      split_ifs at hb' with h
      · rw [h, hba]
      · exact absurd rfl hb'
  rw [hPsum, map_sum, iF_at_sum w ac hac _ _ fun b hb => (hmon b hb).ge]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [initialFormAt, if_pos (hmon b hb), iS_term w ac hac hω φ hφ ρ hρ b (MvPolynomial.mem_support_iff.1 hb)]
  rfl

theorem eval₂_initialForm_injective (hac : IsAngularComponent w ac) {ω : σ → ℝ}
    (hω : ∀ s, 0 < ω s) (φ : MvPowerSeries σ k →+* E)
    (hφ : ∀ (g : MvPowerSeries σ k) (a : ℝ), ((a : WithTop ℝ) ≤ w (φ g) ↔
      g ∈ (Centre.standard ω fun s => (hω s).le).ideal a))
    (ρ : k →+* w.residueField)
    (hρ : ∀ (c : k) (x : w.integers), (x : E) = φ (MvPowerSeries.C c) →
      ρ c = IsLocalRing.residue w.integers x) :
    Function.Injective (MvPolynomial.eval₂Hom
      ((algebraMap w.residueField (AddMonoidAlgebra w.residueField ℝ)).comp ρ)
      (fun s => initialForm w ac (φ (MvPowerSeries.X s)))) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro P hP0
  rw [MvPolynomial.coe_eval₂Hom] at hP0
  by_contra hne
  obtain ⟨b0, hb0⟩ := MvPolynomial.ne_zero_iff.1 hne
  obtain ⟨a, hab0⟩ : ∃ a, exponentWeight ω b0 = a := ⟨_, rfl⟩
  have hPa : ∀ b, (MvPolynomial.weightedHomogeneousComponent ω a P).coeff b =
      if exponentWeight ω b = a then P.coeff b else 0 := by
    intro b
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, iS_weight_eq]
  have hmono : ∀ (b : σ →₀ ℕ) (c : k), c ≠ 0 →
      w (φ (MvPowerSeries.monomial b c)) = ((exponentWeight ω b : ℝ) : WithTop ℝ) ∧
      MvPolynomial.eval₂ ((algebraMap w.residueField (AddMonoidAlgebra w.residueField ℝ)).comp ρ)
        (fun s => initialForm w ac (φ (MvPowerSeries.X s))) (MvPolynomial.monomial b c) =
        initialForm w ac (φ (MvPowerSeries.monomial b c)) := by
    intro b c hc
    have hw : w (φ (MvPowerSeries.monomial b c)) = ((exponentWeight ω b : ℝ) : WithTop ℝ) := by
      refine iS_eq w hω φ hφ (b := b) ?_ rfl fun b' hb' => ?_
      · rw [MvPowerSeries.coeff_monomial, if_pos rfl]
        exact hc
      · rw [MvPowerSeries.coeff_monomial] at hb'
        split_ifs at hb' with h
        · rw [h]
        · exact absurd rfl hb'
    refine ⟨hw, ?_⟩
    rw [← initialFormAt_eq_eval₂_weightPart w ac hac hω φ hφ ρ hρ hw.ge (MvPolynomial.monomial b c) ?_,
      initialFormAt, if_pos hw]
    intro b'
    by_cases h : b' = b
    · subst h
      simp [MvPolynomial.coeff_monomial]
    · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm h), MvPowerSeries.coeff_monomial, if_neg h]
      simp
  have hQ : (MvPolynomial.eval₂ ((algebraMap w.residueField (AddMonoidAlgebra w.residueField ℝ)).comp ρ)
      (fun s => initialForm w ac (φ (MvPowerSeries.X s)))
        (P - MvPolynomial.weightedHomogeneousComponent ω a P)).coeff a = 0 := by
    rw [MvPolynomial.as_sum (P - MvPolynomial.weightedHomogeneousComponent ω a P),
      MvPolynomial.eval₂_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hc := MvPolynomial.mem_support_iff.1 hb
    have hba : exponentWeight ω b ≠ a := fun h =>
      hc (by rw [MvPolynomial.coeff_sub, hPa, if_pos h, sub_self])
    obtain ⟨hw, he⟩ := hmono b _ hc
    rw [he, iF_eq_single w ac hw, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hba]
  have hPne : (MvPolynomial.eval₂ ((algebraMap w.residueField (AddMonoidAlgebra w.residueField ℝ)).comp ρ)
      (fun s => initialForm w ac (φ (MvPowerSeries.X s)))
        (MvPolynomial.weightedHomogeneousComponent ω a P)).coeff a ≠ 0 := by
    have hcoe : ∀ b, MvPowerSeries.coeff b
        ((MvPolynomial.weightedHomogeneousComponent ω a P : MvPolynomial σ k) : MvPowerSeries σ k) =
        if exponentWeight ω b = a then P.coeff b else 0 := fun b => by
      rw [MvPolynomial.coeff_coe, hPa]
    have hw : w (φ ((MvPolynomial.weightedHomogeneousComponent ω a P : MvPolynomial σ k) :
        MvPowerSeries σ k)) = (a : WithTop ℝ) := by
      refine iS_eq w hω φ hφ (b := b0) ?_ hab0 fun b hb => ?_
      · rw [hcoe, if_pos hab0]
        exact hb0
      · rw [hcoe] at hb
        split_ifs at hb with h
        · exact h.ge
        · exact absurd rfl hb
    rw [← initialFormAt_eq_eval₂_weightPart w ac hac hω φ hφ ρ hρ hw.ge _ (fun b => by
        rw [hcoe, hPa]
        split_ifs <;> rfl),
      initialFormAt, if_pos hw, iF_eq_single w ac hw, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same]
    exact Units.ne_zero _
  apply hPne
  have hsum := congrArg (fun x : AddMonoidAlgebra w.residueField ℝ => x.coeff a)
    (MvPolynomial.eval₂_add (f := (algebraMap w.residueField (AddMonoidAlgebra w.residueField ℝ)).comp ρ)
      (g := fun s => initialForm w ac (φ (MvPowerSeries.X s)))
      (p := MvPolynomial.weightedHomogeneousComponent ω a P)
      (q := P - MvPolynomial.weightedHomogeneousComponent ω a P))
  simp only [add_sub_cancel, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hQ, add_zero, hP0,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hsum
  exact hsum.symm

end PowerSeries

end LargeCharacteristic

end
