import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.Monomials
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.GrothendieckClasses
open scoped BigOperators

universe u

section

section
variable {G : Type u} [CommGroup G] {r : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.exists_sub_eq_of_closure_eq_top {Q : AddSubmonoid (Fin r → ℤ)} (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (x : Fin r → ℤ) : ∃ q1 ∈ Q, ∃ q2 ∈ Q, x = q1 - q2 := by
  have hx : x ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by rw [hgen]; exact AddSubgroup.mem_top x
  induction hx using AddSubgroup.closure_induction with
  | mem y hy => exact ⟨y, hy, 0, Q.zero_mem, by simp⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    obtain ⟨c, hc, d, hd, rfl⟩ := hz
    exact ⟨a + c, Q.add_mem ha hc, b + d, Q.add_mem hb hd, by abel⟩
  | neg y _ hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    exact ⟨b, hb, a, ha, by abel⟩

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (χ : (Fin r → ℤ) → G) (Q : AddSubmonoid (Fin r → ℤ)) (x : Fin r → ℤ) : G :=
  if h : ∃ q1 ∈ Q, ∃ q2 ∈ Q, x = q1 - q2 then
    χ (Classical.choose h) / χ (Classical.choose (Classical.choose_spec h).2)
  else 1

variable {χ : (Fin r → ℤ) → G} {Q : AddSubmonoid (Fin r → ℤ)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.map_zero_eq_one_of_additive (hadd : ∀ a ∈ Q, ∀ b ∈ Q, χ (a + b) = χ a * χ b) : χ 0 = 1 := by
  have h := hadd 0 Q.zero_mem 0 Q.zero_mem
  rw [add_zero] at h
  exact (mul_eq_left.1 h.symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_eq_div (hadd : ∀ a ∈ Q, ∀ b ∈ Q, χ (a + b) = χ a * χ b) {x q1 q2 : Fin r → ℤ} (h1 : q1 ∈ Q) (h2 : q2 ∈ Q)
    (hx : x = q1 - q2) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension χ Q x = χ q1 / χ q2 := by
  have h : ∃ q1 ∈ Q, ∃ q2 ∈ Q, x = q1 - q2 := ⟨q1, h1, q2, h2, hx⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension
  rw [dif_pos h]
  have ha := (Classical.choose_spec h).2.choose_spec.1
  have hab := (Classical.choose_spec h).2.choose_spec.2
  have hA := (Classical.choose_spec h).1
  set a := Classical.choose h
  set b := Classical.choose (Classical.choose_spec h).2
  have hsum : a + q2 = q1 + b := by
    have : a - b = q1 - q2 := hab.symm.trans hx
    linear_combination (exp := 1) this
  have hc := congrArg χ hsum
  rw [hadd a hA q2 h2, hadd q1 h1 b ha] at hc
  rw [div_eq_div_iff_mul_eq_mul]
  exact hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_of_mem (hadd : ∀ a ∈ Q, ∀ b ∈ Q, χ (a + b) = χ a * χ b) {q : Fin r → ℤ} (hq : q ∈ Q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension χ Q q = χ q := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_eq_div hadd hq Q.zero_mem (sub_zero q).symm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.map_zero_eq_one_of_additive hadd, div_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_zero (hadd : ∀ a ∈ Q, ∀ b ∈ Q, χ (a + b) = χ a * χ b) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension χ Q 0 = 1 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_of_mem hadd Q.zero_mem, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.map_zero_eq_one_of_additive hadd]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_add (hadd : ∀ a ∈ Q, ∀ b ∈ Q, χ (a + b) = χ a * χ b)
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (x y : Fin r → ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension χ Q (x + y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension χ Q x * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension χ Q y := by
  obtain ⟨a, ha, b, hb, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.exists_sub_eq_of_closure_eq_top hgen x
  obtain ⟨c, hc, d, hd, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.exists_sub_eq_of_closure_eq_top hgen y
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_eq_div hadd ha hb rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_eq_div hadd hc hd rfl,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_eq_div hadd (Q.add_mem ha hc) (Q.add_mem hb hd) (by abel), hadd a ha c hc, hadd b hb d hd]
  rw [div_mul_div_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_neg (hadd : ∀ a ∈ Q, ∀ b ∈ Q, χ (a + b) = χ a * χ b)
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (x : Fin r → ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension χ Q (-x) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension χ Q x)⁻¹ := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_add hadd hgen x (-x)
  rw [add_neg_cancel, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_zero hadd] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_sub (hadd : ∀ a ∈ Q, ∀ b ∈ Q, χ (a + b) = χ a * χ b)
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (x y : Fin r → ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension χ Q (x - y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension χ Q x / _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension χ Q y := by
  rw [sub_eq_add_neg, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_add hadd hgen, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_neg hadd hgen, div_eq_mul_inv]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_nsmul (hadd : ∀ a ∈ Q, ∀ b ∈ Q, χ (a + b) = χ a * χ b)
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (n : ℕ) (x : Fin r → ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension χ Q (n • x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension χ Q x ^ n := by
  induction n with
  | zero => rw [zero_smul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_zero hadd, pow_zero]
  | succ n ih => rw [succ_nsmul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_add hadd hgen, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_sum_nsmul (hadd : ∀ a ∈ Q, ∀ b ∈ Q, χ (a + b) = χ a * χ b)
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) {a : ℕ} (n : Fin a → ℕ) (b : Fin a → Fin r → ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension χ Q (∑ i, n i • b i) = ∏ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension χ Q (b i) ^ n i := by
  classical
  suffices h : ∀ s : Finset (Fin a), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension χ Q (∑ i ∈ s, n i • b i) = ∏ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension χ Q (b i) ^ n i from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_zero hadd]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_add hadd hgen, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_nsmul hadd hgen, ih]

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Type u} [CommRing R]
  (R' : Subalgebra k K) (ε : R ≃+* R') {r : ℕ} (e : Fin r → Kˣ)

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate (q : Fin r → ℤ) : Associates R :=
  if h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ R' then Associates.mk (ε.symm ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q, h⟩) else 1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.MonomialsDividePowers (f : R) (Q : AddSubmonoid (Fin r → ℤ)) : Prop :=
  ∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ R' ∧ ∃ n : ℕ, ∃ h ∈ R', ((ε f : R') : K) ^ n = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * h

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.DivisorsOfPowersAreMonomials (f : R) (Q : AddSubmonoid (Fin r → ℤ)) : Prop :=
  ∀ m ∈ R', (∃ n : ℕ, ∃ h ∈ R', ((ε f : R') : K) ^ n = m * h) → ∃ q ∈ Q, ∃ w, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' w ∧ m = w * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.AssociatedMonomialsDifferByUnits (Q : AddSubmonoid (Fin r → ℤ)) : Prop :=
  ∀ q ∈ Q, ∀ q' ∈ Q, (∃ w, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' w ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q = w * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q') →
    ∃ c ∈ Q, ∃ d ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e c) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e d) ∧ q + c = q' + d

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass (f : R) (q : Fin r → ℤ) : Algebra.GrothendieckGroup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f) :=
  if h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate R' ε e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f then Algebra.GrothendieckGroup.of ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate R' ε e q, h⟩ else 1

variable {R' ε e}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_of_mem {q : Fin r → ℤ} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ R') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate R' ε e q = Associates.mk (ε.symm ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q, h⟩) := dif_pos h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.isUnitIn_of_mul_eq_one {a b : K} (ha : a ∈ R') (hb : b ∈ R') (h : a * b = 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' a :=
  ⟨ha, left_ne_zero_of_mul_eq_one h, by rw [inv_eq_of_mul_eq_one_right h]; exact hb⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.isUnit_of_isUnitIn {w : K} (hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' w) : IsUnit (⟨w, hw.1⟩ : R') :=
  isUnit_iff_exists_inv.2 ⟨⟨w⁻¹, hw.2.2⟩, Subtype.ext (mul_inv_cancel₀ hw.2.1)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_eq_mk {q : Fin r → ℤ} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ R') {b : R} {w : K} (hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' w)
    (hb : ((ε b : R') : K) = w * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate R' ε e q = Associates.mk b := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_of_mem hq, Associates.mk_eq_mk_iff_associated]
  have hu : IsUnit (ε.symm ⟨w, hw.1⟩) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.isUnit_of_isUnitIn hw).map ε.symm
  have hb' : b = ε.symm ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q, hq⟩ * ε.symm ⟨w, hw.1⟩ := by
    apply ε.injective
    rw [map_mul, ε.apply_symm_apply, ε.apply_symm_apply]
    exact Subtype.ext (by show _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * w; rw [hb, mul_comm])
  rw [hb']
  exact associated_mul_unit_right _ _ hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_of_isUnitIn {q : Fin r → ℤ} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate R' ε e q = 1 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_eq_mk hq.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.unit_in_inv hq) (b := 1) (by simp [inv_mul_cancel₀ hq.2.1]), Associates.mk_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_add {q1 q2 : Fin r → ℤ} (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q1 ∈ R') (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q2 ∈ R') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate R' ε e (q1 + q2) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate R' ε e q1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate R' ε e q2 := by
  have h12 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (q1 + q2) ∈ R' := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add]; exact R'.mul_mem h1 h2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_of_mem h12, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_of_mem h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_of_mem h2, Associates.mk_mul_mk,
    show (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (q1 + q2), h12⟩ : R') = ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q1, h1⟩ * ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q2, h2⟩ from
      Subtype.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add e q1 q2), map_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_mem {f : R} {Q : AddSubmonoid (Fin r → ℤ)} (hC1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.MonomialsDividePowers R' ε e f Q) {q : Fin r → ℤ} (hq : q ∈ Q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate R' ε e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f := by
  obtain ⟨hqR, n, h, hh, hfn⟩ := hC1 q hq
  show ∃ n : ℕ, _ ∣ Associates.mk f ^ n
  refine ⟨n, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_of_mem hqR, ← Associates.mk_pow, Associates.mk_dvd_mk]
  refine ⟨ε.symm ⟨h, hh⟩, ε.injective ?_⟩
  rw [map_mul, ε.apply_symm_apply, ε.apply_symm_apply, map_pow]
  exact Subtype.ext (by rw [SubmonoidClass.coe_pow, MulMemClass.coe_mul]; exact hfn)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.exists_monomialAssociate_eq {f : R} {Q : AddSubmonoid (Fin r → ℤ)} (hC1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.MonomialsDividePowers R' ε e f Q) (hC2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.DivisorsOfPowersAreMonomials R' ε e f Q)
    (m : Associates R) (hm : m ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f) : ∃ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate R' ε e q = m := by
  obtain ⟨b, rfl⟩ := Associates.exists_rep m
  obtain ⟨n, hn⟩ := hm
  rw [← Associates.mk_pow, Associates.mk_dvd_mk] at hn
  obtain ⟨c, hc⟩ := hn
  obtain ⟨q, hq, w, hw, hb⟩ := hC2 (ε b) (ε b).2
    ⟨n, ε c, (ε c).2, by rw [← SubmonoidClass.coe_pow, ← map_pow, hc, map_mul, MulMemClass.coe_mul]⟩
  exact ⟨q, hq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_eq_mk (hC1 q hq).1 hw hb⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.exists_unit_of_monomialAssociate_eq {q1 q2 : Fin r → ℤ} (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q1 ∈ R') (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q2 ∈ R')
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate R' ε e q1 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate R' ε e q2) : ∃ w, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' w ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q1 = w * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q2 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_of_mem h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_of_mem h2, Associates.mk_eq_mk_iff_associated] at h
  obtain ⟨u, hu⟩ := h.symm
  have hu' := congrArg (fun x => ((ε x : R') : K)) hu
  simp only [map_mul, RingEquiv.apply_symm_apply, MulMemClass.coe_mul] at hu'
  refine ⟨((ε ↑u : R') : K), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.isUnitIn_of_mul_eq_one (ε ↑u).2 (ε ↑u⁻¹).2 ?_, by rw [← hu', mul_comm]⟩
  rw [← MulMemClass.coe_mul, ← map_mul, Units.mul_inv, map_one, OneMemClass.coe_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_of_mem {f : R} {q : Fin r → ℤ} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate R' ε e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f q = Algebra.GrothendieckGroup.of ⟨_, h⟩ := dif_pos h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_eq_of {f : R} {q : Fin r → ℤ} (m : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate R' ε e q = m) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f q = Algebra.GrothendieckGroup.of m := by
  have hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate R' ε e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f := h ▸ m.2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_of_mem hm]; exact congrArg _ (Subtype.ext h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_add {f : R} {Q : AddSubmonoid (Fin r → ℤ)} (hC1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.MonomialsDividePowers R' ε e f Q) :
    ∀ a ∈ Q, ∀ b ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f (a + b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f b := by
  intro a ha b hb
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_of_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_mem hC1 (Q.add_mem ha hb)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_of_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_mem hC1 ha), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_of_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_mem hC1 hb), ← map_mul]
  exact congrArg _ (Subtype.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_add (hC1 a ha).1 (hC1 b hb).1))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_of_isUnitIn {f : R} {q : Fin r → ℤ}
    (hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f q = 1 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_eq_of (1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_of_isUnitIn hu), map_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.isCancelMul_divisorMonoid {f : R} [IsDomain R] (hf : f ≠ 0) : IsCancelMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f) := by
  have hne : ∀ a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f, (a : Associates R) ≠ 0 := by
    rintro ⟨a, n, hn⟩ h
    simp only at h
    subst h
    rw [zero_dvd_iff, ← Associates.mk_pow, Associates.mk_eq_zero] at hn
    exact hf (pow_eq_zero_iff'.1 hn).1
  refine { mul_left_cancel := ?_, mul_right_cancel := ?_ }
  · intro a b c h
    have h' := congrArg Subtype.val h
    simp only [Submonoid.coe_mul] at h'
    exact Subtype.ext (mul_left_cancel₀ (hne a) h')
  · intro b a c h
    have h' := congrArg Subtype.val h
    simp only [Submonoid.coe_mul] at h'
    exact Subtype.ext (mul_right_cancel₀ (hne b) h')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_eq_of_grothendieckClass_eq {f : R} {Q : AddSubmonoid (Fin r → ℤ)} [IsDomain R] (hf : f ≠ 0) (hC1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.MonomialsDividePowers R' ε e f Q)
    {q1 q2 : Fin r → ℤ} (h1 : q1 ∈ Q) (h2 : q2 ∈ Q) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f q1 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f q2) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate R' ε e q1 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate R' ε e q2 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_of_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_mem hC1 h1), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_of_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_mem hC1 h2)] at h
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.isCancelMul_divisorMonoid hf
  exact congrArg Subtype.val (Algebra.GrothendieckGroup.of_injective h)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.GrothendieckClasses
