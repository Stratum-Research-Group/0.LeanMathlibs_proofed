import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.FormallyEtaleLifting
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PBasisShear
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

section
variable {p : ℕ} {A : Type*} [CommRing A]

def monomial {ι : Type*} [Fintype ι] (t : ι → A) (β : ι → Fin p) : A := ∏ i, t i ^ (β i : ℕ)

def IsPBasis (p : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → A) : Prop :=
  ∀ a : A, ∃! c : (ι → Fin p) → A, a = ∑ β, c β ^ p * monomial t β

theorem isPBasis_fin_iff {d : ℕ} (t : Fin d → A) : NilpotentLifting.IsPBasis p t ↔ IsPBasis p t := Iff.rfl

theorem isPBasis_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {t t' : ι → A} (h : ∀ i, t i = t' i) (ht : IsPBasis p t) :
    IsPBasis p t' := by
  have : t = t' := funext h
  subst this; exact ht

theorem isPBasis_of_monomial_eq_pow_mul {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {t : ι → A}
    {t' : ι' → A} (ht : IsPBasis p t) (E : (ι → Fin p) ≃ (ι' → Fin p)) (w : (ι → Fin p) → Aˣ)
    (hm : ∀ β, monomial t β = (w β : A) ^ p * monomial t' (E β)) : IsPBasis p t' := by
  intro a
  obtain ⟨c, hc, hu⟩ := ht a
  refine ⟨fun β' => c (E.symm β') * (w (E.symm β') : A), ?_, ?_⟩
  · rw [hc]
    refine Fintype.sum_equiv E _ _ (fun β => ?_)
    simp only [Equiv.symm_apply_apply]
    rw [hm, mul_pow]; ring
  · intro c' hc'
    have hd : a = ∑ β, (c' (E β) * (((w β)⁻¹ : Aˣ) : A)) ^ p * monomial t β := by
      rw [hc']
      refine (Fintype.sum_equiv E _ _ (fun β => ?_)).symm
      rw [hm, mul_pow]
      have h1 : (((w β)⁻¹ : Aˣ) : A) ^ p * (w β : A) ^ p = 1 := by
        rw [← mul_pow, Units.inv_mul, one_pow]
      linear_combination (c' (E β) ^ p * monomial t' (E β)) * h1
    have h2 := hu _ hd
    funext β'
    have h3 := congrFun h2 (E.symm β')
    simp only [Equiv.apply_symm_apply] at h3
    rw [← h3, mul_assoc, Units.inv_mul, mul_one]

theorem isPBasis_comp_equiv {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {t : ι → A}
    (ht : IsPBasis p t) (e : ι' ≃ ι) : IsPBasis p (fun i => t (e i)) := by
  refine isPBasis_of_monomial_eq_pow_mul ht (e.symm.arrowCongr (Equiv.refl _)) (fun _ => 1) (fun β => ?_)
  simp only [monomial, Units.val_one, one_pow, one_mul, Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.refl_apply,
    Function.comp_apply]
  exact (Fintype.prod_equiv e _ _ (fun i => rfl)).symm

theorem coe_unit_pow_eq_pow_mul_pow_mul_pow_sub [NeZero p] (u : Aˣ) (c d : Fin p) :
    (u : A) ^ (c : ℕ) = (((if d ≤ c then 1 else u⁻¹ : Aˣ)) : A) ^ p * ((u : A) ^ (d : ℕ) * (u : A) ^ ((c - d : Fin p) : ℕ)) := by
  split_ifs with h
  · rw [Fin.coe_sub_iff_le.2 h, Units.val_one, one_pow, one_mul, ← pow_add, Nat.add_sub_cancel' (Fin.le_def.1 h)]
  · have hlt : c < d := not_le.1 h
    rw [Fin.coe_sub_iff_lt.2 hlt, ← pow_add]
    have hd : (d : ℕ) < p := d.2
    have e : (d : ℕ) + (p + (c : ℕ) - d) = p + c := by omega
    rw [e, pow_add, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]

end

section
variable {p : ℕ} [NeZero p] {A : Type*} [CommRing A] {T R : Type*} [Fintype T] [DecidableEq T] [Fintype R]
  [DecidableEq R] {I : Finset R} {J : Finset T} (μ : {i // i ∈ I} ≃ {l // l ∈ J})

noncomputable def shear (t : T ⊕ R → A) : T ⊕ R → A :=
  Sum.elim (fun l => t (Sum.inl l) * (if h : l ∈ J then t (Sum.inr (μ.symm ⟨l, h⟩).1) else 1)) (fun i => t (Sum.inr i))

def matchedExponent (β : T ⊕ R → Fin p) (i : R) : Fin p := if h : i ∈ I then β (Sum.inl (μ ⟨i, h⟩).1) else 0

def shearExponentEquiv : (T ⊕ R → Fin p) ≃ (T ⊕ R → Fin p) where
  toFun β := Sum.elim (fun l => β (Sum.inl l)) (fun i => β (Sum.inr i) - matchedExponent μ β i)
  invFun β := Sum.elim (fun l => β (Sum.inl l)) (fun i => β (Sum.inr i) + matchedExponent μ β i)
  left_inv β := by
    funext v
    rcases v with l | i
    · rfl
    · simp only [Sum.elim_inr]
      have : matchedExponent μ (Sum.elim (fun l => β (Sum.inl l)) (fun i => β (Sum.inr i) - matchedExponent μ β i)) i = matchedExponent μ β i := by
        unfold matchedExponent; split_ifs <;> rfl
      rw [this, sub_add_cancel]
  right_inv β := by
    funext v
    rcases v with l | i
    · rfl
    · simp only [Sum.elim_inr]
      have : matchedExponent μ (Sum.elim (fun l => β (Sum.inl l)) (fun i => β (Sum.inr i) + matchedExponent μ β i)) i = matchedExponent μ β i := by
        unfold matchedExponent; split_ifs <;> rfl
      rw [this, add_sub_cancel_right]

theorem prod_dite_eq_prod_subtype {ι M : Type*} [Fintype ι] [CommMonoid M] (P : ι → Prop) [DecidablePred P] (g : {x // P x} → M) :
    ∏ x, (if h : P x then g ⟨x, h⟩ else 1) = ∏ x : {x // P x}, g x := by
  rw [← Fintype.prod_subtype_mul_prod_subtype P]
  have h1 : ∏ x : {x // ¬ P x}, (if h : P x.1 then g ⟨x.1, h⟩ else 1) = 1 :=
    Finset.prod_eq_one fun x _ => dif_neg x.2
  rw [h1, mul_one]
  exact Finset.prod_congr rfl fun x _ => dif_pos x.2

theorem isPBasis_shear_of_isUnit {t : T ⊕ R → A} (ht : IsPBasis p t) (hz : ∀ i, IsUnit (t (Sum.inr i))) : IsPBasis p (shear μ t) := by
  classical
  let zu : R → Aˣ := fun i => (hz i).unit
  have hzu : ∀ i, (zu i : A) = t (Sum.inr i) := fun i => (hz i).unit_spec
  refine isPBasis_of_monomial_eq_pow_mul ht (shearExponentEquiv μ) (fun β => ∏ i, (if matchedExponent μ β i ≤ β (Sum.inr i) then 1 else (zu i)⁻¹)) (fun β => ?_)
  simp only [monomial, Fintype.prod_sum_type, shear, Sum.elim_inl, Sum.elim_inr, shearExponentEquiv, Equiv.coe_fn_mk]
  have hL : ∏ l, (t (Sum.inl l) * (if h : l ∈ J then t (Sum.inr (μ.symm ⟨l, h⟩).1) else 1)) ^ (β (Sum.inl l) : ℕ) =
      (∏ l, t (Sum.inl l) ^ (β (Sum.inl l) : ℕ)) * ∏ i, (zu i : A) ^ (matchedExponent μ β i : ℕ) := by
    simp only [mul_pow, Finset.prod_mul_distrib]
    congr 1
    have e1 : ∀ l, (if h : l ∈ J then t (Sum.inr (μ.symm ⟨l, h⟩).1) else 1) ^ (β (Sum.inl l) : ℕ) =
        (if h : l ∈ J then t (Sum.inr (μ.symm ⟨l, h⟩).1) ^ (β (Sum.inl l) : ℕ) else 1) := fun l => by
      split_ifs <;> simp
    have e2 : ∀ i, (zu i : A) ^ (matchedExponent μ β i : ℕ) =
        (if h : i ∈ I then t (Sum.inr i) ^ (β (Sum.inl (μ ⟨i, h⟩).1) : ℕ) else 1) := fun i => by
      unfold matchedExponent; split_ifs <;> simp [hzu]
    rw [Finset.prod_congr rfl (fun l _ => e1 l), Finset.prod_congr rfl (fun i _ => e2 i),
      prod_dite_eq_prod_subtype (fun l => l ∈ J) (fun x => t (Sum.inr (μ.symm x).1) ^ (β (Sum.inl x.1) : ℕ)),
      prod_dite_eq_prod_subtype (fun i => i ∈ I) (fun y => t (Sum.inr y.1) ^ (β (Sum.inl (μ y).1) : ℕ))]
    have e3 := Fintype.prod_equiv μ.symm (fun x : {l // l ∈ J} => t (Sum.inr (μ.symm x).1) ^ (β (Sum.inl x.1) : ℕ))
      (fun y => t (Sum.inr y.1) ^ (β (Sum.inl (μ y).1) : ℕ)) (fun x => by simp)
    convert e3 using 1 <;> exact Finset.prod_congr (by ext; simp) (fun _ _ => rfl)
  rw [hL]
  have hR : ∏ i, t (Sum.inr i) ^ (β (Sum.inr i) : ℕ) =
      (((∏ i, (if matchedExponent μ β i ≤ β (Sum.inr i) then 1 else (zu i)⁻¹) : Aˣ)) : A) ^ p *
        ((∏ i, (zu i : A) ^ (matchedExponent μ β i : ℕ)) * ∏ i, t (Sum.inr i) ^ ((β (Sum.inr i) - matchedExponent μ β i : Fin p) : ℕ)) := by
    rw [Units.coe_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hzu i]
    exact coe_unit_pow_eq_pow_mul_pow_mul_pow_sub (zu i) (β (Sum.inr i)) (matchedExponent μ β i)
  rw [hR]; ring

variable (J) in
def coordIndexEquiv : R ⊕ {l // l ∉ J} ⊕ {i // i ∈ I} ≃ T ⊕ R where
  toFun := Sum.elim (fun i => if h : i ∈ I then Sum.inl (μ ⟨i, h⟩).1 else Sum.inr i)
    (Sum.elim (fun l => Sum.inl l.1) (fun i => Sum.inr i.1))
  invFun := Sum.elim (fun l => if h : l ∈ J then Sum.inl (μ.symm ⟨l, h⟩).1 else Sum.inr (Sum.inl ⟨l, h⟩))
    (fun i => if h : i ∈ I then Sum.inr (Sum.inr ⟨i, h⟩) else Sum.inl i)
  left_inv v := by
    rcases v with i | l | i
    · by_cases h : i ∈ I
      · simp [h]
      · simp [h]
    · simp [l.2]
    · simp [i.2]
  right_inv v := by
    rcases v with l | i
    · by_cases h : l ∈ J
      · simp [h]
      · simp [h]
    · by_cases h : i ∈ I
      · simp [h]
      · simp [h]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PBasisShear
