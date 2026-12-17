import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace PBasisCoefficients

open Finset

section

variable {B : Type*} [CommRing B]

def monomial {ι : Type*} [Fintype ι] {p : ℕ} (t : ι → B) (α : ι → Fin p) : B := ∏ i, t i ^ (α i : ℕ)

abbrev IsPBasis (p : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → B) : Prop :=
  ∀ a : B, ∃! c : (ι → Fin p) → B, a = ∑ α, c α ^ p * monomial t α

theorem isPBasisOfRing_iff_isPBasis (p : ℕ) {d : ℕ} (t : Fin d → B) : IsPBasisOfRing p t ↔ IsPBasis p t := Iff.rfl

theorem IsPBasis.comp_equiv {p : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι) {t : ι → B} (h : IsPBasis p t) :
    IsPBasis p (t ∘ e) := by
  have hm : ∀ β : κ → Fin p, monomial (t ∘ e) β = monomial t (β ∘ e.symm) := by
    intro β; unfold monomial
    exact Fintype.prod_equiv e _ _ (fun k => by simp)
  have hs : ∀ F : (ι → Fin p) → B, ∑ β : κ → Fin p, F (β ∘ e.symm) = ∑ α, F α := fun F =>
    Fintype.sum_equiv (e.arrowCongr (Equiv.refl (Fin p))) _ _ (fun β => rfl)
  intro a
  obtain ⟨c, hc, hu⟩ := h a
  refine ⟨fun β => c (β ∘ e.symm), ?_, ?_⟩
  · simp only [hm]
    rw [hs (fun α => c α ^ p * monomial t α)]; exact hc
  · intro c' hc'
    have h1 : a = ∑ α, c' (α ∘ e) ^ p * monomial t α := by
      rw [hc', ← hs (fun α => c' (α ∘ e) ^ p * monomial t α)]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [hm]; congr 3; funext k; simp
    have := hu _ h1
    funext β
    have h2 := congrFun this (β ∘ e.symm)
    rw [← h2]; congr 1; funext k; simp

variable {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ι → B}

noncomputable def pBasisCoeff (h : IsPBasis p t) (a : B) : (ι → Fin p) → B := (h a).exists.choose

theorem eq_sum_pBasisCoeff_pow_mul_monomial (h : IsPBasis p t) (a : B) : a = ∑ α, pBasisCoeff h a α ^ p * monomial t α := (h a).exists.choose_spec

theorem pBasisCoeff_eq_of_eq_sum (h : IsPBasis p t) {a : B} {c : (ι → Fin p) → B} (hc : a = ∑ α, c α ^ p * monomial t α) :
    pBasisCoeff h a = c :=
  (h a).unique (h a).exists.choose_spec hc

theorem pBasisCoeff_add [Fact p.Prime] [CharP B p] (h : IsPBasis p t) (a b : B) : pBasisCoeff h (a + b) = pBasisCoeff h a + pBasisCoeff h b := by
  apply pBasisCoeff_eq_of_eq_sum
  conv_lhs => rw [eq_sum_pBasisCoeff_pow_mul_monomial h a, eq_sum_pBasisCoeff_pow_mul_monomial h b]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  simp only [Pi.add_apply, add_pow_char, add_mul]

theorem pBasisCoeff_zero [NeZero p] (h : IsPBasis p t) : pBasisCoeff h 0 = 0 := by
  apply pBasisCoeff_eq_of_eq_sum; simp [zero_pow (NeZero.ne p)]

theorem pBasisCoeff_sub [Fact p.Prime] [CharP B p] (h : IsPBasis p t) (a b : B) : pBasisCoeff h (a - b) = pBasisCoeff h a - pBasisCoeff h b := by
  have := pBasisCoeff_add h (a - b) b
  rw [sub_add_cancel] at this
  rw [this]; ring

end

section

variable {B : Type*} [CommRing B] {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} {t : ι → B}

def rotateExponent (j : ι) : (ι → Fin (q+1)) ≃ (ι → Fin (q+1)) where
  toFun α := Function.update α j (finRotate (q+1) (α j))
  invFun α := Function.update α j ((finRotate (q+1)).symm (α j))
  left_inv α := by
    simp only [Function.update_self, Function.update_idem, Equiv.symm_apply_apply, Function.update_eq_self]
  right_inv α := by
    simp only [Function.update_self, Function.update_idem, Equiv.apply_symm_apply, Function.update_eq_self]

theorem monomial_eq_pow_mul_prod_compl (t : ι → B) (j : ι) (α : ι → Fin (q+1)) :
    monomial t α = t j ^ (α j : ℕ) * ∏ i ∈ ({j}ᶜ : Finset ι), t i ^ (α i : ℕ) :=
  Fintype.prod_eq_mul_prod_compl j _

theorem rotateExponent_self (j : ι) (α : ι → Fin (q+1)) : rotateExponent j α j = finRotate (q+1) (α j) := by
  simp [rotateExponent]

theorem prod_rotateExponent_compl (t : ι → B) (j : ι) (α : ι → Fin (q+1)) :
    ∏ i ∈ ({j}ᶜ : Finset ι), t i ^ (rotateExponent j α i : ℕ) = ∏ i ∈ ({j}ᶜ : Finset ι), t i ^ (α i : ℕ) := by
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hij : i ≠ j := by simpa using hi
  simp [rotateExponent, Function.update_of_ne hij]

theorem pow_mul_monomial_mul_eq_rotateExponent (t : ι → B) (j : ι) (c : (ι → Fin (q+1)) → B) (β : ι → Fin (q+1)) :
    c β ^ (q+1) * monomial t β * t j =
      (if (rotateExponent j β) j = 0 then c β * t j else c β) ^ (q+1) * monomial t (rotateExponent j β) := by
  rw [monomial_eq_pow_mul_prod_compl t j β, monomial_eq_pow_mul_prod_compl t j (rotateExponent j β), prod_rotateExponent_compl, rotateExponent_self]
  by_cases hb : β j = Fin.last q
  · rw [hb, finRotate_last, if_pos rfl, Fin.val_last, Fin.val_zero, pow_zero, one_mul]; ring
  · have h1 : ((finRotate (q+1) (β j) : Fin (q+1)) : ℕ) = β j + 1 := coe_finRotate_of_ne_last hb
    have h2 : finRotate (q+1) (β j) ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    rw [if_neg h2, h1]; ring

theorem pBasisCoeff_mul (h : IsPBasis (q+1) t) (r : B) (j : ι) :
    pBasisCoeff h (r * t j) = fun α =>
      if α j = 0 then pBasisCoeff h r ((rotateExponent j).symm α) * t j else pBasisCoeff h r ((rotateExponent j).symm α) := by
  apply pBasisCoeff_eq_of_eq_sum
  conv_lhs => rw [eq_sum_pBasisCoeff_pow_mul_monomial h r]
  rw [Finset.sum_mul]
  exact Fintype.sum_equiv (rotateExponent j) _ _ (fun β => by
    simp only [Equiv.symm_apply_apply]; exact pow_mul_monomial_mul_eq_rotateExponent t j _ β)

theorem pBasisCoeff_mem_span [Fact (q+1).Prime] [CharP B (q+1)] (h : IsPBasis (q+1) t) (J : Finset ι) {x : B}
    (hx : x ∈ Ideal.span (t '' (J : Set ι))) (α : ι → Fin (q+1)) (hα : ∀ j ∈ J, α j = 0) :
    pBasisCoeff h x α ∈ Ideal.span (t '' (J : Set ι)) := by
  have key : ∀ r, pBasisCoeff h (r * x) α ∈ Ideal.span (t '' (J : Set ι)) := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      intro r
      rw [pBasisCoeff_mul h r j]
      dsimp only
      rw [if_pos (hα j hj)]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
    | zero => intro r; rw [mul_zero, pBasisCoeff_zero]; exact Ideal.zero_mem _
    | add y z _ _ hy hz => intro r; rw [mul_add, pBasisCoeff_add]; exact Ideal.add_mem _ (hy r) (hz r)
    | smul a y _ hy => intro r; rw [smul_eq_mul, ← mul_assoc]; exact hy (r * a)
  simpa using key 1

end

section

variable {B : Type*} [CommRing B] {ι : Type*} [Fintype ι] [DecidableEq ι]

def extendByZero {p : ℕ} [NeZero p] (J : Finset ι) (γ : {i // i ∉ J} → Fin p) : ι → Fin p :=
  fun i => if hi : i ∈ J then 0 else γ ⟨i, hi⟩

variable {p : ℕ} [NeZero p] (J : Finset ι)

theorem extendByZero_injective : Function.Injective (extendByZero (p := p) J) := by
  intro γ γ' h; funext i
  have := congrFun h i.1
  simpa [extendByZero, i.2] using this

theorem extendByZero_apply_of_mem {γ : {i // i ∉ J} → Fin p} {j : ι} (hj : j ∈ J) : extendByZero J γ j = 0 := by
  simp [extendByZero, hj]

theorem extendByZero_val (γ : {i // i ∉ J} → Fin p) (i : {i // i ∉ J}) : extendByZero J γ i.1 = γ i := by
  simp [extendByZero, i.2]

theorem eq_extendByZero_of_eq_zero_on {α : ι → Fin p} (hα : ∀ j ∈ J, α j = 0) : α = extendByZero J (fun i => α i.1) := by
  funext i; by_cases hi : i ∈ J
  · simp [extendByZero, hi, hα i hi]
  · simp [extendByZero, hi]

theorem monomial_extendByZero (t : ι → B) (γ : {i // i ∉ J} → Fin p) :
    monomial t (extendByZero J γ) = monomial (fun i : {i // i ∉ J} => t i) γ := by
  unfold monomial
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ J)]
  rw [Finset.prod_eq_one (fun (i : {x // x ∈ J}) _ => by simp [extendByZero, i.2]), one_mul]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [extendByZero_val]

theorem monomial_mem_span_of_ne_zero {t : ι → B} {α : ι → Fin p} {j : ι} (hj : j ∈ J) (hα : α j ≠ 0) :
    monomial t α ∈ Ideal.span (t '' (J : Set ι)) := by
  have hn : (α j : ℕ) ≠ 0 := by
    intro h0; apply hα; ext; simpa using h0
  obtain ⟨k, hk⟩ := (dvd_pow_self (t j) hn).trans (Finset.dvd_prod_of_mem (fun i => t i ^ (α i : ℕ)) (Finset.mem_univ j))
  unfold monomial; rw [hk]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)

theorem mk_sum_pow_mul_monomial_extendByZero (t : ι → B) (c' : ({i // i ∉ J} → Fin p) → B) :
    Ideal.Quotient.mk (Ideal.span (t '' (J : Set ι))) (∑ γ, c' γ ^ p * monomial t (extendByZero J γ)) =
      ∑ γ, Ideal.Quotient.mk (Ideal.span (t '' (J : Set ι))) (c' γ) ^ p *
        monomial (fun i : {i // i ∉ J} => Ideal.Quotient.mk (Ideal.span (t '' (J : Set ι))) (t i)) γ := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  rw [map_mul, map_pow, monomial_extendByZero]
  simp [monomial, map_prod, map_pow]

theorem pBasisCoeff_sum_extendByZero {t : ι → B} (h : IsPBasis p t) (c' : ({i // i ∉ J} → Fin p) → B) (γ : {i // i ∉ J} → Fin p) :
    pBasisCoeff h (∑ γ, c' γ ^ p * monomial t (extendByZero J γ)) (extendByZero J γ) = c' γ := by
  classical
  let e : (ι → Fin p) → B := fun α => if hα : ∀ j ∈ J, α j = 0 then c' (fun i => α i.1) else 0
  have he : ∀ γ, e (extendByZero J γ) = c' γ := by
    intro γ
    simp only [e, dif_pos (fun j hj => extendByZero_apply_of_mem J hj), extendByZero_val]
  have hy : (∑ γ, c' γ ^ p * monomial t (extendByZero J γ)) = ∑ α, e α ^ p * monomial t α := by
    apply Fintype.sum_of_injective (extendByZero J) (extendByZero_injective J)
    · intro α hα
      have : ¬ ∀ j ∈ J, α j = 0 := fun h' => hα ⟨_, (eq_extendByZero_of_eq_zero_on J h').symm⟩
      simp only [e, dif_neg this, zero_pow (NeZero.ne p), zero_mul]
    · intro γ; rw [he]
  rw [pBasisCoeff_eq_of_eq_sum h hy, he]

end

section

variable {B : Type*} [CommRing B] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isPBasis_quotient_span {p : ℕ} [Fact p.Prime] [CharP B p] {t : ι → B} (h : IsPBasis p t) (J : Finset ι) :
    IsPBasis p (fun i : {i // i ∉ J} => Ideal.Quotient.mk (Ideal.span (t '' (J : Set ι))) (t i)) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm⟩
  intro a'
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  refine ⟨fun γ => Ideal.Quotient.mk _ (pBasisCoeff h a (extendByZero J γ)), ?_, ?_⟩
  · show Ideal.Quotient.mk _ a = _
    conv_lhs => rw [eq_sum_pBasisCoeff_pow_mul_monomial h a]
    rw [map_sum]
    symm
    apply Fintype.sum_of_injective (extendByZero J) (extendByZero_injective J)
    · intro α hα
      have : ¬ ∀ j ∈ J, α j = 0 := fun h' => hα ⟨_, (eq_extendByZero_of_eq_zero_on J h').symm⟩
      push Not at this
      obtain ⟨j, hj, hne⟩ := this
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (monomial_mem_span_of_ne_zero J hj hne), mul_zero]
    · intro γ
      rw [map_mul, map_pow, monomial_extendByZero]
      simp [monomial, map_prod, map_pow]
  · intro cb hcb
    funext γ
    let c' := fun γ => (Ideal.Quotient.mk_surjective (I := Ideal.span (t '' (J : Set ι))) (cb γ)).choose
    have hc' : ∀ γ, Ideal.Quotient.mk _ (c' γ) = cb γ := fun γ =>
      (Ideal.Quotient.mk_surjective (I := Ideal.span (t '' (J : Set ι))) (cb γ)).choose_spec
    have hy : Ideal.Quotient.mk (Ideal.span (t '' (J : Set ι))) (∑ γ, c' γ ^ (q+1) * monomial t (extendByZero J γ)) =
        Ideal.Quotient.mk _ a := by
      rw [mk_sum_pow_mul_monomial_extendByZero, hcb]
      simp only [hc']
    have hmem := Ideal.Quotient.eq.1 hy.symm
    have := pBasisCoeff_mem_span h J hmem (extendByZero J γ) (fun j hj => extendByZero_apply_of_mem J hj)
    rw [pBasisCoeff_sub, Pi.sub_apply, pBasisCoeff_sum_extendByZero] at this
    rw [← hc' γ]
    exact (Ideal.Quotient.eq.2 this).symm

theorem isPBasisOfRing_quotient_span {B : Type*} [CommRing B] {p : ℕ} [Fact p.Prime] [CharP B p] {n : ℕ} {t : Fin n → B}
    (h : IsPBasisOfRing p t) (J : Finset (Fin n)) {m : ℕ} (e : Fin m ≃ {i // i ∉ J}) :
    IsPBasisOfRing p (fun k => Ideal.Quotient.mk (Ideal.span (t '' (J : Set (Fin n)))) (t (e k))) :=
  (isPBasis_quotient_span ((isPBasisOfRing_iff_isPBasis p t).1 h) J).comp_equiv e

end

section

theorem IsPBasis.map_ringEquiv {A A' : Type*} [CommRing A] [CommRing A'] {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ι → A} (f : A ≃+* A') (h : IsPBasis p t) : IsPBasis p (fun i => f (t i)) := by
  have hm : ∀ α : ι → Fin p, monomial (fun i => f (t i)) α = f (monomial t α) := fun α => by
    simp [monomial, map_prod, map_pow]
  intro a'
  obtain ⟨c, hc, hu⟩ := h (f.symm a')
  refine ⟨fun α => f (c α), ?_, ?_⟩
  · show a' = _
    rw [← f.apply_symm_apply a', hc, map_sum]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [map_mul, map_pow, hm]
  · intro c' hc'
    have h1 : f.symm a' = ∑ α, (f.symm (c' α)) ^ p * monomial t α := by
      rw [hc', map_sum]; refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [map_mul, map_pow, hm, f.symm_apply_apply]
    have := hu _ h1
    funext α; rw [← this]; simp

theorem IsPBasis.of_subsingleton {A : Type*} [CommRing A] [Subsingleton A] {p : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (t : ι → A) : IsPBasis p t :=
  fun _ => ⟨0, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type w} [CommRing S]

noncomputable def primeCoordinateIdeal (C : StrictLogChart p n S) (I : Finset (Fin n)) : Ideal S :=
  Ideal.span {(p : S)} ⊔ Ideal.span (C.coord '' (I : Set (Fin n)))

theorem isPBasisOfRing_quotient_primeCoordinateIdeal (C : StrictLogChart p n S) (I : Finset (Fin n)) {m : ℕ} (e : Fin m ≃ {i // i ∉ I}) :
    IsPBasisOfRing p (fun k => Ideal.Quotient.mk (primeCoordinateIdeal C I) (C.coord (e k))) := by
  by_cases hnt : Nontrivial (S ⧸ primeCoordinateIdeal C I)
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact IsPBasis.of_subsingleton _
  set P0 : Ideal S := Ideal.span {(p : S)}
  set Jt : Ideal S := Ideal.span (C.coord '' (I : Set (Fin n)))
  have hP0 : P0 ≠ ⊤ := fun h => (Ideal.Quotient.nontrivial_iff.1 hnt) (top_le_iff.1 (h ▸ le_sup_left))
  have : Nontrivial (S ⧸ P0) := Ideal.Quotient.nontrivial_iff.2 hP0
  have : CharP (S ⧸ P0) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (Ideal.Quotient.mk P0)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
  have hb : IsPBasisOfRing p (fun i => Ideal.Quotient.mk P0 (C.coord i)) := C.fpair.2.2
  have hq := isPBasisOfRing_quotient_span hb I e
  have heq : Ideal.span ((fun i => Ideal.Quotient.mk P0 (C.coord i)) '' (I : Set (Fin n))) =
      Jt.map (Ideal.Quotient.mk P0) := by
    rw [Ideal.map_span, Set.image_image]
  let f := (Ideal.quotEquivOfEq heq).trans (DoubleQuot.quotQuotEquivQuotSup P0 Jt)
  have hf := IsPBasis.map_ringEquiv f hq
  have hfun : (fun k => Ideal.Quotient.mk (primeCoordinateIdeal C I) (C.coord (e k))) =
      fun k => f (Ideal.Quotient.mk _ (Ideal.Quotient.mk P0 (C.coord (e k)))) := by
    funext k
    simp only [f, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
    exact (DoubleQuot.quotQuotEquivQuotSup_quotQuotMk P0 Jt (C.coord (e k))).symm
  rw [hfun]; exact hf

theorem isRegularLocalRing_localization_quotient_primeCoordinateIdeal (hK : KunzRegularity.{w} p) (C : StrictLogChart p n S) (I : Finset (Fin n)) (P : Ideal (S ⧸ primeCoordinateIdeal C I))
    [hP : P.IsPrime] : IsRegularLocalRing (Localization.AtPrime P) := by
  have := C.noeth
  have : Nontrivial (S ⧸ primeCoordinateIdeal C I) := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hP.ne_top (Subsingleton.elim _ _)
  have : CharP (S ⧸ primeCoordinateIdeal C I) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (Ideal.Quotient.mk _)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
  exact hK _ _ _ (isPBasisOfRing_quotient_primeCoordinateIdeal C I (Fintype.equivFin {i // i ∉ I}).symm) P

theorem monomial_mem_span_coord (C : StrictLogChart p n S) (I : Finset (Fin n)) (hI : ∃ i ∈ I, 1 ≤ C.α i) :
    C.monomial ∈ Ideal.span (C.coord '' (I : Set (Fin n))) := by
  obtain ⟨i, hi, hα⟩ := hI
  obtain ⟨k, hk⟩ := (dvd_pow_self (C.coord i) (by omega : C.α i ≠ 0)).trans
    (Finset.dvd_prod_of_mem (fun j => C.coord j ^ C.α j) (Finset.mem_univ i))
  rw [StrictLogChart.monomial, hk]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)

theorem span_definingEquation_sup_span_coord_eq (C : StrictLogChart p n S) (I : Finset (Fin n)) (hI : ∃ i ∈ I, 1 ≤ C.α i) :
    Ideal.span {C.definingEquation p} ⊔ Ideal.span (C.coord '' (I : Set (Fin n))) = primeCoordinateIdeal C I := by
  have hx := monomial_mem_span_coord C I hI
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem, StrictLogChart.definingEquation]
    exact sub_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ hx))
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    have : (p : S) = C.definingEquation p + C.monomial * C.g := by rw [StrictLogChart.definingEquation]; ring
    rw [this]
    exact add_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ hx))

end

section

variable {B : Type*} [CommRing B] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} {t : ι → B}

theorem eq_zero_of_pow_eq_zero_of_isPBasis [NeZero p] (h : IsPBasis p t) (a : B) (ha : a ^ p = 0) : a = 0 := by
  have h1 : a ^ p = ∑ α : ι → Fin p, (if α = 0 then a else 0) ^ p * monomial t α := by
    rw [Finset.sum_eq_single 0]
    · simp [monomial]
    · intro β _ hβ; simp [hβ, zero_pow (NeZero.ne p)]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have := congrFun (pBasisCoeff_eq_of_eq_sum h h1) (0 : ι → Fin p)
  rw [ha, pBasisCoeff_zero] at this
  simpa using this.symm

theorem eq_zero_of_mul_eq_zero_of_isPBasis [Fact p.Prime] [CharP B p] (h : IsPBasis p t) (i : ι) (b : B) (hb : t i * b = 0) : b = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm⟩
  have hq : 1 ≤ q := by have := (Fact.out : (q+1).Prime).two_le; omega
  have hc : pBasisCoeff h (b * t i) = 0 := by rw [mul_comm, hb, pBasisCoeff_zero]
  have hz : ∀ β : ι → Fin (q+1), β i ≠ Fin.last q → pBasisCoeff h b β = 0 := by
    intro β hβ
    have := congrFun (pBasisCoeff_mul h b i) (rotateExponent i β)
    rw [hc] at this
    have hne : rotateExponent i β i ≠ 0 := by
      rw [rotateExponent_self]; intro h0
      exact hβ ((finRotate (q+1)).injective (h0.trans (finRotate_last).symm))
    simp only [if_neg hne, Equiv.symm_apply_apply, Pi.zero_apply] at this
    exact this.symm
  have hdvd : t i ∣ b := by
    rw [eq_sum_pBasisCoeff_pow_mul_monomial h b]
    apply Finset.dvd_sum; intro β _
    by_cases hβ : β i = Fin.last q
    · apply Dvd.dvd.mul_left
      have hn : (β i : ℕ) ≠ 0 := by rw [hβ, Fin.val_last]; omega
      exact (dvd_pow_self (t i) hn).trans (Finset.dvd_prod_of_mem (fun j => t j ^ (β j : ℕ)) (Finset.mem_univ i))
    · rw [hz β hβ, zero_pow (by omega), zero_mul]; exact dvd_zero _
  obtain ⟨b', rfl⟩ := hdvd
  apply eq_zero_of_pow_eq_zero_of_isPBasis h
  have h2 : (t i * b') ^ 2 = 0 := by
    calc (t i * b') ^ 2 = b' * (t i * (t i * b')) := by ring
      _ = 0 := by rw [hb, mul_zero]
  calc (t i * b') ^ (q+1) = (t i * b') ^ 2 * (t i * b') ^ (q - 1) := by rw [← pow_add]; congr 1; omega
    _ = 0 := by rw [h2, zero_mul]

theorem isSMulRegular_of_isPBasis [Fact p.Prime] [CharP B p] (h : IsPBasis p t) (i : ι) : IsSMulRegular B (t i) := by
  intro x y hxy
  have : t i * (x - y) = 0 := by
    simp only [smul_eq_mul] at hxy; rw [mul_sub, hxy, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_mul_eq_zero_of_isPBasis h i _ this)

end

section

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type w} [CommRing S]

theorem isSMulRegular_coord_quotient_primeCoordinateIdeal (C : StrictLogChart p n S) (J : Finset (Fin n)) {i : Fin n} (hi : i ∉ J) :
    IsSMulRegular (S ⧸ primeCoordinateIdeal C J) (Ideal.Quotient.mk (primeCoordinateIdeal C J) (C.coord i)) := by
  by_cases hnt : Nontrivial (S ⧸ primeCoordinateIdeal C J)
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    intro x y _; exact Subsingleton.elim _ _
  have : CharP (S ⧸ primeCoordinateIdeal C J) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (Ideal.Quotient.mk _)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
  let e := (Fintype.equivFin {i // i ∉ J}).symm
  have h := (isPBasisOfRing_iff_isPBasis p _).1 (isPBasisOfRing_quotient_primeCoordinateIdeal C J e)
  have := isSMulRegular_of_isPBasis h ((Fintype.equivFin {i // i ∉ J}) ⟨i, hi⟩)
  simpa [e] using this

end

end PBasisCoefficients
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
