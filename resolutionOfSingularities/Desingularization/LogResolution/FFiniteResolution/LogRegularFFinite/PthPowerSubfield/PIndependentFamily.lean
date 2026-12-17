import Mathlib
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

section
variable {p : ℕ} {A : Type*} [CommRing A]

def pMonomialSumSet (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → A) : Set A :=
  {x | ∃ a : (ι → Fin p) → A, x = ∑ I, pMonomial p t I * a I ^ p}

variable [hp : Fact p.Prime] [CharP A p] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → A)

theorem zero_mem_pMonomialSumSet : (0 : A) ∈ pMonomialSumSet p t :=
  ⟨0, by simp [zero_pow hp.out.ne_zero]⟩

theorem add_mem_pMonomialSumSet {x y : A} (hx : x ∈ pMonomialSumSet p t) (hy : y ∈ pMonomialSumSet p t) : x + y ∈ pMonomialSumSet p t := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  refine ⟨a + b, ?_⟩
  simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]

theorem neg_mem_pMonomialSumSet {x : A} (hx : x ∈ pMonomialSumSet p t) : -x ∈ pMonomialSumSet p t := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨-a, ?_⟩
  have hneg : ∀ c : A, (-c) ^ p = -(c ^ p) := fun c => by
    rw [neg_pow, neg_one_pow_char A p, neg_one_mul]
  simp only [Pi.neg_apply, hneg, mul_neg, Finset.sum_neg_distrib]

theorem mul_pow_mem_pMonomialSumSet {x : A} (hx : x ∈ pMonomialSumSet p t) (c : A) : x * c ^ p ∈ pMonomialSumSet p t := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨fun I => a I * c, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_pow]; ring

theorem pMonomial_zero : pMonomial p t 0 = 1 := by simp [pMonomial]

theorem pow_char_mem_pMonomialSumSet (c : A) : c ^ p ∈ pMonomialSumSet p t := by
  refine ⟨fun I => if I = 0 then c else 0, ?_⟩
  rw [Finset.sum_eq_single (0 : ι → Fin p)]
  · simp [pMonomial_zero]
  · intro I _ hI; simp [hI, zero_pow hp.out.ne_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem one_mem_pMonomialSumSet : (1 : A) ∈ pMonomialSumSet p t := by simpa using pow_char_mem_pMonomialSumSet t (1 : A)

theorem family_mul_mem_pMonomialSumSet (i : ι) {x : A} (hx : x ∈ pMonomialSumSet p t) : t i * x ∈ pMonomialSumSet p t := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨a, rfl⟩ := hx
  have h2 : 2 ≤ p := hp.out.two_le
  let σ : (ι → Fin p) ≃ (ι → Fin p) := Equiv.addRight (Pi.single i (1 : Fin p))
  have hval1 : ((1 : Fin p) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have key : ∀ I : ι → Fin p, t i * pMonomial p t I =
      pMonomial p t (σ I) * (if ((I i : ℕ) + 1 = p) then t i else 1) ^ p := by
    intro I
    have hσ : ∀ j, j ≠ i → σ I j = I j := fun j hj => by
      simp [σ, hj]
    have hσi : ((σ I i : Fin p) : ℕ) = if (I i : ℕ) + 1 = p then 0 else (I i : ℕ) + 1 := by
      simp only [σ, Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same]
      rw [Fin.val_add, hval1]
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by have := (I i).isLt; omega)
    unfold pMonomial
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => t j ^ ((σ I j : Fin p) : ℕ)) (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, t j ^ ((σ I j : Fin p) : ℕ) =
        ∏ j ∈ Finset.univ.erase i, t j ^ ((I j : Fin p) : ℕ) :=
      Finset.prod_congr rfl fun j hj => by rw [hσ j (Finset.ne_of_mem_erase hj)]
    rw [hrest, hσi]
    split_ifs with h
    · rw [pow_zero, one_mul, show t i * (t i ^ ((I i : Fin p) : ℕ) * ∏ x ∈ Finset.univ.erase i, t x ^ ((I x : Fin p) : ℕ))
          = (∏ x ∈ Finset.univ.erase i, t x ^ ((I x : Fin p) : ℕ)) * t i ^ ((I i : ℕ) + 1) by ring, h]
    · rw [one_pow, mul_one, pow_succ]; ring
  refine ⟨fun J => (if (((σ.symm J) i : ℕ) + 1 = p) then t i else 1) * a (σ.symm J), ?_⟩
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv σ _ _ (fun I => ?_)
  simp only [Equiv.symm_apply_apply]
  rw [← mul_assoc, key, mul_pow]; ring

theorem family_pow_mul_mem_pMonomialSumSet (i : ι) (n : ℕ) {x : A} (hx : x ∈ pMonomialSumSet p t) : t i ^ n * x ∈ pMonomialSumSet p t := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', mul_assoc]; exact family_mul_mem_pMonomialSumSet t i ih

theorem pMonomial_mul_mem_pMonomialSumSet (I : ι → Fin p) {x : A} (hx : x ∈ pMonomialSumSet p t) : pMonomial p t I * x ∈ pMonomialSumSet p t := by
  unfold pMonomial
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using hx
  | insert j s hj ih => rw [Finset.prod_insert hj, mul_assoc]; exact family_pow_mul_mem_pMonomialSumSet t j _ ih

theorem sum_mem_pMonomialSumSet {κ : Type*} (s : Finset κ) (f : κ → A) (h : ∀ k ∈ s, f k ∈ pMonomialSumSet p t) :
    ∑ k ∈ s, f k ∈ pMonomialSumSet p t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_pMonomialSumSet t
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact add_mem_pMonomialSumSet t (h j (Finset.mem_insert_self _ _)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem mul_mem_pMonomialSumSet {x y : A} (hx : x ∈ pMonomialSumSet p t) (hy : y ∈ pMonomialSumSet p t) : x * y ∈ pMonomialSumSet p t := by
  obtain ⟨b, rfl⟩ := hy
  rw [Finset.mul_sum]
  refine sum_mem_pMonomialSumSet t _ _ fun I _ => ?_
  rw [← mul_assoc, mul_comm x]
  exact mul_pow_mem_pMonomialSumSet t (pMonomial_mul_mem_pMonomialSumSet t I hx) _

theorem mem_pMonomialSumSet (i : ι) : t i ∈ pMonomialSumSet p t := by simpa using family_mul_mem_pMonomialSumSet t i (one_mem_pMonomialSumSet t)

theorem subring_closure_subset_pMonomialSumSet :
    (Subring.closure (Set.range (fun x : A => x ^ p) ∪ Set.range t) : Set A) ⊆ pMonomialSumSet p t := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | ⟨i, rfl⟩
    · exact pow_char_mem_pMonomialSumSet t c
    · exact mem_pMonomialSumSet t i
  | zero => exact zero_mem_pMonomialSumSet t
  | one => exact one_mem_pMonomialSumSet t
  | add x y _ _ hx hy => exact add_mem_pMonomialSumSet t hx hy
  | neg x _ hx => exact neg_mem_pMonomialSumSet t hx
  | mul x y _ _ hx hy => exact mul_mem_pMonomialSumSet t hx hy

theorem pMonomial_mem_subring (S : Subring A) (ht : ∀ i, t i ∈ S) (I : ι → Fin p) : pMonomial p t I ∈ S :=
  Subring.prod_mem _ fun i _ => Subring.pow_mem _ (ht i) _

theorem mem_subring_of_mem_pMonomialSumSet (S : Subring A) (ht : ∀ i, t i ∈ S) (hS : ∀ c : A, c ^ p ∈ S) {x : A}
    (hx : x ∈ pMonomialSumSet p t) : x ∈ S := by
  obtain ⟨a, rfl⟩ := hx
  exact Subring.sum_mem _ fun I _ => Subring.mul_mem _ (pMonomial_mem_subring t S ht I) (hS _)

end

section
variable {p : ℕ} {R : Type*} [CommRing R]

def consFamily {ι : Type} (x : R) (t : ι → R) : Option ι → R := fun o => Option.elim o x t

def consExponent {ι : Type} (k : Fin p) (J : ι → Fin p) : Option ι → Fin p := fun o => Option.elim o k J

theorem sum_pMonomial_consFamily {ι : Type} [Fintype ι] [DecidableEq ι] (x : R) (t : ι → R)
    (a : (Option ι → Fin p) → R) :
    ∑ I, pMonomial p (consFamily x t) I * a I ^ p =
      ∑ k : Fin p, x ^ (k : ℕ) * ∑ J, pMonomial p t J * a (consExponent k J) ^ p := by
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv Equiv.piOptionEquivProd _ _ (fun I => ?_)
  have hI : I = consExponent (I none) (fun i => I (some i)) := by
    funext o; cases o <;> rfl
  simp only [Equiv.piOptionEquivProd_apply]
  conv_lhs => rw [hI]
  simp only [pMonomial, Fintype.prod_option, consFamily, consExponent, Option.elim]
  ring

theorem sum_pMonomial_comp_equiv {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (t : ι' → R) (a : (ι → Fin p) → R) :
    ∑ I, pMonomial p (t ∘ e) I * a I ^ p = ∑ J, pMonomial p t J * a (fun i => J (e i)) ^ p := by
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ (fun I => ?_)
  have h1 : pMonomial p (t ∘ e) I = pMonomial p t (e.arrowCongr (Equiv.refl _) I) := by
    unfold pMonomial
    rw [← e.prod_comp]
    simp [Equiv.arrowCongr_apply]
  rw [h1]
  congr 3
  funext i
  simp [Equiv.arrowCongr_apply]

theorem isPIndependent_comp_equiv {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    {t : ι' → R} (ht : IsPIndependent p t) : IsPIndependent p (t ∘ e) := by
  intro a ha I
  rw [sum_pMonomial_comp_equiv] at ha
  have := ht _ ha (fun j => I (e.symm j))
  simpa using this

end

section
variable {p : ℕ} {κ : Type*} [Field κ] [hp : Fact p.Prime] [CharP κ p]

theorem pow_mem_pMonomialSumSet_of_mem {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → κ) {x : κ} (hx : x ∈ pMonomialSumSet p t) (n : ℕ) :
    x ^ n ∈ pMonomialSumSet p t := by
  induction n with
  | zero => simpa using one_mem_pMonomialSumSet t
  | succ n ih => rw [pow_succ]; exact mul_mem_pMonomialSumSet t ih hx

theorem subfield_closure_subset_pMonomialSumSet {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → κ) :
    (Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range t) : Set κ) ⊆ pMonomialSumSet p t := by
  intro x hx
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | ⟨i, rfl⟩
    · exact pow_char_mem_pMonomialSumSet t c
    · exact mem_pMonomialSumSet t i
  | one => exact one_mem_pMonomialSumSet t
  | add x y _ _ hx hy => exact add_mem_pMonomialSumSet t hx hy
  | neg x _ hx => exact neg_mem_pMonomialSumSet t hx
  | mul x y _ _ hx hy => exact mul_mem_pMonomialSumSet t hx hy
  | inv x _ hx =>
    by_cases h0 : x = 0
    · rw [h0, inv_zero]; exact zero_mem_pMonomialSumSet t
    have e : x⁻¹ = x ^ (p - 1) * x⁻¹ ^ p := by
      have hpx : x ^ p = x ^ (p - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      rw [inv_pow, hpx, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]
    rw [e]; exact mul_pow_mem_pMonomialSumSet t (pow_mem_pMonomialSumSet_of_mem t hx _) _

theorem mem_subfield_closure_of_mem_pMonomialSumSet {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → κ) {x : κ} (hx : x ∈ pMonomialSumSet p t) :
    x ∈ Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range t) :=
  mem_subring_of_mem_pMonomialSumSet t (Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range t)).toSubring
    (fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)) (fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)) hx

theorem eq_zero_of_sum_pow_mul_eq_zero_of_not_mem (L : Subfield κ) (w : κ) (hw : w ∉ L) (hwp : w ^ p ∈ L) (A : Fin p → κ) (hA : ∀ k, A k ∈ L)
    (h : ∑ k : Fin p, w ^ (k : ℕ) * A k = 0) : ∀ k, A k = 0 := by
  classical
  open Polynomial in
  have hirr : Irreducible (X ^ p - C (⟨w ^ p, hwp⟩ : L)) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out (fun b hb => hw ?_)
    have hb' : ((b : κ)) ^ p = w ^ p := by
      have := congrArg Subtype.val hb; simpa using this
    have : (b : κ) = w := frobenius_inj κ p hb'
    rw [← this]; exact b.2
  open Polynomial in
  have hmin : X ^ p - C (⟨w ^ p, hwp⟩ : L) = minpoly L w := by
    refine minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C _ hp.out.ne_zero)
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_eq_zero.2 rfl
  open Polynomial in
  let f : L[X] := ∑ k : Fin p, monomial (k : ℕ) (⟨A k, hA k⟩ : L)
  open Polynomial in
  have hf : aeval w f = 0 := by
    simp only [f, map_sum, aeval_monomial]
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]; rfl
  open Polynomial in
  have hcoeff : ∀ k : Fin p, f.coeff k = ⟨A k, hA k⟩ := by
    intro k
    simp only [f, finsetSum_coeff, coeff_monomial_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; rw [if_neg (fun e => hj (Fin.ext e))]
    · simp
  open Polynomial in
  have hf0 : f = 0 := by
    by_contra hne
    have hdvd := minpoly.dvd L w hf
    rw [← hmin] at hdvd
    have hle := natDegree_le_of_dvd hdvd hne
    rw [natDegree_X_pow_sub_C] at hle
    have hlt : f.natDegree < p := by
      rw [Polynomial.natDegree_lt_iff_degree_lt hne]
      refine (degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe p)).2 fun k _ => ?_
      exact (degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.mpr k.isLt)
    omega
  intro k
  have := hcoeff k
  rw [hf0, Polynomial.coeff_zero] at this
  exact (congrArg Subtype.val this).symm

theorem isPIndependent_consFamily {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → κ) (ht : IsPIndependent p t) (w : κ)
    (hw : w ∉ Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range t)) : IsPIndependent p (consFamily w t) := by
  intro a ha
  rw [sum_pMonomial_consFamily] at ha
  have hA := eq_zero_of_sum_pow_mul_eq_zero_of_not_mem _ w hw (Subfield.subset_closure (Or.inl ⟨w, rfl⟩)) _
    (fun k => mem_subfield_closure_of_mem_pMonomialSumSet t ⟨fun J => a (consExponent k J), rfl⟩) ha
  intro I
  have hI : I = consExponent (I none) (fun i => I (some i)) := by
    funext o; cases o <;> rfl
  rw [hI]
  exact ht _ (hA (I none)) _

def optionEquivInsert {ι : Type} [DecidableEq ι] (s : Finset ι) (j : ι) (hj : j ∉ s) :
    Option s ≃ (insert j s : Finset ι) where
  toFun o := Option.elim o ⟨j, Finset.mem_insert_self _ _⟩ (fun x => ⟨x, Finset.mem_insert_of_mem x.2⟩)
  invFun y := if h : (y : ι) = j then none else some ⟨y, (Finset.mem_insert.1 y.2).resolve_left h⟩
  left_inv o := by
    cases o with
    | none => simp
    | some x =>
      have : (x : ι) ≠ j := fun h => hj (h ▸ x.2)
      simp [this]
  right_inv y := by
    by_cases h : (y : ι) = j
    · simp only [h, dite_true, Option.elim]; exact Subtype.ext h.symm
    · simp [h]

theorem isPIndependent_empty {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → κ) :
    IsPIndependent p (fun i : (∅ : Finset ι) => z i) := by
  intro a ha I
  have hsub : ∀ J : (∅ : Finset ι) → Fin p, J = I := fun J => funext fun i => (Finset.notMem_empty (i : ι) i.2).elim
  rw [Finset.sum_eq_single I (fun J _ hJ => absurd (hsub J) hJ) (fun h => absurd (Finset.mem_univ _) h)] at ha
  have h1 : pMonomial p (fun i : (∅ : Finset ι) => z i) I = 1 := by
    unfold pMonomial; exact Finset.prod_of_isEmpty _
  rw [h1, one_mul] at ha
  exact pow_eq_zero_iff hp.out.ne_zero |>.1 ha

theorem exists_isPIndependent_subset_mem_closure {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → κ) (T : Finset ι) :
    ∃ s ⊆ T, IsPIndependent p (fun i : s => z i) ∧
      ∀ j ∈ T, z j ∈ Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range (fun i : s => z i)) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, isPIndependent_empty z, fun j hj => absurd hj (by simp)⟩
  | insert j T hjT ih =>
    obtain ⟨s, hsT, hind, hcl⟩ := ih
    by_cases hz : z j ∈ Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range (fun i : s => z i))
    · refine ⟨s, hsT.trans (Finset.subset_insert _ _), hind, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.1 hj' with rfl | h
      · exact hz
      · exact hcl j' h
    · have hjs : j ∉ s := fun h => hjT (hsT h)
      let e := optionEquivInsert s j hjs
      have hcomp : (fun i : (insert j s : Finset ι) => z i) ∘ e = consFamily (z j) (fun i : s => z i) := by
        funext o; cases o <;> rfl
      have hind' : IsPIndependent p ((fun i : (insert j s : Finset ι) => z i) ∘ e) := by
        rw [hcomp]; exact isPIndependent_consFamily _ hind _ hz
      have hind'' := isPIndependent_comp_equiv e.symm hind'
      have hmono : Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range (fun i : s => z i)) ≤
          Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range (fun i : (insert j s : Finset ι) => z i)) := by
        refine Subfield.closure_mono (Set.union_subset_union_right _ ?_)
        rintro _ ⟨i, rfl⟩; exact ⟨⟨i, Finset.mem_insert_of_mem i.2⟩, rfl⟩
      refine ⟨insert j s, Finset.insert_subset_insert _ hsT, ?_, fun j' hj' => ?_⟩
      · have : ((fun i : (insert j s : Finset ι) => z i) ∘ e) ∘ e.symm = fun i : (insert j s : Finset ι) => z i := by
          funext i; simp
        rw [← this]; exact hind''
      · rcases Finset.mem_insert.1 hj' with rfl | h
        · exact Subfield.subset_closure (Or.inr ⟨⟨j', Finset.mem_insert_self _ _⟩, rfl⟩)
        · exact hmono (hcl j' h)

theorem exists_isPIndependent_subfamily_spanning {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → κ)
    (hgen : ∀ x : κ, ∃ a : (ι → Fin p) → κ, x = ∑ I, pMonomial p z I * a I ^ p) :
    ∃ s : Finset ι, IsPIndependent p (fun i : s => z i) ∧
      ∀ x : κ, ∃ a : (s → Fin p) → κ, x = ∑ I, pMonomial p (fun i : s => z i) I * a I ^ p := by
  obtain ⟨s, -, hind, hcl⟩ := exists_isPIndependent_subset_mem_closure (p := p) z Finset.univ
  refine ⟨s, hind, fun x => ?_⟩
  have hle : Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range z) ≤
      Subfield.closure (Set.range (fun x : κ => x ^ p) ∪ Set.range (fun i : s => z i)) := by
    rw [Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
    · exact hcl i (Finset.mem_univ _)
  exact subfield_closure_subset_pMonomialSumSet _ (hle (mem_subfield_closure_of_mem_pMonomialSumSet z (hgen x)))

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization
