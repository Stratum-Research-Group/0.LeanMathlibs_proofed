import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
namespace Desingularization.LogResolution.PBasisDegree.PDegree

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Polynomial

variable (p : ℕ) [hp : Fact p.Prime]

section
variable {K : Type*} [Field K] [CharP K p]

theorem relfinrank_closure_insert_eq_of_notMem (A : Subfield K) (hA : frobeniusFieldRange p K ≤ A) (x : K) (hx : x ∉ A) :
    A.relfinrank (Subfield.closure (insert x (A : Set K))) = p := by
  set E := IntermediateField.adjoin A {x}
  have hE : E.toSubfield = Subfield.closure (insert x (A : Set K)) := by
    rw [IntermediateField.adjoin_toSubfield]
    congr 1
    ext y
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_insert_iff, SetLike.mem_coe]
    constructor
    · rintro (⟨a, rfl⟩ | rfl)
      · exact Or.inr a.2
      · exact Or.inl rfl
    · rintro (rfl | hy)
      · exact Or.inr rfl
      · exact Or.inl ⟨⟨y, hy⟩, rfl⟩
  have hAB : A ≤ E.toSubfield := fun y hy => E.algebraMap_mem ⟨y, hy⟩
  rw [← hE, Subfield.relfinrank_eq_finrank_of_le hAB]
  have hext : Subfield.extendScalars hAB = E := by ext y; exact Iff.rfl
  rw [hext]
  set a : A := ⟨x ^ p, hA (pow_mem_frobeniusFieldRange p x)⟩
  have hmon : (X ^ p - C a : A[X]).Monic := monic_X_pow_sub_C a hp.out.ne_zero
  have ha : algebraMap A K a = x ^ p := rfl
  have haev : aeval x (X ^ p - C a : A[X]) = 0 := by simp [ha]
  have hirr : Irreducible (X ^ p - C a : A[X]) := by
    apply X_pow_sub_C_irreducible_of_prime hp.out
    intro b hb
    apply hx
    have h1 : (b : K) ^ p = x ^ p := by
      have := congrArg (fun z : A => (z : K)) hb; simpa [a] using this
    have hbx : (b : K) = x := frobenius_inj K p (by simpa [frobenius_def] using h1)
    rw [← hbx]; exact b.2
  have hint : IsIntegral A x := ⟨_, hmon, by simpa [aeval_def] using haev⟩
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr haev hmon,
    natDegree_X_pow_sub_C]

theorem relfinrank_closure_union_eq_pow_card [DecidableEq K] (S : Finset K)
    (hmin : ∀ x ∈ S, x ∉ Subfield.closure ((frobeniusFieldRange p K : Set K) ∪ ↑(S.erase x))) :
    ∀ T ⊆ S, (frobeniusFieldRange p K).relfinrank (Subfield.closure ((frobeniusFieldRange p K : Set K) ∪ ↑T)) = p ^ T.card := by
  classical
  intro T hT
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, Set.union_empty, Subfield.closure_eq, Subfield.relfinrank_self,
      Finset.card_empty, pow_zero]
  | insert a T haT ih =>
    have hTS : T ⊆ S := (Finset.subset_insert a T).trans hT
    have haS : a ∈ S := hT (Finset.mem_insert_self a T)
    set B := Subfield.closure ((frobeniusFieldRange p K : Set K) ∪ ↑T)
    have hFB : frobeniusFieldRange p K ≤ B := fun y hy => Subfield.subset_closure (Or.inl hy)
    have hC : Subfield.closure ((frobeniusFieldRange p K : Set K) ∪ ↑(insert a T)) =
        Subfield.closure (insert a (B : Set K)) := by
      apply le_antisymm
      · rw [Subfield.closure_le]
        rintro y (hy | hy)
        · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (hFB hy))
        · rw [Finset.coe_insert] at hy
          rcases hy with rfl | hy
          · exact Subfield.subset_closure (Set.mem_insert _ _)
          · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Subfield.subset_closure (Or.inr hy)))
      · rw [Subfield.closure_le]
        rintro y (rfl | hy)
        · exact Subfield.subset_closure (Or.inr (by simp))
        · refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) hy
          intro z hz; simp only [Finset.coe_insert]; exact Set.mem_insert_of_mem _ hz
    have haB : a ∉ B := by
      intro h
      apply hmin a haS
      refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) h
      intro y hy
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
      exact ⟨hTS hy, fun h => haT (h ▸ hy)⟩
    have hBC : B ≤ Subfield.closure (insert a (B : Set K)) :=
      fun y hy => Subfield.subset_closure (Set.mem_insert_of_mem _ hy)
    rw [hC, ← Subfield.relfinrank_mul_relfinrank hFB hBC, ih hTS, relfinrank_closure_insert_eq_of_notMem p B hFB a haB,
      Finset.card_insert_of_notMem haT, pow_succ]

theorem exists_finset_closure_frobeniusFieldRange_union_eq_top [FiniteDimensional (frobeniusFieldRange p K) K] :
    ∃ S : Finset K, Subfield.closure ((frobeniusFieldRange p K : Set K) ∪ ↑S) = ⊤ := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := frobeniusFieldRange p K) (M := K)
  refine ⟨s, top_unique fun y hyt => ?_⟩
  clear hyt
  have hy : y ∈ Submodule.span (frobeniusFieldRange p K) (s : Set K) := hs ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem z hz => exact Subfield.subset_closure (Or.inr hz)
  | zero => exact zero_mem _
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | smul c z _ h => exact mul_mem (Subfield.subset_closure (Or.inl c.2)) h

def pCombinationSubfield {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K) : Subfield K :=
  { pCombinationSubring p t with
    inv_mem' := by
      intro x hx
      show x⁻¹ ∈ pCombinationSubring p t
      have hx' : x ∈ pCombinationSubring p t := hx
      by_cases h0 : x = 0
      · rw [h0, inv_zero]; exact (pCombinationSubring p t).zero_mem
      · obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
        have e : x⁻¹ = x ^ k * x⁻¹ ^ p := by
          rw [hk, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul]
        rw [e]
        exact (pCombinationSubring p t).mul_mem ((pCombinationSubring p t).pow_mem hx' _) (pow_mem_pCombinations p t _) }

theorem mem_pCombinationSubfield_iff {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K) (f : K) :
    f ∈ pCombinationSubfield p t ↔ f ∈ pCombinations p t := Iff.rfl

theorem hasPDegree_of_finrank_eq_pow [FiniteDimensional (frobeniusFieldRange p K) K] (n : ℕ)
    (h : Module.finrank (frobeniusFieldRange p K) K = p ^ n) : HasPDegree p K n := by
  classical
  have hex : ∃ m, ∃ S : Finset K, S.card = m ∧ Subfield.closure ((frobeniusFieldRange p K : Set K) ∪ ↑S) = ⊤ := by
    obtain ⟨S, hS⟩ := exists_finset_closure_frobeniusFieldRange_union_eq_top p (K := K); exact ⟨_, S, rfl, hS⟩
  obtain ⟨S, hSc, hS⟩ := Nat.find_spec hex
  have hmin : ∀ x ∈ S, x ∉ Subfield.closure ((frobeniusFieldRange p K : Set K) ∪ ↑(S.erase x)) := by
    intro x hxS hx
    have htop : Subfield.closure ((frobeniusFieldRange p K : Set K) ∪ ↑(S.erase x)) = ⊤ := by
      rw [eq_top_iff, ← hS, Subfield.closure_le]
      rintro y (hy | hy)
      · exact Subfield.subset_closure (Or.inl hy)
      · by_cases hyx : y = x
        · rw [hyx]; exact hx
        · exact Subfield.subset_closure (Or.inr (by simpa [hyx] using hy))
    have hlt : (S.erase x).card < Nat.find hex := by
      rw [Finset.card_erase_of_mem hxS, hSc]
      have := Finset.card_pos.2 ⟨x, hxS⟩
      omega
    exact Nat.find_min hex hlt ⟨_, rfl, htop⟩
  have hdeg := relfinrank_closure_union_eq_pow_card p S hmin S (subset_refl _)
  rw [hS, Subfield.relfinrank_top_right, h] at hdeg
  have hcard : S.card = n := (Nat.pow_right_injective hp.out.two_le hdeg).symm
  subst hcard
  let t : Fin S.card → K := fun i => (S.equivFin.symm i : K)
  refine ⟨t, ?_⟩
  have hsub : (frobeniusFieldRange p K : Set K) ∪ ↑S ⊆ pCombinationSubfield p t := by
    rintro y (hy | hy)
    · obtain ⟨a, rfl⟩ := (mem_frobeniusFieldRange p).1 hy
      exact (mem_pCombinationSubfield_iff p t _).2 (pow_mem_pCombinations p t a)
    · have : t (S.equivFin ⟨y, hy⟩) = y := by simp [t]
      rw [← this]; exact (mem_pCombinationSubfield_iff p t _).2 (apply_mem_pCombinations p t _)
  have hspan : ∀ f, f ∈ pCombinations p t := by
    intro f
    have hf : f ∈ Subfield.closure ((frobeniusFieldRange p K : Set K) ∪ ↑S) := by rw [hS]; exact Subfield.mem_top f
    exact (mem_pCombinationSubfield_iff p t _).1 (Subfield.closure_le.2 hsub hf)
  have htop := (top_le_span_pMonomial_iff p t).2 hspan
  have hli : LinearIndependent (frobeniusFieldRange p K) (pMonomial p t) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop
      (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, h])
  exact (isPBasis_iff p t).2 ⟨hspan, (linearIndependent_pMonomial_iff p t).1 hli⟩

end

end Desingularization.LogResolution.PBasisDegree.PDegree
