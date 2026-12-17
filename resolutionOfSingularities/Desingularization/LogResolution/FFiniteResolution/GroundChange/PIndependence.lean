import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree
import Desingularization.LogResolution.IsometricExtensions.PBasisOfSubfield
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PIndependentExtension

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable (p : ℕ) [hp : Fact p.Prime]

section
variable {K : Type u} [Field K] [CharP K p]

private theorem isPIndependent_comp_equiv {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    {t : ι → K} (ht : IsPIndependent p t) : IsPIndependent p (t ∘ e) := by
  let ε : (κ → Fin p) ≃ (ι → Fin p) := e.arrowCongr (Equiv.refl _)
  have hm : ∀ J, pMonomial p (t ∘ e) J = pMonomial p t (ε J) := by
    intro J
    show ∏ x, t (e x) ^ (J x : ℕ) = ∏ i, t i ^ ((ε J) i : ℕ)
    exact Fintype.prod_equiv e _ _ (fun x => by simp [ε])
  intro a ha J
  have := ht (fun I => a (ε.symm I)) (by
      rw [← ha]; simp only [hm]
      exact (Fintype.sum_equiv ε.symm _ _ (fun I => by simp)).trans rfl) (ε J)
  simpa using this

private theorem range_pMonomial_comp_equiv {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (t : ι → K) : Set.range (pMonomial p (t ∘ e)) = Set.range (pMonomial p t) := by
  let ε : (κ → Fin p) ≃ (ι → Fin p) := e.arrowCongr (Equiv.refl _)
  have hm : ∀ J, pMonomial p (t ∘ e) J = pMonomial p t (ε J) := by
    intro J
    show ∏ x, t (e x) ^ (J x : ℕ) = ∏ i, t i ^ ((ε J) i : ℕ)
    exact Fintype.prod_equiv e _ _ (fun x => by simp [ε])
  ext z; constructor
  · rintro ⟨J, rfl⟩; exact ⟨ε J, (hm J).symm⟩
  · rintro ⟨I, rfl⟩; exact ⟨ε.symm I, by rw [hm, Equiv.apply_symm_apply]⟩

private theorem isPIndependent_option_elim {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → K} (ht : IsPIndependent p t) {s : K}
    (hs : s ∉ Submodule.span (PBasisComponents.frobeniusFieldRange p K) (Set.range (pMonomial p t))) :
    IsPIndependent p (fun o : Option ι => o.elim s t) := by
  set E := Fintype.equivFin ι
  have ht0 : IsPIndependent p (t ∘ E.symm) := isPIndependent_comp_equiv p E.symm ht
  have hs0 : s ∉ Submodule.span (PBasisComponents.frobeniusFieldRange p K) (Set.range (pMonomial p (t ∘ E.symm))) := by
    rw [range_pMonomial_comp_equiv]; exact hs
  have hc := PBasisComponents.isPIndependent_cons p ht0 hs0
  let G : Option ι ≃ Fin (Fintype.card ι + 1) := (Equiv.optionCongr E).trans (finSuccEquiv _).symm
  have hG : (fun o : Option ι => o.elim s t) = (Fin.cons s (t ∘ E.symm) : Fin (Fintype.card ι + 1) → K) ∘ G := by
    funext o
    cases o with
    | none => simp [G]
    | some i => simp [G]
  rw [hG]
  exact isPIndependent_comp_equiv p G hc

private def optionSumFinEquivSumFinSucc (ι : Type) (j : ℕ) : Option (ι ⊕ Fin j) ≃ ι ⊕ Fin (j + 1) where
  toFun o := match o with
    | none => Sum.inr 0
    | some (Sum.inl i) => Sum.inl i
    | some (Sum.inr k) => Sum.inr k.succ
  invFun z := match z with
    | Sum.inl i => some (Sum.inl i)
    | Sum.inr k => Fin.cases none (fun k => some (Sum.inr k)) k
  left_inv o := by
    rcases o with _ | i | k <;> simp
  right_inv z := by
    rcases z with i | k
    · rfl
    · cases k using Fin.cases <;> simp

private theorem isPIndependent_sum_elim_cons {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → K) {j : ℕ} (y : Fin j → K)
    (h : IsPIndependent p (Sum.elim b y)) {s : K}
    (hs : s ∉ Submodule.span (PBasisComponents.frobeniusFieldRange p K) (Set.range (pMonomial p (Sum.elim b y)))) :
    IsPIndependent p (Sum.elim b (Fin.cons s y : Fin (j + 1) → K)) := by
  have h1 := isPIndependent_option_elim p h hs
  have h2 := isPIndependent_comp_equiv p (optionSumFinEquivSumFinSucc ι j).symm h1
  have he : (fun o : Option (ι ⊕ Fin j) => o.elim s (Sum.elim b y)) ∘ (optionSumFinEquivSumFinSucc ι j).symm =
      Sum.elim b (Fin.cons s y : Fin (j + 1) → K) := by
    funext z
    rcases z with i | k
    · rfl
    · cases k using Fin.cases <;> rfl
  rwa [he] at h2

theorem exists_isPBasis_sumElim_of_isPIndependent [FiniteDimensional (Desingularization.LogResolution.PBasisDegree.PDegree.frobeniusFieldRange p K) K] {n : ℕ}
    (hK : Module.finrank (Desingularization.LogResolution.PBasisDegree.PDegree.frobeniusFieldRange p K) K = p ^ n)
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (b : ι → K) (hb : IsPIndependent p b)
    (hc : Fintype.card ι + Fintype.card κ = n) : ∃ y : κ → K, IsPBasis p (Sum.elim b y) := by
  classical
  have hbound : ∀ j (y : Fin j → K), IsPIndependent p (Sum.elim b y) → Fintype.card ι + j ≤ n := by
    intro j y hy
    have h1 := (PBasisComponents.linearIndependent_pMonomial_of_isPIndependent p hy).fintype_card_le_finrank
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_sum] at h1
    rw [hK] at h1
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 h1
  let P : ℕ → Prop := fun j => ∃ y : Fin j → K, IsPIndependent p (Sum.elim b y)
  have hP0 : P 0 := by
    refine ⟨Fin.elim0, ?_⟩
    have h := isPIndependent_comp_equiv p (Equiv.sumEmpty ι (Fin 0)) hb
    have he : b ∘ (Equiv.sumEmpty ι (Fin 0)) = Sum.elim b (Fin.elim0 : Fin 0 → K) := by
      funext z; rcases z with i | k
      · rfl
      · exact k.elim0
    rwa [he] at h
  obtain ⟨y, hy⟩ : P (Nat.findGreatest P n) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ¬ P (Nat.findGreatest P n + 1) := fun h =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h.elim fun y' hy' => hbound _ y' hy' |> fun h' => by omega) h
  generalize Nat.findGreatest P n = j at y hy hmax
  have hspan : ∀ f : K, ∃ a : (ι ⊕ Fin j → Fin p) → K, f = ∑ I, pMonomial p (Sum.elim b y) I * a I ^ p := by
    intro f
    refine (PBasisComponents.mem_span_pMonomial_iff_exists_sum p f).1 ?_
    by_contra hfs
    have h1 := isPIndependent_sum_elim_cons p b y hy hfs
    exact hmax ⟨_, h1⟩
  have hB : IsPBasis p (Sum.elim b y) := PBasisComponents.isPBasis_of_forall_eq_sum_of_isPIndependent p hspan hy
  have hcard := (Desingularization.LogResolution.PBasisDegree.PDegree.finrank_frobeniusFieldRange_of_isPBasis p _ hB).2
  rw [hK, Fintype.card_sum, Fintype.card_fin] at hcard
  have hjn : Fintype.card ι + j = n := (Nat.pow_right_injective hp.out.two_le hcard).symm
  have hjk : Fintype.card κ = j := by omega
  let g : κ ≃ Fin j := (Fintype.equivFin κ).trans (finCongr hjk)
  refine ⟨y ∘ g, ?_⟩
  have h3 := Desingularization.LogResolution.PBasisDegree.PDegree.isPBasis_comp_equiv p (Sum.elim b y) (Equiv.sumCongr (Equiv.refl ι) g) hB
  have he : Sum.elim b y ∘ (Equiv.sumCongr (Equiv.refl ι) g) = Sum.elim b (y ∘ g) := by
    funext z; rcases z with i | k <;> rfl
  rwa [he] at h3

theorem exists_field_isPBasis_sumElim_of_isPIndependent [FiniteDimensional (Desingularization.LogResolution.PBasisDegree.PDegree.frobeniusFieldRange p K) K] {n : ℕ}
    (hK : Module.finrank (Desingularization.LogResolution.PBasisDegree.PDegree.frobeniusFieldRange p K) K = p ^ n)
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (b : ι → K) (hb : IsPIndependent p b)
    (hc : Fintype.card ι + Fintype.card κ = n) : ∃ y : κ → K, Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis (Sum.elim b y) := by
  obtain ⟨y, hy⟩ := exists_isPBasis_sumElim_of_isPIndependent p hK b hb hc
  exact ⟨y, (Desingularization.LogResolution.FiberSystems.PBasisOfSubfield.isPBasis_iff_isPBasis_of_charP p _).2 hy⟩

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PIndependentExtension
