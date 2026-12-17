import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.LagrangeBasisCoeffsBounded
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Polynomial

variable {Kf : Type*} [Field Kf] {v : AbsoluteValue Kf ℝ}

theorem exists_finset_card_eq_pairwise_sub_eq_one (hres : InfiniteResidueField v) : ∀ N : ℕ, ∃ s : Finset Kf, s.card = N ∧ (∀ y ∈ s, v y = 1) ∧
    ∀ y ∈ s, ∀ y' ∈ s, y ≠ y' → v (y - y') = 1 := by
  classical
  intro N
  induction N with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨s, hsc, hs1, hsd⟩ := ih
    obtain ⟨u, hu1, hus⟩ := hres s
    have hus' : ∀ y ∈ s, v (u - y) = 1 := fun y hy => hus y hy (hs1 y hy).le
    have hun : u ∉ s := by
      intro h
      have := hus' u h
      rw [sub_self, map_zero] at this
      exact zero_ne_one this
    refine ⟨insert u s, by rw [Finset.card_insert_of_notMem hun, hsc], ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hu1
      · exact hs1 y hy
    · intro y hy y' hy' hne
      rcases Finset.mem_insert.mp hy with e1 | h1 <;> rcases Finset.mem_insert.mp hy' with e2 | h2
      · exact absurd (e1.trans e2.symm) hne
      · rw [e1]; exact hus' y' h2
      · rw [e2, ← AbsoluteValue.map_neg, neg_sub]; exact hus' y h1
      · exact hsd y h1 y' h2 hne

theorem exists_forall_eval_eq_one_polynomial (hna : IsNonarchimedean v) (hres : InfiniteResidueField v) (Ks : Finset Kf[X])
    (h1 : ∀ K ∈ Ks, PolyCoeffsBounded v 1 K) (h2 : ∀ K ∈ Ks, ∃ k, v (K.coeff k) = 1) :
    ∃ y, v y = 1 ∧ ∀ K ∈ Ks, v (K.eval y) = 1 := by
  classical
  obtain ⟨s, hsc, hs1, hsd⟩ := exists_finset_card_eq_pairwise_sub_eq_one hres (∑ K ∈ Ks, K.natDegree + 1)
  let bad : Kf[X] → Finset Kf := fun K => s.filter (fun y => v (K.eval y) ≠ 1)
  have hbad : ∀ K ∈ Ks, (bad K).card ≤ K.natDegree := by
    intro K hK
    by_contra hc
    push Not at hc
    obtain ⟨y, hy, hy1⟩ := exists_mem_eval_eq_one_of_natDegree_lt_card hna K (h1 K hK) (h2 K hK) (bad K)
      (fun y hy => (hs1 y (Finset.mem_filter.mp hy).1).le)
      (fun y hy y' hy' hne => hsd y (Finset.mem_filter.mp hy).1 y' (Finset.mem_filter.mp hy').1 hne) hc
    exact (Finset.mem_filter.mp hy).2 hy1
  have hU : (Ks.biUnion bad).card < s.card := by
    calc (Ks.biUnion bad).card ≤ ∑ K ∈ Ks, (bad K).card := Finset.card_biUnion_le
      _ ≤ ∑ K ∈ Ks, K.natDegree := Finset.sum_le_sum hbad
      _ < s.card := by rw [hsc]; omega
  obtain ⟨y, hys, hyU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨y, hs1 y hys, fun K hK => ?_⟩
  by_contra hne
  exact hyU (Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨hys, hne⟩⟩)

theorem exists_forall_eval_eq_one_mvPolynomial (hna : IsNonarchimedean v) (hres : InfiniteResidueField v) : ∀ (n : ℕ)
    (Ps : Finset (MvPolynomial (Fin n) Kf)), (∀ P ∈ Ps, CoeffsBounded v 1 P) → (∀ P ∈ Ps, ∃ β, v (P.coeff β) = 1) →
    ∃ t : Fin n → Kf, (∀ i, v (t i) = 1) ∧ ∀ P ∈ Ps, v (MvPolynomial.eval t P) = 1 := by
  classical
  intro n
  induction n with
  | zero =>
    intro Ps _ h2
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun P hP => ?_⟩
    obtain ⟨β, hβ⟩ := h2 P hP
    have hβ0 : β = 0 := Subsingleton.elim _ _
    subst hβ0
    have e : MvPolynomial.eval (Fin.elim0 : Fin 0 → Kf) P = P.coeff 0 := by
      conv_lhs => rw [MvPolynomial.eq_C_of_isEmpty P]
      simp
    rw [e]; exact hβ
  | succ n ih =>
    intro Ps h1 h2
    choose β hβ using h2
    let kP : MvPolynomial (Fin (n + 1)) Kf → ℕ := fun P => if h : P ∈ Ps then β P h 0 else 0
    let lead : MvPolynomial (Fin (n + 1)) Kf → MvPolynomial (Fin n) Kf :=
      fun P => (MvPolynomial.finSuccEquiv Kf n P).coeff (kP P)
    have hcc : ∀ P : MvPolynomial (Fin (n + 1)) Kf, ∀ k, CoeffsBounded v 1 P →
        CoeffsBounded v 1 ((MvPolynomial.finSuccEquiv Kf n P).coeff k) := by
      intro P k hP γ
      rw [MvPolynomial.finSuccEquiv_coeff_coeff]; exact hP _
    have hlead1 : ∀ P ∈ Ps, ∃ γ, v ((lead P).coeff γ) = 1 := by
      intro P hP
      refine ⟨Finsupp.tail (β P hP), ?_⟩
      simp only [lead, kP, dif_pos hP]
      rw [MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
      exact hβ P hP
    obtain ⟨t', ht'1, ht'⟩ := ih (Ps.image lead)
      (fun Q hQ => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
        exact hcc P _ (h1 P hP))
      (fun Q hQ => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
        exact hlead1 P hP)
    let red : MvPolynomial (Fin (n + 1)) Kf → Kf[X] :=
      fun P => (MvPolynomial.finSuccEquiv Kf n P).map (MvPolynomial.eval t')
    obtain ⟨y, hy1, hy⟩ := exists_forall_eval_eq_one_polynomial hna hres (Ps.image red)
      (fun K hK => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hK
        intro k
        rw [Polynomial.coeff_map]
        exact mvPolynomial_eval_le_of_coeff_le hna _ zero_le_one (hcc P k (h1 P hP)) t' (fun j => (ht'1 j).le))
      (fun K hK => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hK
        refine ⟨kP P, ?_⟩
        rw [Polynomial.coeff_map]
        exact ht' (lead P) (Finset.mem_image.mpr ⟨P, hP, rfl⟩))
    refine ⟨Fin.cons y t', fun i => ?_, fun P hP => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hy1
      · simpa using ht'1 j
    · rw [MvPolynomial.eval_eq_eval_mv_eval']
      exact hy (red P) (Finset.mem_image.mpr ⟨P, hP, rfl⟩)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
