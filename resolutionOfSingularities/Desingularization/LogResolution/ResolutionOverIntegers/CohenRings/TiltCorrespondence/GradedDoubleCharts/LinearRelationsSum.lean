import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.NakayamaSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

open IsLocalRing

universe u

theorem forall_exists_eq_sum_sub_mul_of_sum_mul_eq_zero : ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R] (x : Fin n → R),
    IsPartRegularSystemOfParameters x → ∀ a : Fin n → R, ∑ i, a i * x i = 0 →
      ∃ c : Fin n → Fin n → R, ∀ i, a i = ∑ j, (c i j - c j i) * x j := by
  intro n
  induction n with
  | zero => intro R _ _ x _ a _; exact ⟨fun _ _ => 0, fun i => i.elim0⟩
  | succ n ih =>
    intro R _ _ x hx a ha
    have hx0 : x 0 ∈ maximalIdeal R := hx.1 0
    haveI := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isLocalRing_quotient_span_singleton hx0
    obtain ⟨hx02, htail⟩ := isPartRegularSystemOfParameters_quotient_of_cons x hx
    haveI : IsRegularLocalRing (R ⧸ Ideal.span {x 0}) :=
      Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton hx0 hx02
    have hπ0 : Ideal.Quotient.mk (Ideal.span {x 0}) (x 0) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have ha' : ∑ i : Fin n, Ideal.Quotient.mk (Ideal.span {x 0}) (a i.succ) *
        Ideal.Quotient.mk (Ideal.span {x 0}) (x i.succ) = 0 := by
      have h := congrArg (Ideal.Quotient.mk (Ideal.span {x 0})) ha
      rw [Fin.sum_univ_succ, map_add, map_mul, hπ0, mul_zero, zero_add, map_sum, map_zero] at h
      simpa only [map_mul] using h
    obtain ⟨c', hc'⟩ := ih (R ⧸ Ideal.span {x 0})
      (fun i => Ideal.Quotient.mk (Ideal.span {x 0}) (x i.succ)) htail
      (fun i => Ideal.Quotient.mk (Ideal.span {x 0}) (a i.succ)) ha'
    choose c'' hc'' using fun i j => Ideal.Quotient.mk_surjective (c' i j)
    have hd : ∀ i : Fin n, ∃ d, a i.succ - ∑ j, (c'' i j - c'' j i) * x j.succ = d * x 0 := by
      intro i
      have h0 : Ideal.Quotient.mk (Ideal.span {x 0})
          (a i.succ - ∑ j, (c'' i j - c'' j i) * x j.succ) = 0 := by
        rw [map_sub, map_sum, hc' i, sub_eq_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_sub, hc'', hc'']
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      exact ⟨d, hd.symm⟩
    choose d hd using hd
    have hanti : ∑ i : Fin n, (∑ j, (c'' i j - c'' j i) * x j.succ) * x i.succ = 0 := by
      simp only [Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
      rw [sub_eq_zero, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hdom : x 0 ≠ 0 := fun h => hx02 (h ▸ Submodule.zero_mem _)
    have e : ∀ i, a i.succ = ∑ j, (c'' i j - c'' j i) * x j.succ + d i * x 0 := fun i => by
      rw [← hd i]; ring
    have ha0 : a 0 = -∑ i, d i * x i.succ := by
      have h1 : x 0 * (a 0 + ∑ i, d i * x i.succ) = 0 := by
        rw [Fin.sum_univ_succ] at ha
        simp only [e, add_mul, Finset.sum_add_distrib, hanti, zero_add] at ha
        rw [mul_add, Finset.mul_sum, ← ha]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun i _ => by ring
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hdom
      · exact eq_neg_of_add_eq_zero_left h
    refine ⟨Fin.cons (fun _ => 0) (fun i => Fin.cons (d i) (c'' i)), fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.sum_univ_succ, ha0]
      simp only [Fin.cons_zero, Fin.cons_succ, sub_self, zero_mul, zero_add, zero_sub, neg_mul,
        Finset.sum_neg_distrib]
    · rw [Fin.sum_univ_succ, e i]
      simp only [Fin.cons_zero, Fin.cons_succ, sub_zero]
      ring

theorem exists_eq_sum_sub_mul_of_sum_mul_eq_zero {R : Type u} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (x : Fin n → R)
    (hx : IsPartRegularSystemOfParameters x) (a : Fin n → R) (ha : ∑ i, a i * x i = 0) :
    ∃ c : Fin n → Fin n → R, ∀ i, a i = ∑ j, (c i j - c j i) * x j :=
  forall_exists_eq_sum_sub_mul_of_sum_mul_eq_zero n R x hx a ha

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient
