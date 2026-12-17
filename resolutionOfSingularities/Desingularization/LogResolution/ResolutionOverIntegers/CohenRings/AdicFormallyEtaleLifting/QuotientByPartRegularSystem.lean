import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.LocalQuotientMaximalIdeal
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

open IsLocalRing

universe u

theorem isPartRegularSystemOfParameters_quotient_of_cons {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ} (a : Fin (n + 1) → R)
    (ha : IsPartRegularSystemOfParameters a) [IsLocalRing (R ⧸ Ideal.span {a 0})] :
    a 0 ∉ maximalIdeal R ^ 2 ∧
      IsPartRegularSystemOfParameters (fun i : Fin n => Ideal.Quotient.mk (Ideal.span {a 0}) (a i.succ)) := by
  refine ⟨fun h0 => ?_, fun i => (mk_mem_maximalIdeal_iff _).mpr (ha.1 i.succ), fun d hd j => ?_⟩
  · have := ha.2 (Fin.cons 1 0) (by
      rw [Fin.sum_univ_succ]
      simpa using h0) 0
    simp only [Fin.cons_zero] at this
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr this)
  · choose d' hd' using fun j => Ideal.Quotient.mk_surjective (d j)
    have hsum : (∑ j, d' j * a j.succ) ∈ maximalIdeal R ^ 2 ⊔ Ideal.span {a 0} := by
      rw [← mk_mem_maximalIdeal_sq_iff]
      have e : Ideal.Quotient.mk (Ideal.span {a 0}) (∑ j, d' j * a j.succ) =
          ∑ j, d j * Ideal.Quotient.mk (Ideal.span {a 0}) (a j.succ) := by
        simp only [map_sum, map_mul, hd']
      rw [e]
      exact hd
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hsum
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hv
    have key := ha.2 (Fin.cons (-c) d')
    rw [Fin.sum_univ_succ] at key
    simp only [Fin.cons_zero, Fin.cons_succ] at key
    have hmem : (-c * a 0 + ∑ j, d' j * a j.succ) ∈ maximalIdeal R ^ 2 := by
      have e : (-c * a 0 + ∑ j, d' j * a j.succ) = u := by
        rw [eq_sub_of_add_eq huv, ← hc]
        ring
      rw [e]
      exact hu
    have := key hmem j.succ
    simp only [Fin.cons_succ] at this
    rw [← hd' j]
    exact (mk_mem_maximalIdeal_iff _).mpr this

theorem spanRange_cons {R : Type*} [CommRing R] {n : ℕ} (a : Fin (n + 1) → R) :
    spanRange a = Ideal.span {a 0} ⊔ spanRange (fun i : Fin n => a i.succ) := by
  conv_lhs => rw [← Fin.cons_self_tail a]
  rw [spanRange, Fin.range_cons, Ideal.span_insert]
  rfl

theorem map_spanRange {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (a : Fin n → R) : (spanRange a).map f = spanRange (fun i => f (a i)) := by
  rw [spanRange, Ideal.map_span, ← Set.range_comp]
  rfl

theorem isRegularLocalRing_quotient_and_ringKrullDim_add : ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (a : Fin n → R), IsPartRegularSystemOfParameters a →
      IsRegularLocalRing (R ⧸ spanRange a) ∧ ringKrullDim (R ⧸ spanRange a) + n = ringKrullDim R := by
  intro n
  induction n with
  | zero =>
    intro R _ _ a _
    have hb : spanRange a = ⊥ := by
      rw [spanRange, Set.range_eq_empty, Ideal.span_empty]
    let e : (R ⧸ spanRange a) ≃+* R := (Ideal.quotEquivOfEq hb).trans (RingEquiv.quotientBot R)
    refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, ?_⟩
    rw [ringKrullDim_eq_of_ringEquiv e]
    simp
  | succ n ih =>
    intro R _ _ a ha
    have h0m : a 0 ∈ maximalIdeal R := ha.1 0
    have hloc : IsLocalRing (R ⧸ Ideal.span {a 0}) :=
      Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isLocalRing_quotient_span_singleton h0m
    have h0 := (isPartRegularSystemOfParameters_quotient_of_cons a ha).1
    have hreg1 : IsRegularLocalRing (R ⧸ Ideal.span {a 0}) :=
      Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton h0m h0
    have hdim1 := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.ringKrullDim_quotient_span_singleton_add_one
      h0m h0
    have hb := (isPartRegularSystemOfParameters_quotient_of_cons a ha).2
    obtain ⟨hreg2, hdim2⟩ := ih (R ⧸ Ideal.span {a 0}) _ hb
    have hI : (spanRange (fun i : Fin n => a i.succ)).map (Ideal.Quotient.mk (Ideal.span {a 0})) =
        spanRange (fun i : Fin n => Ideal.Quotient.mk (Ideal.span {a 0}) (a i.succ)) :=
      map_spanRange _ _
    let e : ((R ⧸ Ideal.span {a 0}) ⧸
        spanRange (fun i : Fin n => Ideal.Quotient.mk (Ideal.span {a 0}) (a i.succ))) ≃+*
        (R ⧸ spanRange a) :=
      ((Ideal.quotEquivOfEq hI.symm).trans (DoubleQuot.quotQuotEquivQuotSup _ _)).trans
        (Ideal.quotEquivOfEq (spanRange_cons a).symm)
    refine ⟨IsRegularLocalRing.of_ringEquiv e, ?_⟩
    rw [← ringKrullDim_eq_of_ringEquiv e, ← hdim1, ← hdim2]
    push_cast
    rw [add_assoc]

theorem regularQuotientOfPartRegularSystem : RegularQuotientOfPartRegularSystem.{u} := fun R _ _ n a ha => isRegularLocalRing_quotient_and_ringKrullDim_add n R a ha

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient
