import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpanImage
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularLocusOpen
universe u

open IsLocalRing

theorem ringKrullDim_quotient_spanImage_add_card {L : Type u} [CommRing L] [IsLocalRing L] [IsNoetherianRing L] {r : ℕ} (z : Fin r → L)
    (T : Finset (Fin r)) (hz : ∀ i ∈ T, z i ∈ maximalIdeal L)
    (hdom : ∀ T' ⊆ T, IsDomain (L ⧸ spanImage z T'))
    (hne : ∀ T' ⊆ T, ∀ j ∈ T, j ∉ T' → Ideal.Quotient.mk (spanImage z T') (z j) ≠ 0) :
    ringKrullDim (L ⧸ spanImage z T) + T.card = ringKrullDim L := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have e : spanImage z (∅ : Finset (Fin r)) = ⊥ := by simp [spanImage]
    rw [Finset.card_empty, Nat.cast_zero, add_zero,
      ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq e).trans (RingEquiv.quotientBot L))]
  | insert j T hj ih =>
    have ih' := ih (fun i hi => hz i (Finset.mem_insert_of_mem hi))
      (fun T' h => hdom T' (h.trans (Finset.subset_insert _ _)))
      (fun T' h j' hj' hj'' =>
        hne T' (h.trans (Finset.subset_insert _ _)) j' (Finset.mem_insert_of_mem hj') hj'')
    have hd := hdom T (Finset.subset_insert _ _)
    have hzle : spanImage z T ≤ maximalIdeal L :=
      spanImage_le z T _ (fun i hi => hz i (Finset.mem_insert_of_mem hi))
    haveI := isLocalRing_quotient_of_le_maximalIdeal (spanImage z T) hzle
    have hx0 : Ideal.Quotient.mk (spanImage z T) (z j) ≠ 0 :=
      hne T (Finset.subset_insert _ _) j (Finset.mem_insert_self _ _) hj
    have hxm : Ideal.Quotient.mk (spanImage z T) (z j) ∈ maximalIdeal (L ⧸ spanImage z T) := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent.maximalIdeal_quotient_eq_map]
      exact Ideal.mem_map_of_mem _ (hz j (Finset.mem_insert_self _ _))
    have hreg : Ideal.Quotient.mk (spanImage z T) (z j) ∈ nonZeroDivisors (L ⧸ spanImage z T) :=
      mem_nonZeroDivisors_of_ne_zero hx0
    have h1 :=
      ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hreg hxm
    have hsp : Ideal.span {Ideal.Quotient.mk (spanImage z T) (z j)} =
        (Ideal.span {z j}).map (Ideal.Quotient.mk (spanImage z T)) := by
      rw [Ideal.map_span, Set.image_singleton]
    have e : (L ⧸ spanImage z T) ⧸ Ideal.span {Ideal.Quotient.mk (spanImage z T) (z j)} ≃+*
        L ⧸ (spanImage z T ⊔ Ideal.span {z j}) :=
      (Ideal.quotEquivOfEq hsp).trans (DoubleQuot.quotQuotEquivQuotSup _ _)
    rw [spanImage_insert, ← ringKrullDim_eq_of_ringEquiv e, Finset.card_insert_of_notMem hj,
      Nat.cast_succ, ← ih', ← h1]
    abel

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularLocusOpen
