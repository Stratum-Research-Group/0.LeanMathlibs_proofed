import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PartRegularSystemCons
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

open IsLocalRing

universe u

theorem eq_bot_of_le_maximalIdeal_sq {R : Type u} [CommRing R] [IsRegularLocalRing R] (I : Ideal R)
    (hQ : IsRegularLocalRing (R ⧸ I)) (hI : I ≤ maximalIdeal R ^ 2) : I = ⊥ := by
  classical
  have := hQ
  obtain ⟨T, hTc, hTm, hle⟩ := exists_finset_lift_generators_maximalIdeal I
  have hle2 : maximalIdeal R ≤ Ideal.span (T : Set R) ⊔ maximalIdeal R • maximalIdeal R := by
    rw [Ideal.smul_eq_mul, ← pow_two]
    exact hle.trans (sup_le_sup_left hI _)
  have hmT : maximalIdeal R ≤ Ideal.span (T : Set R) :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (maximalIdeal_le_jacobson ⊥) hle2
  have hTm' : Ideal.span (T : Set R) ≤ maximalIdeal R := Ideal.span_le.mpr hTm
  have h1 : (maximalIdeal R).spanFinrank ≤ (maximalIdeal (R ⧸ I)).spanFinrank := by
    rw [le_antisymm hmT hTm']
    exact (Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le T).trans hTc
  have hR := (inferInstance : IsRegularLocalRing R).spanFinrank_maximalIdeal
  have hQ' := hQ.spanFinrank_maximalIdeal
  by_contra hne
  obtain ⟨r, hrI, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hr : r ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hr0
  have h2 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr
  have h3 : ringKrullDim (R ⧸ I) ≤ ringKrullDim (R ⧸ Ideal.span {r}) :=
    ringKrullDim_le_of_surjective _
      (Ideal.Quotient.factor_surjective (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hrI)))
  have h4 : ringKrullDim (R ⧸ I) + 1 ≤ ringKrullDim R := (add_le_add_left h3 1).trans h2
  rw [← hQ', ← hR] at h4
  have h5 : (maximalIdeal (R ⧸ I)).spanFinrank + 1 ≤ (maximalIdeal R).spanFinrank := by
    exact_mod_cast h4
  omega

theorem exists_isPartRegularSystemOfParameters_of_spanFinrank_eq : ∀ (N : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (I : Ideal R), (maximalIdeal R).spanFinrank = N → IsRegularLocalRing (R ⧸ I) →
    ∃ (k : ℕ) (a : Fin k → R), IsPartRegularSystemOfParameters a ∧ spanRange a = I ∧
      ringKrullDim (R ⧸ I) + k = ringKrullDim R := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro R _ _ I hN hQ
  have := hQ
  by_cases hI : I ≤ maximalIdeal R ^ 2
  · have hbot := eq_bot_of_le_maximalIdeal_sq I hQ hI
    subst hbot
    refine ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun _ _ i => i.elim0⟩, ?_, ?_⟩
    · rw [spanRange, Set.range_eq_empty, Ideal.span_empty]
    · rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)]
      simp
  · obtain ⟨a0, ha0I, ha0⟩ := Set.not_subset.mp hI
    have h0m : a0 ∈ maximalIdeal R := le_maximalIdeal_of_isLocalRing_quotient ha0I
    have hloc : IsLocalRing (R ⧸ Ideal.span {a0}) :=
      Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isLocalRing_quotient_span_singleton h0m
    have hreg1 : IsRegularLocalRing (R ⧸ Ideal.span {a0}) :=
      Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton h0m ha0
    have hdim1 :=
      Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.ringKrullDim_quotient_span_singleton_add_one h0m ha0
    have hsup : Ideal.span {a0} ⊔ I = I :=
      sup_eq_right.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha0I))
    let e : ((R ⧸ Ideal.span {a0}) ⧸ I.map (Ideal.Quotient.mk (Ideal.span {a0}))) ≃+* (R ⧸ I) :=
      (DoubleQuot.quotQuotEquivQuotSup _ _).trans (Ideal.quotEquivOfEq hsup)
    have hreg2 : IsRegularLocalRing
        ((R ⧸ Ideal.span {a0}) ⧸ I.map (Ideal.Quotient.mk (Ideal.span {a0}))) :=
      IsRegularLocalRing.of_ringEquiv e.symm
    have hN' : (maximalIdeal (R ⧸ Ideal.span {a0})).spanFinrank < N := by
      have hR := (inferInstance : IsRegularLocalRing R).spanFinrank_maximalIdeal
      have hR1 := hreg1.spanFinrank_maximalIdeal
      rw [← hR, ← hR1] at hdim1
      have : (maximalIdeal (R ⧸ Ideal.span {a0})).spanFinrank + 1 =
          (maximalIdeal R).spanFinrank := by exact_mod_cast hdim1
      omega
    obtain ⟨k, b', hb', hspan', hdim'⟩ := ih _ hN' (R ⧸ Ideal.span {a0}) _ rfl hreg2
    have hlift : ∀ j, ∃ y ∈ I, Ideal.Quotient.mk (Ideal.span {a0}) y = b' j := by
      intro j
      refine (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp ?_
      rw [← hspan']
      exact Ideal.subset_span ⟨j, rfl⟩
    choose b hbI hbb using hlift
    have hbfun : (fun j => Ideal.Quotient.mk (Ideal.span {a0}) (b j)) = b' := funext hbb
    refine ⟨k + 1, Fin.cons a0 b, isPartRegularSystemOfParameters_cons a0 b h0m ha0 (by rw [hbfun]; exact hb'), ?_, ?_⟩
    · rw [spanRange_cons]
      simp only [Fin.cons_zero, Fin.cons_succ]
      apply le_antisymm
      · exact sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha0I))
          (Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hbI j))
      · intro x hx
        have hmx : Ideal.Quotient.mk (Ideal.span {a0}) x ∈
            I.map (Ideal.Quotient.mk (Ideal.span {a0})) := Ideal.mem_map_of_mem _ hx
        rw [← hspan', ← hbfun, ← map_spanRange, Ideal.mem_quotient_iff_mem_sup] at hmx
        rwa [sup_comm]
    · rw [← ringKrullDim_eq_of_ringEquiv e, ← hdim1, ← hdim']
      push_cast
      rw [add_assoc]

theorem regularQuotientKernelPartRegularSystem : RegularQuotientKernelPartRegularSystem.{u} := fun R _ _ I hQ => exists_isPartRegularSystemOfParameters_of_spanFinrank_eq _ R I rfl hQ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient
