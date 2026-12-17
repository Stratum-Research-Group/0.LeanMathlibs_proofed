import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FormalFiberRegularityProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.OpenOfStableUnderGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.RegularOfRegularQuotient
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers

theorem nagataCriterionOpenRegularLocus : NagataCriterionOpenRegularLocus.{u} := by
  intro A _ _ hU
  apply NagataCriterion.isOpen_of_stableUnderGeneralization_of_exists_basicOpen
  · intro x y hxy hy
    exact NagataCriterion.isRegularLocalRing_localization_of_le x.asIdeal y.asIdeal hxy hy
  · intro x hx
    obtain ⟨U, hUo, ⟨z, hz⟩, hUreg⟩ := hU x.asIdeal
    have hbot : (⊥ : Ideal (A ⧸ x.asIdeal)).IsPrime := Ideal.isPrime_bot
    let η : PrimeSpectrum (A ⧸ x.asIdeal) := ⟨⊥, hbot⟩
    have hη : η ∈ U := ((PrimeSpectrum.le_iff_specializes η z).1 bot_le).mem_open hUo hz
    obtain ⟨V, ⟨g0, rfl⟩, hηV, hVU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hη hUo
    obtain ⟨g1, rfl⟩ := Ideal.Quotient.mk_surjective g0
    have hg1 : g1 ∉ x.asIdeal := by
      intro h
      apply (PrimeSpectrum.mem_basicOpen _ _).1 hηV
      show Ideal.Quotient.mk x.asIdeal g1 ∈ (⊥ : Ideal (A ⧸ x.asIdeal))
      rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
      exact h
    obtain ⟨s, f, hsP, hfP, hcard, hfs⟩ := NagataCriterion.exists_finset_card_le_spanFinrank_mul_mem_span x.asIdeal
    refine ⟨f * g1, fun h => ?_, fun y hxy hgy => ?_⟩
    · rcases x.isPrime.mem_or_mem h with h | h
      · exact hfP h
      · exact hg1 h
    · have hf : f ∉ y.asIdeal := fun h => hgy (Ideal.mul_mem_right _ _ h)
      have hg : g1 ∉ y.asIdeal := fun h => hgy (Ideal.mul_mem_left _ _ h)
      let q := y.asIdeal.map (Ideal.Quotient.mk x.asIdeal)
      have hker : RingHom.ker (Ideal.Quotient.mk x.asIdeal) ≤ y.asIdeal := by
        rw [Ideal.mk_ker]; exact hxy
      have hqp : q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
      have hqc : q.comap (Ideal.Quotient.mk x.asIdeal) = y.asIdeal := by
        ext a
        exact Ideal.mem_quotient_iff_mem hxy
      have hqU : (⟨q, hqp⟩ : PrimeSpectrum (A ⧸ x.asIdeal)) ∈ U := by
        apply hVU
        rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
        show Ideal.Quotient.mk x.asIdeal g1 ∉ q
        rw [Ideal.mem_quotient_iff_mem hxy]
        exact hg
      exact NagataCriterion.isRegularLocalRing_of_isRegularLocalRing_quotient x.asIdeal y.asIdeal hxy s f hsP hf hfs hx hcard q hqc (hUreg hqU)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
