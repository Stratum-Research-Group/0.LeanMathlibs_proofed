import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SaturationExtension
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.RegularQuotientKernel
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

namespace RegularQuotient

open IsLocalRing

universe v

theorem ringKrullDim_quotient_span_singleton_add_one {A : Type v} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {u : A}
    (hu : u ∈ maximalIdeal A) (hnzd : u ∈ nonZeroDivisors A) :
    ringKrullDim (A ⧸ Ideal.span {u}) + 1 = ringKrullDim A := by
  have hreg : IsSMulRegular A u := by
    intro a b hab
    have h1 : (a - b) * u = 0 := by
      simp only [smul_eq_mul] at hab
      rw [sub_mul, mul_comm a, mul_comm b, hab, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hnzd).2 _ h1)
  have hj : u ∈ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot]
    exact maximalIdeal_le_jacobson _ hu
  exact ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson hreg hj

theorem mem_maximalIdeal_of_mk_mem_maximalIdeal {A : Type v} [CommRing A] [IsLocalRing A] (J : Ideal A) [IsLocalRing (A ⧸ J)]
    {z : A} (hz : Ideal.Quotient.mk J z ∈ maximalIdeal (A ⧸ J)) : z ∈ maximalIdeal A := by
  by_contra hn
  have hu : IsUnit z := not_not.mp ((mem_maximalIdeal _).not.mp hn)
  exact (mem_maximalIdeal _).mp hz (hu.map _)

end RegularQuotient

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RegularQuotient

universe u

theorem isRegularLocalRing_of_regular_quotient : RegularOfRegularQuotient.{u} := by
  intro A _ _ _ u hu hnzd _
  have hdim := ringKrullDim_quotient_span_singleton_add_one hu hnzd
  refine ⟨?_, ?_⟩
  · obtain ⟨k, y, hk, hy, hle⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.MinimalGeneratorsOfMaximalIdeal.exists_lift_minimal_generators_maximalIdeal (Ideal.span {u})
    have hspan : maximalIdeal A = Ideal.span (Set.range (Fin.cons u y : Fin (k + 1) → A)) := by
      rw [Fin.range_cons, Ideal.span_insert]
      refine le_antisymm (hle.trans (by rw [sup_comm])) (sup_le ?_ ?_)
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact hu
      · rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact hy j
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    have h1 : (maximalIdeal A).spanFinrank ≤ k + 1 := by
      rw [hspan]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans
        (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.MinimalGeneratorsOfMaximalIdeal.ncard_range_le _)
    have h2 : ((k : ℕ) : WithBot ℕ∞) = ringKrullDim (A ⧸ Ideal.span {u}) := by
      rw [hk]
      exact IsRegularLocalRing.spanFinrank_maximalIdeal
    rw [← hdim, ← h2]
    exact_mod_cast h1
  · intro n t ⟨hspan, hn⟩
    refine ⟨?_, ?_⟩
    · rw [Fin.range_cons, Ideal.span_insert]
      have ht : ∀ i, t i ∈ maximalIdeal A := fun i =>
        mem_maximalIdeal_of_mk_mem_maximalIdeal (Ideal.span {u}) (hspan ▸ Ideal.subset_span ⟨i, rfl⟩)
      refine le_antisymm (sup_le ?_ ?_) ?_
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact hu
      · rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact ht j
      · intro z hz
        have hz' := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.MinimalGeneratorsOfMaximalIdeal.mk_mem_maximalIdeal (Ideal.span {u}) hz
        rw [← hspan, Set.range_comp' (Ideal.Quotient.mk _) t, ← Ideal.map_span] at hz'
        have : z ∈ Ideal.comap (Ideal.Quotient.mk (Ideal.span {u}))
            (Ideal.map (Ideal.Quotient.mk (Ideal.span {u})) (Ideal.span (Set.range t))) := hz'
        rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
          sup_comm] at this
    · rw [← hdim, ← hn]
      push_cast
      rfl

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
