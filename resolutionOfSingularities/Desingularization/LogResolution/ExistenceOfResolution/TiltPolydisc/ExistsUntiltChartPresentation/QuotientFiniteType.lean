import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.NormalizedBlowupChartBounds
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.PrimeOfCoordinateSpan
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.LogChartLocalizationAway
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.QuotientFiniteType
section
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.intCast_quotient_finiteType {Λ : Type u} [CommRing Λ] (M : Submonoid ℤ) [IsLocalization M Λ] {S : Type u} [CommRing S]
    (f : Λ →+* S) (hf : f.FiniteType) (q : ℕ) [hq : Fact q.Prime] :
    (Int.castRingHom (S ⧸ Ideal.span {(q : S)})).FiniteType := by
  classical
  set g : Λ →+* (S ⧸ Ideal.span {(q : S)}) := (Ideal.Quotient.mk _).comp f with hg
  have hgft : g.FiniteType :=
    RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective) hf
  have hq0 : ((q : ℕ) : S ⧸ Ideal.span {(q : S)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(q : S)}))]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  have hint : ∀ l : Λ, ∃ z : ℤ, g l = (z : S ⧸ Ideal.span {(q : S)}) := by
    intro l
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M l
    have hspec : g (IsLocalization.mk' Λ a m) * (m : S ⧸ Ideal.span {(q : S)}) =
        (a : S ⧸ Ideal.span {(q : S)}) := by
      rw [← map_intCast g, ← map_intCast g, ← map_mul]
      congr 1
      rw [← eq_intCast (algebraMap ℤ Λ), ← eq_intCast (algebraMap ℤ Λ)]
      exact IsLocalization.mk'_spec Λ a m
    by_cases hdvd : (q : ℤ) ∣ (m : ℤ)
    · have hu : IsUnit ((m : ℤ) : S ⧸ Ideal.span {(q : S)}) := by
        have := (IsLocalization.map_units Λ m).map g
        rwa [eq_intCast (algebraMap ℤ Λ), map_intCast] at this
      obtain ⟨t, ht⟩ := hdvd
      rw [ht, Int.cast_mul, Int.cast_natCast, hq0, zero_mul] at hu
      haveI := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 hu)
      exact ⟨0, Subsingleton.elim _ _⟩
    · have hcop : IsCoprime (m : ℤ) (q : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        have := Int.gcd_dvd_right (m : ℤ) (q : ℤ)
        rcases (Nat.dvd_prime hq.out).1 (by exact_mod_cast this) with h | h
        · exact h
        · exfalso
          apply hdvd
          have h2 := Int.gcd_dvd_left (m : ℤ) (q : ℤ)
          rw [h] at h2
          exact_mod_cast h2
      obtain ⟨u, v, huv⟩ := hcop
      refine ⟨a * u, ?_⟩
      have e1 : ((u : ℤ) : S ⧸ Ideal.span {(q : S)}) * (m : S ⧸ Ideal.span {(q : S)}) = 1 := by
        have := congrArg (fun z : ℤ => (z : S ⧸ Ideal.span {(q : S)})) huv
        simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_natCast, hq0, mul_zero,
          add_zero] at this
        exact this
      calc g (IsLocalization.mk' Λ a m)
          = g (IsLocalization.mk' Λ a m) * ((u : S ⧸ _) * (m : S ⧸ _)) := by
            rw [e1, mul_one]
        _ = (((a * u : ℤ)) : S ⧸ Ideal.span {(q : S)}) := by
            rw [Int.cast_mul, ← hspec]; ring
  have eZ : Int.castRingHom (S ⧸ Ideal.span {(q : S)}) = algebraMap ℤ (S ⧸ Ideal.span {(q : S)}) :=
    RingHom.ext_int _ _
  rw [eZ, RingHom.finiteType_algebraMap]
  letI := g.toAlgebra
  obtain ⟨s, hs⟩ := hgft.out
  refine ⟨⟨s, ?_⟩⟩
  rw [eq_top_iff]
  intro x hxt
  clear hxt
  have hx : x ∈ Algebra.adjoin Λ (s : Set (S ⧸ Ideal.span {(q : S)})) := by rw [hs]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact Algebra.subset_adjoin hy
  | algebraMap l =>
    obtain ⟨z, hz⟩ := hint l
    rw [show algebraMap Λ (S ⧸ Ideal.span {(q : S)}) l = g l from rfl, hz]
    exact intCast_mem _ z
  | add y w _ _ hy hw => exact add_mem hy hw
  | mul y w _ _ hy hw => exact mul_mem hy hw

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.QuotientFiniteType
