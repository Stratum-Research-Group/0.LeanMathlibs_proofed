import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.MvPolynomialPresentation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace LocalTiltPresentation

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

universe u

theorem eq_of_algebraMap_atPrime_eq {A : Type u} [CommRing A] [IsDomain A] (q : Ideal A) [q.IsPrime] {R0 : Type u}
    [CommRing R0] [Algebra A R0] [IsLocalization.AtPrime R0 q] {a b : A} (h : algebraMap A R0 a = algebraMap A R0 b) : a = b := by
  obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists q.primeCompl R0).mp h
  have hw0 : (w : A) ≠ 0 := fun h0 => w.2 (h0 ▸ q.zero_mem)
  exact mul_left_cancel₀ hw0 hw

theorem exists_not_mem_mul_eq_zero_of_quotient_map_eq_zero {A : Type u} [CommRing A] [IsDomain A] (q : Ideal A) [q.IsPrime] {R0 : Type u}
    [CommRing R0] [Algebra A R0] [IsLocalization.AtPrime R0 q] (h0 y : A) (yR : R0) (hyR : algebraMap A R0 y = yR)
    (CM : Localization.Away h0 ⧸ Ideal.span {algebraMap A (Localization.Away h0) y} →+* R0 ⧸ Ideal.span {yR})
    (hCM : ∀ b, CM (Ideal.Quotient.mk _ (algebraMap A _ b)) = Ideal.Quotient.mk _ (algebraMap A R0 b))
    (c : Localization.Away h0 ⧸ Ideal.span {algebraMap A (Localization.Away h0) y}) (hc : CM c = 0) :
    ∃ v ∉ q, Ideal.Quotient.mk _ (algebraMap A (Localization.Away h0) v) * c = 0 := by
  obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h0) c'
  have key : Ideal.Quotient.mk (Ideal.span {algebraMap A (Localization.Away h0) y})
      (IsLocalization.mk' (Localization.Away h0) b t) *
      Ideal.Quotient.mk _ (algebraMap A (Localization.Away h0) t) =
      Ideal.Quotient.mk _ (algebraMap A (Localization.Away h0) b) := by
    rw [← map_mul, IsLocalization.mk'_spec]
  have h1 := congrArg CM key
  simp only at hc
  rw [map_mul, hc, zero_mul, hCM] at h1
  obtain ⟨r1, hr1⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1.symm)
  obtain ⟨⟨d, v⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl r1
  have h2 : algebraMap A R0 (d * y) = algebraMap A R0 (b * v) := by
    have := congrArg (· * algebraMap A R0 v) hr1
    simp only at this
    rw [map_mul, map_mul, ← this, ← hyR, mul_right_comm, IsLocalization.mk'_spec]
  have h3 := eq_of_algebraMap_atPrime_eq q h2
  refine ⟨v, v.2, ?_⟩
  show Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ (IsLocalization.mk' (Localization.Away h0) b t) = 0
  rw [← map_mul, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm (v : A) b, ← h3,
    IsLocalization.mk'_eq_mul_mk'_one, Ideal.Quotient.eq_zero_iff_mem, mul_comm d y, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

end LocalTiltPresentation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
