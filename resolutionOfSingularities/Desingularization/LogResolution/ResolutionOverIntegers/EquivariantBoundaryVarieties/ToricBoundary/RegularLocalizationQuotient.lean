import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FacePolyProjection
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
universe u

section
variable {S : Type u} [CommRing S] (z : Ideal S) [z.IsPrime] (J : Ideal S) (hJ : J ≤ z)
include hJ

theorem isPrime_map_quotient_mk : (z.map (Ideal.Quotient.mk J)).IsPrime :=
  Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])

theorem mk_mem_map_quotient_mk_iff (x : S) : Ideal.Quotient.mk J x ∈ z.map (Ideal.Quotient.mk J) ↔ x ∈ z := by
  refine ⟨fun h => ?_, Ideal.mem_map_of_mem _⟩
  obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h
  have hyx : y - x ∈ J := Ideal.Quotient.eq.1 hxy
  simpa using z.sub_mem hy (hJ hyx)

theorem isLocalization_localization_quotient :
    have := isPrime_map_quotient_mk z J hJ
    IsLocalization.AtPrime (Localization.AtPrime z ⧸ J.map (algebraMap S (Localization.AtPrime z)))
      (z.map (Ideal.Quotient.mk J)) := by
  have := isPrime_map_quotient_mk z J hJ
  have H : Algebra.algebraMapSubmonoid (S ⧸ J) z.primeCompl =
      (z.map (Ideal.Quotient.mk J)).primeCompl := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    constructor
    · rintro ⟨y, hy, hxy⟩
      change Ideal.Quotient.mk J y = _ at hxy
      rw [← hxy]
      exact fun h => hy ((mk_mem_map_quotient_mk_iff z J hJ y).1 h)
    · intro h
      exact ⟨x, fun h' => h ((mk_mem_map_quotient_mk_iff z J hJ x).2 h'), rfl⟩
  have := (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid (S ⧸ J) z.primeCompl)
    (Localization.AtPrime z ⧸ J.map (algebraMap S (Localization.AtPrime z))))
  rw [H] at this
  exact this

theorem isRegularLocalRing_localization_quotient
    (h : haveI := isPrime_map_quotient_mk z J hJ
      IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk J)))) :
    IsRegularLocalRing (Localization.AtPrime z ⧸ J.map (algebraMap S (Localization.AtPrime z))) := by
  have := isPrime_map_quotient_mk z J hJ
  have := isLocalization_localization_quotient z J hJ
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv (z.map (Ideal.Quotient.mk J)).primeCompl
    (Localization.AtPrime (z.map (Ideal.Quotient.mk J)))
    (Localization.AtPrime z ⧸ J.map (algebraMap S (Localization.AtPrime z)))).toRingEquiv
end

theorem isRegularLocalRing_of_ringEquiv {A A' : Type u} [CommRing A] [CommRing A'] (e : A ≃+* A') (w : Ideal A) [w.IsPrime]
    (h : haveI := Ideal.map_isPrime_of_equiv e (I := w)
      IsRegularLocalRing (Localization.AtPrime (w.map e))) :
    IsRegularLocalRing (Localization.AtPrime w) := by
  have := Ideal.map_isPrime_of_equiv e (I := w)
  refine IsRegularLocalRing.of_ringEquiv (IsLocalization.ringEquivOfRingEquiv
    (M := (w.map e).primeCompl) (T := w.primeCompl) (Localization.AtPrime (w.map e))
    (Localization.AtPrime w) e.symm ?_)
  ext x
  rw [Submonoid.mem_map]
  have hm : ∀ y : A', y ∈ w.map (e : A →+* A') ↔ e.symm y ∈ w := fun y => by
    rw [Ideal.map_comap_of_equiv]; rfl
  constructor
  · rintro ⟨y, hy, rfl⟩
    change e.symm y ∉ w
    exact fun h => hy ((hm y).2 h)
  · intro hx
    refine ⟨e x, fun h => hx ?_, by simp⟩
    have := (hm (e x)).1 h
    simpa using this

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
