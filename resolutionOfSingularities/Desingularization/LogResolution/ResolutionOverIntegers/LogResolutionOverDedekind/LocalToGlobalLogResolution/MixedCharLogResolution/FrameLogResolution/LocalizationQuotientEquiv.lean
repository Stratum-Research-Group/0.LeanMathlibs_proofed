import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SaturationExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LocalizationQuotientSpan

theorem exists_ringEquiv_localization_quotient_span {B A : Type*} [CommRing B] [CommRing A] (ι : B →+* A) (u : A) (I : Ideal B)
    (hdec : ∀ x : A, ∃ b y, x = ι b + u * y) (hker : ∀ b, b ∈ I ↔ ∃ y, ι b = u * y)
    (P : Ideal A) [P.IsPrime] (huP : u ∈ P) (Q : Ideal (B ⧸ I)) [Q.IsPrime]
    (hQ : Q.comap (Ideal.Quotient.mk I) = P.comap ι) :
    ∃ φ : (Localization.AtPrime P ⧸ Ideal.span {algebraMap A (Localization.AtPrime P) u}) ≃+*
        Localization.AtPrime Q,
      ∀ b, φ (Ideal.Quotient.mk _ (algebraMap A _ (ι b))) = algebraMap (B ⧸ I) _ (Ideal.Quotient.mk I b) := by
  set L := Localization.AtPrime P
  set U : Ideal L := Ideal.span {algebraMap A L u}
  let ρ : B →+* L ⧸ U := (Ideal.Quotient.mk U).comp ((algebraMap A L).comp ι)
  have hρ : ∀ b ∈ I, ρ b = 0 := by
    intro b hb
    obtain ⟨y, hy⟩ := (hker b).1 hb
    show Ideal.Quotient.mk U (algebraMap A L (ι b)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hy, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  let θ : B ⧸ I →+* L ⧸ U := Ideal.Quotient.lift I ρ hρ
  let _ : Algebra (B ⧸ I) (L ⧸ U) := θ.toAlgebra
  have hθ : ∀ b, algebraMap (B ⧸ I) (L ⧸ U) (Ideal.Quotient.mk I b) =
      Ideal.Quotient.mk U (algebraMap A L (ι b)) := fun b => by
    rw [RingHom.algebraMap_toAlgebra]; exact Ideal.Quotient.lift_mk _ _ _
  have hnQ : ∀ b, Ideal.Quotient.mk I b ∉ Q ↔ ι b ∉ P := fun b => by
    rw [not_iff_not, ← Ideal.mem_comap, hQ, Ideal.mem_comap]
  have hloc : IsLocalization Q.primeCompl (L ⧸ U) := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hθ]
      exact (IsLocalization.map_units L (⟨ι b, (hnQ b).1 hy⟩ : P.primeCompl)).map _
    · intro z
      obtain ⟨l, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl l
      obtain ⟨a₁, y, ha⟩ := hdec a
      obtain ⟨b, w, ht⟩ := hdec (t : A)
      have hbP : ι b ∉ P := fun hb => t.2 (by rw [ht]; exact P.add_mem hb (P.mul_mem_right _ huP))
      refine ⟨(Ideal.Quotient.mk I a₁, ⟨Ideal.Quotient.mk I b, (hnQ b).2 hbP⟩), ?_⟩
      simp only [hθ]
      rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton']
      refine ⟨algebraMap A L y - IsLocalization.mk' L a t * algebraMap A L w, ?_⟩
      have hs := IsLocalization.mk'_spec L a t
      have e1 : ι b = (t : A) - u * w := by rw [ht]; ring
      have e2 : ι a₁ = a - u * y := by rw [ha]; ring
      rw [e1, e2, map_sub, map_sub, map_mul, map_mul]
      linear_combination -hs
    · intro x y hxy
      obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y₀, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hθ, hθ, Ideal.Quotient.eq, ← map_sub, ← map_sub, Ideal.mem_span_singleton'] at hxy
      obtain ⟨c, hc⟩ := hxy
      obtain ⟨⟨z, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl c
      have hc' : algebraMap A L (z * u) = algebraMap A L (ι (x₀ - y₀) * t) := by
        rw [map_mul, map_mul, ← hc, ← IsLocalization.mk'_spec L z t]; ring
      obtain ⟨s, hs⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) hc'
      obtain ⟨b, w, hst⟩ := hdec ((s : A) * t)
      have hbP : ι b ∉ P := fun hb => (P.primeCompl.mul_mem s.2 t.2)
        (by rw [hst]; exact P.add_mem hb (P.mul_mem_right _ huP))
      refine ⟨⟨Ideal.Quotient.mk I b, (hnQ b).2 hbP⟩, ?_⟩
      show Ideal.Quotient.mk I b * Ideal.Quotient.mk I x₀ = Ideal.Quotient.mk I b * Ideal.Quotient.mk I y₀
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub, hker]
      refine ⟨s * z - ι (x₀ - y₀) * w, ?_⟩
      have e1 : ι b = (s : A) * t - u * w := by rw [hst]; ring
      rw [map_mul, e1]
      linear_combination -hs
  refine ⟨(IsLocalization.algEquiv Q.primeCompl (L ⧸ U) (Localization.AtPrime Q)).toRingEquiv, fun b => ?_⟩
  have := (IsLocalization.algEquiv Q.primeCompl (L ⧸ U) (Localization.AtPrime Q)).commutes
    (Ideal.Quotient.mk I b)
  rw [hθ] at this
  exact this

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LocalizationQuotientSpan
