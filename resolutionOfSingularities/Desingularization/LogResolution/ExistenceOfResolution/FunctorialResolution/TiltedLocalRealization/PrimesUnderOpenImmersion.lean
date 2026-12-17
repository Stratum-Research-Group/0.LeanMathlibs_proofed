import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.ValuationBounds
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.PrimesUnderOpenImmersion
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {A B : Type u} [CommRing A] [CommRing B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.quotient_mk_mem_map_iff_of_mem (F' : B) (Q : Ideal B) (hF : F' ∈ Q) (b : B) :
    Ideal.Quotient.mk (Ideal.span {F'}) b ∈ Q.map (Ideal.Quotient.mk (Ideal.span {F'})) ↔ b ∈ Q := by
  rw [Ideal.mem_quotient_iff_mem ((Ideal.span_singleton_le_iff_mem _).2 hF)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.map_quotient_mk_isPrime_of_mem (F' : B) (Q : Ideal B) [hQ : Q.IsPrime] (hF : F' ∈ Q) :
    (Q.map (Ideal.Quotient.mk (Ideal.span {F'}))).IsPrime := by
  refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
  rw [Ideal.mk_ker]
  exact (Ideal.span_singleton_le_iff_mem _).2 hF

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.quotient_mk_mem_comap_map_iff (e : A →+* B) (F : A) (F' : B)
    (ψ : (A ⧸ Ideal.span {F}) →+* (B ⧸ Ideal.span {F'}))
    (hq : ψ.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp e) (Q : Ideal B) (hF : F' ∈ Q) (a : A) :
    Ideal.Quotient.mk (Ideal.span {F}) a ∈ (Q.map (Ideal.Quotient.mk (Ideal.span {F'}))).comap ψ ↔ e a ∈ Q := by
  rw [Ideal.mem_comap]
  have key : ψ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (e a) := by
    rw [← RingHom.comp_apply, hq, RingHom.comp_apply]
  rw [key, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.quotient_mk_mem_map_iff_of_mem F' Q hF]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.prime_eq_of_comap_eq_of_openImmersion (e : A →+* B) (F : A) (F' : B)
    (ψ : (A ⧸ Ideal.span {F}) →+* (B ⧸ Ideal.span {F'}))
    (hq : ψ.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp e)
    (hoi : IsOpenImmersion (Spec.map (CommRingCat.ofHom ψ)))
    (Q₁ Q₂ : Ideal B) [h₁ : Q₁.IsPrime] [h₂ : Q₂.IsPrime] (hF₁ : F' ∈ Q₁) (hF₂ : F' ∈ Q₂)
    (hc : Q₁.comap e = Q₂.comap e) : Q₁ = Q₂ := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.map_quotient_mk_isPrime_of_mem F' Q₁ hF₁
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.map_quotient_mk_isPrime_of_mem F' Q₂ hF₂
  let x₁ : PrimeSpectrum (B ⧸ Ideal.span {F'}) := ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.map_quotient_mk_isPrime_of_mem F' Q₁ hF₁⟩
  let x₂ : PrimeSpectrum (B ⧸ Ideal.span {F'}) := ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.map_quotient_mk_isPrime_of_mem F' Q₂ hF₂⟩
  have hb : (Spec.map (CommRingCat.ofHom ψ)).base x₁ = (Spec.map (CommRingCat.ofHom ψ)).base x₂ := by
    apply PrimeSpectrum.ext
    ext y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    change _ ∈ (Q₁.map _).comap ψ ↔ _ ∈ (Q₂.map _).comap ψ
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.quotient_mk_mem_comap_map_iff e F F' ψ hq Q₁ hF₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.quotient_mk_mem_comap_map_iff e F F' ψ hq Q₂ hF₂, ← Ideal.mem_comap, hc,
      Ideal.mem_comap]
  have hx := (Spec.map (CommRingCat.ofHom ψ)).isOpenEmbedding.injective hb
  ext b
  have := congrArg
    (fun x : PrimeSpectrum (B ⧸ Ideal.span {F'}) => Ideal.Quotient.mk (Ideal.span {F'}) b ∈ x.asIdeal) hx
  simp only [x₁, x₂] at this
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.quotient_mk_mem_map_iff_of_mem F' Q₁ hF₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.quotient_mk_mem_map_iff_of_mem F' Q₂ hF₂] at this
  exact Iff.of_eq this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.exists_fraction_of_openImmersion_quotient (e : A →+* B) (F : A) (F' : B)
    (ψ : (A ⧸ Ideal.span {F}) →+* (B ⧸ Ideal.span {F'}))
    (hq : ψ.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp e)
    (hoi : IsOpenImmersion (Spec.map (CommRingCat.ofHom ψ)))
    (Q : Ideal B) [hQ : Q.IsPrime] (hF : F' ∈ Q) :
    ∀ b t : B, t ∉ Q → ∃ (a s : A) (u : B), e s ∉ Q ∧ u ∉ Q ∧
      u * (e s * b - t * e a) ∈ Ideal.span {F'} := by
  intro b t ht
  have hQ' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.map_quotient_mk_isPrime_of_mem F' Q hF
  set Q' := Q.map (Ideal.Quotient.mk (Ideal.span {F'})) with hQ'def
  let x : PrimeSpectrum (B ⧸ Ideal.span {F'}) := ⟨Q', hQ'⟩
  have hiso : IsIso ((Spec.map (CommRingCat.ofHom ψ)).stalkMap x) :=
    (IsOpenImmersion.iff_isIso_stalkMap.1 hoi).2 x
  rw [← Scheme.localRingHom_comp_stalkIso] at hiso
  have h2 := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (Iso.isIso_hom _) hiso
  have h3 := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Iso.isIso_inv _) h2
  have hsurj : Function.Surjective (Localization.localRingHom (Q'.comap ψ) Q' ψ rfl) :=
    ((ConcreteCategory.isIso_iff_bijective _).1 h3).2
  have htQ : Ideal.Quotient.mk (Ideal.span {F'}) t ∈ Q'.primeCompl := by
    show _ ∉ Q'
    rw [hQ'def, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.quotient_mk_mem_map_iff_of_mem F' Q hF]
    exact ht
  obtain ⟨y, hy⟩ :=
    hsurj (IsLocalization.mk' (Localization.AtPrime Q') (Ideal.Quotient.mk _ b) ⟨_, htQ⟩)
  obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective (Q'.comap ψ).primeCompl y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a₁
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (s₁ : A ⧸ Ideal.span {F})
  have hs₁ := s₁.2
  rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_iff_eq] at hy
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists Q'.primeCompl _).1 hy
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (c : B ⧸ Ideal.span {F'})
  have he : ∀ z : A, ψ (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (e z) := fun z => by
    rw [← RingHom.comp_apply, hq, RingHom.comp_apply]
  refine ⟨a, s, u, ?_, ?_, ?_⟩
  · intro h
    apply hs₁
    rw [← hs]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.quotient_mk_mem_comap_map_iff e F F' ψ hq Q hF s).2 h
  · intro h
    apply c.2
    rw [← hu, hQ'def]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.quotient_mk_mem_map_iff_of_mem F' Q hF u).2 h
  · rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hc' : (c : B ⧸ Ideal.span {F'}) * (Ideal.Quotient.mk _ t * ψ (Ideal.Quotient.mk _ a)) =
        (c : B ⧸ Ideal.span {F'}) * (ψ (s₁ : A ⧸ Ideal.span {F}) * Ideal.Quotient.mk _ b) := hc
    rw [← hs, he, he, ← hu] at hc'
    simp only [map_mul, map_sub] at hc' ⊢
    linear_combination -hc'
end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.PrimesUnderOpenImmersion
