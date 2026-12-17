import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StalkGeneralizationCorrespondence
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization

theorem map_vanishingIdeal_of_isLocalization {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (Z : Set (PrimeSpectrum R)) (hZ : IsClosed Z) :
    Ideal.map (algebraMap R S) (PrimeSpectrum.vanishingIdeal Z) =
      PrimeSpectrum.vanishingIdeal (PrimeSpectrum.comap (algebraMap R S) ⁻¹' Z) := by
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hZ
  rw [PrimeSpectrum.preimage_comap_zeroLocus, ← PrimeSpectrum.zeroLocus_span (algebraMap R S '' _),
    PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
    PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, IsLocalization.map_radical M S]
  rfl

def specStalkPreimage {X : Scheme.{u}} (T : Set X) (x : X) : Set (PrimeSpectrum (X.presheaf.stalk x)) :=
  {p | X.fromSpecStalk x p ∈ T}

theorem map_germ_vanishingIdeal {X : Scheme.{u}} (T : Closeds X) (x : X) (U : X.affineOpens)
    (hx : x ∈ U.1) :
    Ideal.map (X.presheaf.germ U.1 x hx).hom ((Scheme.IdealSheafData.vanishingIdeal T).ideal U) =
      PrimeSpectrum.vanishingIdeal (specStalkPreimage (T : Set X) x) := by
  let _ : Algebra Γ(X, U.1) (X.presheaf.stalk x) := (X.presheaf.germ U.1 x hx).hom.toAlgebra
  have hl := U.2.isLocalization_stalk ⟨x, hx⟩
  have h := @map_vanishingIdeal_of_isLocalization Γ(X, U.1) (X.presheaf.stalk x) _ _ _ _ hl
    (U.2.fromSpec ⁻¹' (T : Set X)) (T.isClosed.preimage U.2.fromSpec.continuous)
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  refine h.trans ?_
  congr 1
  ext p
  rw [specStalkPreimage, ← U.2.fromSpecStalk_eq_fromSpecStalk hx]
  rfl

theorem stalkIdeal_vanishingIdeal {X : Scheme.{u}} (T : Closeds X) (x : X) :
    stalkIdeal (Scheme.IdealSheafData.vanishingIdeal T) x =
      PrimeSpectrum.vanishingIdeal (specStalkPreimage (T : Set X) x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  unfold stalkIdeal
  apply le_antisymm
  · exact iSup₂_le fun V hV => (map_germ_vanishingIdeal T x V hV).le
  · exact le_iSup₂_of_le (⟨U, hU⟩ : X.affineOpens) hxU (map_germ_vanishingIdeal T x ⟨U, hU⟩ hxU).ge

noncomputable def generalizationPoint {X : Scheme.{u}} {x y : X} (h : y ⤳ x) : PrimeSpectrum (X.presheaf.stalk x) :=
  ⟨generalizationPrime h, Ideal.comap_isPrime _ _⟩

theorem fromSpecStalk_generalizationPoint {X : Scheme.{u}} {x y : X} (h : y ⤳ x) :
    X.fromSpecStalk x (generalizationPoint h) = y := by
  have h1 := Scheme.fromSpecStalk_closedPoint (X := X) (x := y)
  rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk h] at h1
  exact h1

theorem fromSpecStalk_specializes {X : Scheme.{u}} (x : X) (p : PrimeSpectrum (X.presheaf.stalk x)) :
    X.fromSpecStalk x p ⤳ x := by
  have : X.fromSpecStalk x p ∈ Set.range (X.fromSpecStalk x) := ⟨p, rfl⟩
  rwa [Scheme.range_fromSpecStalk] at this

theorem memClosedIffStalkIdealLePrime : MemClosedIffStalkIdealLePrime.{u} := by
  intro X T x y h
  rw [stalkIdeal_vanishingIdeal]
  have hc : IsClosed (specStalkPreimage (T : Set X) x) := T.isClosed.preimage (X.fromSpecStalk x).continuous
  have h1 : y ∈ T ↔ generalizationPoint h ∈ closure (specStalkPreimage (T : Set X) x) := by
    rw [hc.closure_eq, specStalkPreimage, Set.mem_ofPred_eq, fromSpecStalk_generalizationPoint]
    rfl
  rw [h1, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, PrimeSpectrum.mem_zeroLocus]
  rfl

theorem stalkVanishingIdealEqGeneralizationPrime : StalkVanishingIdealEqGeneralizationPrime.{u} := by
  intro X T η x hη h
  rw [stalkIdeal_vanishingIdeal]
  have h1 : specStalkPreimage (T : Set X) x = closure {generalizationPoint h} := by
    have h2 := (X.fromSpecStalk x).isEmbedding.isInducing.closure_eq_preimage_closure_image
      {generalizationPoint h}
    have h3 : closure (X.fromSpecStalk x '' ({generalizationPoint h} : Set (Spec (X.presheaf.stalk x)))) =
        (T : Set X) := by
      rw [← hη.def]
      exact congrArg closure
        (Set.image_singleton.trans (congrArg singleton (fromSpecStalk_generalizationPoint h)))
    exact (h2.trans (congrArg (fun S => X.fromSpecStalk x ⁻¹' S) h3)).symm
  rw [h1, PrimeSpectrum.vanishingIdeal_closure, PrimeSpectrum.vanishingIdeal_singleton]
  rfl

theorem stalkVanishingIdealSupEqOfNotMem : StalkVanishingIdealSupEqOfNotMem.{u} := by
  intro X T₁ T₂ x hx
  rw [stalkIdeal_vanishingIdeal, stalkIdeal_vanishingIdeal]
  congr 1
  ext p
  refine ⟨fun hp => ?_, fun hp => Or.inl hp⟩
  rcases hp with hp | hp
  · exact hp
  · exact absurd ((fromSpecStalk_specializes x p).mem_closed T₂.isClosed hp) hx

theorem generalizationPrimeSurjective : GeneralizationPrimeSurjective.{u} := by
  intro X x P hP
  have h := fromSpecStalk_specializes x ⟨P, hP⟩
  refine ⟨_, h, ?_⟩
  have h1 : generalizationPoint h = ⟨P, hP⟩ :=
    (X.fromSpecStalk x).isEmbedding.injective (fromSpecStalk_generalizationPoint h)
  exact congrArg PrimeSpectrum.asIdeal h1

theorem generalizationPrimeInjective : GeneralizationPrimeInjective.{u} := by
  intro X x y y' h h' e
  have h1 : generalizationPoint h = generalizationPoint h' := PrimeSpectrum.ext e
  rw [← fromSpecStalk_generalizationPoint h, h1, fromSpecStalk_generalizationPoint h']

theorem stalkGeneralizationCorrespondence : StalkGeneralizationCorrespondence.{u} :=
  ⟨memClosedIffStalkIdealLePrime, stalkVanishingIdealEqGeneralizationPrime, stalkVanishingIdealSupEqOfNotMem, generalizationPrimeSurjective, generalizationPrimeInjective⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization
