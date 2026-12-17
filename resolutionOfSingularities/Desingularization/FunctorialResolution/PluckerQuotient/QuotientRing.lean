import Desingularization.FunctorialResolution.PluckerQuotient.FrameCoordinates
universe u

namespace Desingularization.FunctorialResolution.PluckerQuotient

open Matrix

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] {r L : ℕ}
  (f : R) (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (N : ℕ)

abbrev baseIdeal : Ideal (MvPolynomial (Fin L) k) := RingHom.ker (coordinateMap (k := k) f κ N).toRingHom

abbrev QuotientRing : Type u := MvPolynomial (Fin L) k ⧸ baseIdeal (k := k) f κ N

abbrev quotientAlgebraMap : QuotientRing (k := k) f κ N →+* _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f := RingHom.kerLift (coordinateMap (k := k) f κ N).toRingHom

def imageLocus : Set (PrimeSpectrum (QuotientRing (k := k) f κ N)) := Set.range (PrimeSpectrum.comap (quotientAlgebraMap (k := k) f κ N))

def saturatedIdeal : Ideal (MvPolynomial (Fin L) k) :=
  (PrimeSpectrum.vanishingIdeal (imageLocus (k := k) f κ N)ᶜ).comap (Ideal.Quotient.mk _)

instance instFiniteTypeMatrixCoordinateLocalization : Algebra.FiniteType k (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) := by
  have h1 : Algebra.FiniteType k (FramePolynomialRing R r) := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have hfp : Algebra.FinitePresentation (FramePolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) := IsLocalization.Away.finitePresentation (frameDenominator R r f)
  have h2 : Algebra.FiniteType (FramePolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) := inferInstance
  exact Algebra.FiniteType.trans (S := FramePolynomialRing R r) h1 h2

lemma quotientAlgebraMap_algebraMap (x : k) : quotientAlgebraMap (k := k) f κ N (algebraMap k _ x) = algebraMap k (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) x := by
  change RingHom.kerLift _ (Ideal.Quotient.mk _ (algebraMap k _ x)) = _
  rw [RingHom.kerLift_mk]
  exact (coordinateMap (k := k) f κ N).commutes x

lemma isScalarTower_quotientAlgebraMap : letI := (quotientAlgebraMap (k := k) f κ N).toAlgebra
    IsScalarTower k (QuotientRing (k := k) f κ N) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) := by
  letI := (quotientAlgebraMap (k := k) f κ N).toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun x => (quotientAlgebraMap_algebraMap f κ N x).symm

lemma finitePresentation_quotientAlgebraMap : letI := (quotientAlgebraMap (k := k) f κ N).toAlgebra
    Algebra.FinitePresentation (QuotientRing (k := k) f κ N) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) := by
  letI := (quotientAlgebraMap (k := k) f κ N).toAlgebra
  haveI := isScalarTower_quotientAlgebraMap (k := k) f κ N
  haveI : Algebra.FiniteType (QuotientRing (k := k) f κ N)
      (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  exact Algebra.FinitePresentation.of_finiteType.mp this

lemma isOpen_imageLocus (hflat : (quotientAlgebraMap (k := k) f κ N).Flat) : IsOpen (imageLocus (k := k) f κ N) := by
  letI := (quotientAlgebraMap (k := k) f κ N).toAlgebra
  haveI := finitePresentation_quotientAlgebraMap (k := k) f κ N
  haveI : Module.Flat (QuotientRing (k := k) f κ N)
      (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) := hflat
  exact PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation.isOpen_range

lemma orbitMap_eq_comp : (coordinateMap (k := k) f κ N).toRingHom = (quotientAlgebraMap (k := k) f κ N).comp (Ideal.Quotient.mk _) := by
  exact RingHom.ext fun x => (RingHom.kerLift_mk _ x).symm

lemma surjectivity_on_primes (P : PrimeSpectrum (MvPolynomial (Fin L) k)) (h1 : baseIdeal (k := k) f κ N ≤ P.asIdeal)
    (h2 : ¬ saturatedIdeal (k := k) f κ N ≤ P.asIdeal) :
    ∃ Q : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f), PrimeSpectrum.comap (coordinateMap (k := k) f κ N).toRingHom Q = P := by
  have hP : P ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (baseIdeal (k := k) f κ N))) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact (PrimeSpectrum.mem_zeroLocus _ _).mpr h1
  obtain ⟨P', rfl⟩ := hP
  have hP' : P' ∈ imageLocus (k := k) f κ N := by
    by_contra hn
    apply h2
    intro x hx
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hx P' hn
  obtain ⟨Q, hQ⟩ := hP'
  refine ⟨Q, ?_⟩
  rw [orbitMap_eq_comp, PrimeSpectrum.comap_comp_apply, hQ]

variable {f κ N}

abbrev localizedMap (h : MvPolynomial (Fin L) k) :
    Localization.Away (Ideal.Quotient.mk (baseIdeal (k := k) f κ N) h) →+*
      Localization.Away (quotientAlgebraMap (k := k) f κ N (Ideal.Quotient.mk _ h)) :=
  Localization.awayMap (quotientAlgebraMap (k := k) f κ N) (Ideal.Quotient.mk _ h)

lemma localizedMap_comp (h : MvPolynomial (Fin L) k) : (localizedMap (k := k) (f := f) (κ := κ) (N := N) h).comp (algebraMap _ _) =
    (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) _).comp (quotientAlgebraMap (k := k) f κ N) := by
  exact IsLocalization.map_comp _

lemma localizedMap_flat (hflat : (quotientAlgebraMap (k := k) f κ N).Flat) (h : MvPolynomial (Fin L) k) :
    (localizedMap (k := k) (f := f) (κ := κ) (N := N) h).Flat := by
  exact RingHom.Flat.propertyIsLocal.localizationAwayPreserves _ _ _ _ hflat

lemma localizedMap_surjective (h : MvPolynomial (Fin L) k) (hh : h ∈ saturatedIdeal (k := k) f κ N) :
    Function.Surjective (PrimeSpectrum.comap (localizedMap (k := k) (f := f) (κ := κ) (N := N) h)) := by
  intro p
  let p0 := PrimeSpectrum.comap
    (algebraMap (QuotientRing (k := k) f κ N) (Localization.Away (Ideal.Quotient.mk (baseIdeal (k := k) f κ N) h))) p
  have hp0 : p0 ∈ (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (baseIdeal (k := k) f κ N) h) :
      Set (PrimeSpectrum (QuotientRing (k := k) f κ N))) := by
    rw [← PrimeSpectrum.localization_away_comap_range
      (Localization.Away (Ideal.Quotient.mk (baseIdeal (k := k) f κ N) h))]
    exact ⟨p, rfl⟩
  have hmem : p0 ∈ imageLocus (k := k) f κ N := by
    by_contra hn
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hp0 ((PrimeSpectrum.mem_vanishingIdeal _ _).mp hh p0 hn)
  obtain ⟨Q0, hQ0⟩ := hmem
  have hQ0' : Q0 ∈ (PrimeSpectrum.basicOpen
      (quotientAlgebraMap (k := k) f κ N (Ideal.Quotient.mk (baseIdeal (k := k) f κ N) h)) :
      Set (PrimeSpectrum (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f))) := by
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    intro hq
    apply (PrimeSpectrum.mem_basicOpen _ _).mp hp0
    rw [← hQ0]
    exact hq
  rw [← PrimeSpectrum.localization_away_comap_range
    (Localization.Away (quotientAlgebraMap (k := k) f κ N (Ideal.Quotient.mk (baseIdeal (k := k) f κ N) h)))] at hQ0'
  obtain ⟨Q1, hQ1⟩ := hQ0'
  refine ⟨Q1, PrimeSpectrum.localization_comap_injective
    (Localization.Away (Ideal.Quotient.mk (baseIdeal (k := k) f κ N) h))
    (Submonoid.powers (Ideal.Quotient.mk (baseIdeal (k := k) f κ N) h)) ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply, localizedMap_comp, PrimeSpectrum.comap_comp_apply, hQ1, hQ0]

lemma localizedMap_faithfullyFlat (hflat : (quotientAlgebraMap (k := k) f κ N).Flat) (h : MvPolynomial (Fin L) k) (hh : h ∈ saturatedIdeal (k := k) f κ N) :
    (localizedMap (k := k) (f := f) (κ := κ) (N := N) h).FaithfullyFlat := by
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  exact ⟨localizedMap_flat hflat h, localizedMap_surjective h hh⟩

end

end Desingularization.FunctorialResolution.PluckerQuotient
