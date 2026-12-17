import Desingularization.FunctorialResolution.SmoothOverNormal.NormalityOfSmoothAlgebras
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Smooth.Pi
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
universe u

namespace Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent

open TensorProduct

section

variable {R A X : Type u} [CommRing R] [CommRing A] [CommRing X] [Algebra R A] [Algebra R X]

def TensorFiber (R A X : Type u) [CommRing R] [CommRing A] [CommRing X] [Algebra R A] [Algebra R X] : Type u :=
  A ⊗[R] X

noncomputable instance tensorCommRing (R A X : Type u) [CommRing R] [CommRing A] [CommRing X] [Algebra R A] [Algebra R X] :
    CommRing (TensorFiber R A X) := inferInstanceAs (CommRing (A ⊗[R] X))

noncomputable instance tensorAlgebraLeft (R A X : Type u) [CommRing R] [CommRing A] [CommRing X] [Algebra R A] [Algebra R X] :
    Algebra A (TensorFiber R A X) := inferInstanceAs (Algebra A (A ⊗[R] X))

noncomputable instance tensorAlgebraBase (R A X : Type u) [CommRing R] [CommRing A] [CommRing X] [Algebra R A] [Algebra R X] :
    Algebra R (TensorFiber R A X) := inferInstanceAs (Algebra R (A ⊗[R] X))

noncomputable def tensorIncludeRight (R A X : Type u) [CommRing R] [CommRing A] [CommRing X] [Algebra R A] [Algebra R X] :
    X →ₐ[R] TensorFiber R A X :=
  Algebra.TensorProduct.includeRight

noncomputable def coverFamily (T : A) {ι : Type} (u : ι → TensorFiber R A X) : Option ι → TensorFiber R A X :=
  fun o => Option.elim o (algebraMap A (TensorFiber R A X) T) u

def CoverProduct (T : A) {ι : Type} (u : ι → TensorFiber R A X) : Type u :=
  ∀ o : Option ι, Localization.Away (coverFamily T u o)

noncomputable instance coverCommRing (T : A) {ι : Type} (u : ι → TensorFiber R A X) : CommRing (CoverProduct T u) :=
  inferInstanceAs (CommRing (∀ o : Option ι, Localization.Away (coverFamily T u o)))

noncomputable instance coverAlgebra (T : A) {ι : Type} (u : ι → TensorFiber R A X) : Algebra A (CoverProduct T u) :=
  inferInstanceAs (Algebra A (∀ o : Option ι, Localization.Away (coverFamily T u o)))

noncomputable instance (priority := 10) coverAlgebraField (k : Type u) [Field k] [Algebra k A] (T : A) {ι : Type} (u : ι → TensorFiber R A X) :
    Algebra k (CoverProduct T u) :=
  ((algebraMap A (CoverProduct T u)).comp (algebraMap k A)).toAlgebra

instance cover_isScalarTower (k : Type u) [Field k] [Algebra k A] (T : A) {ι : Type} (u : ι → TensorFiber R A X) :
    IsScalarTower k A (CoverProduct T u) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance cover_smooth (T : A) {ι : Type} [Finite ι] (u : ι → TensorFiber R A X) [Algebra.Smooth R X] :
    Algebra.Smooth A (CoverProduct T u) := by
  show Algebra.Smooth A (∀ o : Option ι, Localization.Away (coverFamily T u o))
  have : ∀ o : Option ι, Algebra.Smooth A (Localization.Away (coverFamily T u o)) := fun o => by
    have : Algebra.Smooth (TensorFiber R A X) (Localization.Away (coverFamily T u o)) :=
      Algebra.Smooth.of_isLocalization_Away (coverFamily T u o)
    have : Algebra.Smooth A (TensorFiber R A X) := inferInstanceAs (Algebra.Smooth A (A ⊗[R] X))
    exact Algebra.Smooth.comp A (TensorFiber R A X) _
  exact ⟨inferInstance, inferInstance⟩

theorem cover_faithfullyFlat (T : A) {ι : Type} [Finite ι] (u : ι → TensorFiber R A X) [Algebra.Smooth R X]
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R X)))
    (hcov : ∀ q : Ideal (TensorFiber R A X), q.IsPrime → algebraMap A (TensorFiber R A X) T ∈ q → ∃ α, u α ∉ q) :
    Module.FaithfullyFlat A (CoverProduct T u) := by
  have : Module.FaithfullyFlat R X := Module.FaithfullyFlat.of_comap_surjective hsurj
  have : Module.FaithfullyFlat A (TensorFiber R A X) :=
    inferInstanceAs (Module.FaithfullyFlat A (A ⊗[R] X))
  have : Module.Flat A (CoverProduct T u) := inferInstance
  refine Module.FaithfullyFlat.of_comap_surjective ?_
  intro p
  obtain ⟨q, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := TensorFiber R A X) p
  obtain ⟨o, ho⟩ : ∃ o, coverFamily T u o ∉ q.asIdeal := by
    by_cases hT : algebraMap A (TensorFiber R A X) T ∈ q.asIdeal
    · obtain ⟨α, hα⟩ := hcov q.asIdeal q.isPrime hT
      exact ⟨some α, hα⟩
    · exact ⟨none, hT⟩
  have hmem : q ∈ Set.range (PrimeSpectrum.comap
      (algebraMap (TensorFiber R A X) (Localization.Away (coverFamily T u o)))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (coverFamily T u o))
      (coverFamily T u o)]
    exact ho
  obtain ⟨q', rfl⟩ := hmem
  let e : CoverProduct T u →+* Localization.Away (coverFamily T u o) :=
    Pi.evalRingHom (fun o => Localization.Away (coverFamily T u o)) o
  refine ⟨PrimeSpectrum.comap e q', ?_⟩
  ext x
  simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  exact Iff.rfl

theorem cover_localizations_normal (T : A) {ι : Type} [Finite ι] (u : ι → TensorFiber R A X) [Algebra.Smooth R X]
    (hA : ∀ (p : Ideal A) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (p : Ideal (CoverProduct T u)) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  exact Desingularization.FunctorialResolution.SmoothOverNormal.isNormal_localization_of_smooth hA p

theorem cover_finiteType (k : Type u) [Field k] [Algebra k A] (T : A) {ι : Type} [Finite ι] (u : ι → TensorFiber R A X)
    [Algebra.Smooth R X] (hA : Algebra.FiniteType k A) :
    @Algebra.FiniteType k (CoverProduct T u) _ _ (coverAlgebraField k T u) := by
  have : Algebra.FiniteType A (CoverProduct T u) := Algebra.FiniteType.of_finitePresentation
  exact Algebra.FiniteType.trans hA this

theorem cover_properties (k : Type u) [Field k] [Algebra k A] (T : A) {ι : Type} [Finite ι] (u : ι → TensorFiber R A X)
    [Algebra.Smooth R X] (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R X)))
    (hcov : ∀ q : Ideal (TensorFiber R A X), q.IsPrime → algebraMap A (TensorFiber R A X) T ∈ q → ∃ α, u α ∉ q)
    (hA : Algebra.FiniteType k A)
    (hlocA : ∀ (p : Ideal A) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) :
    Module.FaithfullyFlat A (CoverProduct T u) ∧ Algebra.Smooth A (CoverProduct T u) ∧ Algebra.FiniteType k (CoverProduct T u) ∧
      ∀ (p : Ideal (CoverProduct T u)) [p.IsPrime],
        IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  exact ⟨cover_faithfullyFlat T u hsurj hcov, inferInstance, cover_finiteType k T u hA,
    fun p _ => cover_localizations_normal T u hlocA p⟩

end

end Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent
