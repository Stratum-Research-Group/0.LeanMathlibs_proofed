import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

section
variable {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
  [IsScalarTower Λ'' Λ K]

abbrev restrictSubalgebra (R : Subalgebra Λ K) : Subalgebra Λ'' K := R.restrictScalars Λ''

noncomputable def subalgebraAdjoin (R : Subalgebra Λ'' K) : Subalgebra Λ K := Algebra.adjoin Λ (R : Set K)

def spaceRestrictScalars (X : PointSpace Λ K) : PointSpace Λ'' K := restrictSubalgebra '' X

noncomputable def idealSheafBaseChange (I : IdealSheaf Λ K) : IdealSheaf Λ'' K := fun R => I (subalgebraAdjoin R)
end

structure IsFiniteLocalBaseChange (Λ Λ'' K : Type u) [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
    [IsScalarTower Λ'' Λ K] : Prop where
  loc : IsLocalHom (algebraMap Λ'' Λ)
  inj : Function.Injective (algebraMap Λ'' K)
  fin : ∃ g : Finset Λ, ∀ c : Λ, algebraMap Λ K c ∈
    Submodule.span Λ'' ((fun b => algebraMap Λ K b) '' (g : Set Λ))

def ChartsRestrictScalars : Prop :=
  ∀ (Λ Λ'' K : Type u) [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
    [IsScalarTower Λ'' Λ K], IsFiniteLocalBaseChange Λ Λ'' K →
    (∀ R : Subalgebra Λ K, subalgebraAdjoin (restrictSubalgebra (Λ'' := Λ'') R) = R) ∧
    (∀ R : Subalgebra Λ'' K, (∀ x : K, IsIntegral R x → x ∈ R) → restrictSubalgebra (subalgebraAdjoin (Λ := Λ) R) = R) ∧
    (∀ A : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ↔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (restrictSubalgebra (Λ'' := Λ'') A)) ∧
    (∀ A : Subalgebra Λ K, spec (restrictSubalgebra (Λ'' := Λ'') A) = spaceRestrictScalars (spec A)) ∧
    ∀ A : Subalgebra Λ'' K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → ∃ A' : Subalgebra Λ K, A = restrictSubalgebra A'

def SpaceNotionsRestrictScalars : Prop :=
  ∀ (Λ Λ'' K : Type u) [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
    [IsScalarTower Λ'' Λ K], IsFiniteLocalBaseChange Λ Λ'' K →
    (∀ W : PointSpace Λ K, IsNormalVariety W ↔ IsNormalVariety (spaceRestrictScalars (Λ'' := Λ'') W)) ∧
    (∀ V W : PointSpace Λ K, IsNormalVariety W → (IsOpenSubspace V W ↔ IsOpenSubspace (spaceRestrictScalars (Λ'' := Λ'') V) (spaceRestrictScalars W))) ∧
    (∀ (W : PointSpace Λ K) (J : IdealSheaf Λ K), IsNormalVariety W → (IsCoherentIdeal W J ↔ IsCoherentIdeal (spaceRestrictScalars (Λ'' := Λ'') W) (idealSheafBaseChange J))) ∧
    (∀ (W : PointSpace Λ K) (J π : IdealSheaf Λ K), IsCosupportedIn W J π ↔ IsCosupportedIn (spaceRestrictScalars (Λ'' := Λ'') W) (idealSheafBaseChange J) (idealSheafBaseChange π)) ∧
    (∀ (W : PointSpace Λ K) (J : IdealSheaf Λ K) (R : Subalgebra Λ K), idealSheafBaseChange (Λ'' := Λ'') (pullback W J) (restrictSubalgebra R) = pullback (spaceRestrictScalars (Λ'' := Λ'') W) (idealSheafBaseChange J) (restrictSubalgebra R)) ∧
    (∀ (W : PointSpace Λ K) (J : IdealSheaf Λ K), IsNormalVariety W → IsCoherentIdeal W J → spaceRestrictScalars (Λ'' := Λ'') (normalizedBlowup W J) = normalizedBlowup (spaceRestrictScalars W) (idealSheafBaseChange J)) ∧
    (∀ (π : IdealSheaf Λ K) (R : Subalgebra Λ K), IsLogRegular π R ↔ IsLogRegular (idealSheafBaseChange (Λ'' := Λ'') π) (restrictSubalgebra R)) ∧
    (∀ (π : IdealSheaf Λ K) (R : Subalgebra Λ K), IsSncAt π R ↔ IsSncAt (idealSheafBaseChange (Λ'' := Λ'') π) (restrictSubalgebra R))

def QuasiProjectiveRestrictScalars : Prop :=
  ∀ (Λ Λ'' K : Type u) [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
    [IsScalarTower Λ'' Λ K], IsFiniteLocalBaseChange Λ Λ'' K → ∀ X : PointSpace Λ K, IsNormalVariety X → IsQuasiProjective X → IsQuasiProjective (spaceRestrictScalars (Λ'' := Λ'') X)

def FramesRestrictScalars : Prop :=
  ∀ (Λ Λ'' K : Type u) [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
    [IsScalarTower Λ'' Λ K], IsFiniteLocalBaseChange Λ Λ'' K → ∀ F : EquivariantBoundaryVariety Λ K 0,
    ∃ F'' : EquivariantBoundaryVariety Λ'' K 0, F''.X = spaceRestrictScalars F.X ∧ F''.π = idealSheafBaseChange F.π ∧ F''.p = F.p

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange
