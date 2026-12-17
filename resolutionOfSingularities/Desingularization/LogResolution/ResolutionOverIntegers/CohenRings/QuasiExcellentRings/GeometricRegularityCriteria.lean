import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFinitenessComparison.QuasiExcellentStrictResolution
universe u

open TensorProduct

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

def RegularOfFlatLocalHom : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B],
    IsRegularLocalRing B → IsRegularLocalRing A

def ExistsFiniteExtensionSeparablyGenerated : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], (⊤ : IntermediateField k K).FG →
    ∃ (k' E₀ K' : Type u) (_ : Field k') (_ : Field E₀) (_ : Field K') (_ : Algebra k k')
      (_ : Algebra k' E₀) (_ : Algebra E₀ K') (_ : Algebra k' K') (_ : Algebra k K') (_ : Algebra K K'),
      IsScalarTower k' E₀ K' ∧ IsScalarTower k k' K' ∧ IsScalarTower k K K' ∧ FiniteDimensional k k' ∧
      (∃ n : ℕ, Nonempty (FractionRing (MvPolynomial (Fin n) k') ≃ₐ[k'] E₀)) ∧
      Algebra.IsSeparable E₀ K' ∧ FiniteDimensional E₀ K'

def RegularTensorRationalFunctionField : Prop :=
  ∀ (F S : Type u) [Field F] [CommRing S] [Algebra F S] (n : ℕ), IsRegularRing S →
    IsRegularRing (FractionRing (MvPolynomial (Fin n) F) ⊗[F] S)

def RegularTensorFiniteSeparable : Prop :=
  ∀ (F E T : Type u) [Field F] [Field E] [Algebra F E] [CommRing T] [Algebra F T]
    [FiniteDimensional F E] [Algebra.IsSeparable F E], IsRegularRing T → IsRegularRing (E ⊗[F] T)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
