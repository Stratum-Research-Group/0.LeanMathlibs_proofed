import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.JacobianCriterion
import Mathlib.RingTheory.Smooth.Kaehler
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

open IsLocalRing KaehlerDifferential

universe u

variable (p : ℕ) [Fact p.Prime]

theorem kerCotangentToTensorInjective_of_fieldFormallySmoothOverZMod (hS : FieldFormallySmoothOverZMod.{u} p) : KerCotangentToTensorInjective.{u} p := by
  intro A _ _ _
  have : Algebra.FormallySmooth (ZMod p) (ResidueField A) := hS (ResidueField A)
  have hf : Function.Surjective (algebraMap A (ResidueField A)) := residue_surjective
  let f : A →ₐ[ZMod p] ResidueField A := IsScalarTower.toAlgHom (ZMod p) A (ResidueField A)
  have hsurj : Function.Surjective f.kerSquareLift := by
    intro x
    obtain ⟨a, rfl⟩ := hf x
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  have hnil : IsNilpotent (RingHom.ker f.kerSquareLift) := by
    refine ⟨2, ?_⟩
    have h1 := AlgHom.ker_kerSquareLift f
    have h2 := Ideal.cotangentIdeal_square (RingHom.ker f)
    exact (congrArg (fun I => I ^ 2) h1).trans h2
  let g := Algebra.FormallySmooth.liftOfSurjective
    (AlgHom.id (ZMod p) (ResidueField A)) f.kerSquareLift hsurj hnil
  have hg : f.kerSquareLift.comp g = AlgHom.id (ZMod p) (ResidueField A) := by
    ext x
    exact Algebra.FormallySmooth.liftOfSurjective_apply _ _ hsurj hnil x
  obtain ⟨l, hl⟩ := (retractionKerCotangentToTensorEquivSection (R := ZMod p) hf).symm ⟨g, hg⟩
  exact Function.LeftInverse.injective (g := l) fun x => LinearMap.congr_fun hl x

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
