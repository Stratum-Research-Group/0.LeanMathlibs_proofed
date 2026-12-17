import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem exists_ringHom_localizationAt_of_isUnit {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K}
    {𝔭 : Ideal A} (hp : 𝔭.IsPrime) {T : Type u} [CommRing T] (th : A →+* T) (hu : ∀ b : A, b ∉ 𝔭 → IsUnit (th b)) :
    ∃ ι : localizationAt A 𝔭 →+* T, ∀ (r : localizationAt A 𝔭) (a b : A), b ∉ 𝔭 → (r : K) * b = a → ι r * th b = th a := by
  have hle : A ≤ localizationAt A 𝔭 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  let _ : Algebra A (localizationAt A 𝔭) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have _ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hp hle
  refine ⟨IsLocalization.lift (M := 𝔭.primeCompl) (S := localizationAt A 𝔭) (fun y => hu y.1 y.2), ?_⟩
  intro r a b hb h
  have h1 : r * algebraMap A (localizationAt A 𝔭) b = algebraMap A (localizationAt A 𝔭) a := Subtype.ext h
  rw [← IsLocalization.lift_eq (M := 𝔭.primeCompl) (S := localizationAt A 𝔭) (fun y => hu y.1 y.2) b, ← map_mul,
    h1, IsLocalization.lift_eq]

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization
