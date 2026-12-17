import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgebraicOverAdjoin
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

set_option synthInstance.maxHeartbeats 400000

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {z ξ : Subalgebra k K} [IsLocalRing z] {σ : Type}

abbrev ResidueSeriesFractionField (z : Subalgebra k K) [IsLocalRing z] (σ : Type) :=
  FractionRing (MvPowerSeries σ (IsLocalRing.ResidueField z))

lemma algebraMap_residueSeriesRingHom_eq_zero_iff (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hτ : Preserves τ (z : Set K)) (hG : IsGenericTranslate τ z ξ) (a : z) :
    algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeriesRingHom τ hτ a) = 0 ↔ ¬ IsUnitIn ξ (a : K) := by
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), residueSeriesRingHom_apply, ← not_iff_not, not_not, ← Ne,
    residueSeries_ne_zero_iff (hτ _ a.2), hG.2 _ a.2]
  rfl

theorem exists_ringHom_extend_residueSeriesRingHom (hB : SubalgebraSpecProperties k) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hτ : Preserves τ (z : Set K)) (hG : IsGenericTranslate τ z ξ)
    (hle : z ≤ ξ) :
    ∃ Ψ : ξ →+* ResidueSeriesFractionField z σ, (∀ f : z, ∀ h : (f : K) ∈ ξ,
      Ψ ⟨f, h⟩ = algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeriesRingHom τ hτ f)) ∧
      ∀ x : ξ, Ψ x = 0 ↔ ¬ IsUnitIn ξ (x : K) := by
  obtain ⟨p, hp, hpU, -, hloc⟩ := hB.atPrime hle hG.1
  let _ : Algebra z ξ := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let g : z →+* ResidueSeriesFractionField z σ := (algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ)).comp (residueSeriesRingHom τ hτ)
  have key : ∀ a : z, g a = 0 ↔ ¬ IsUnitIn ξ (a : K) := fun a => algebraMap_residueSeriesRingHom_eq_zero_iff τ hτ hG a
  have hg : ∀ y : p.primeCompl, IsUnit (g y) := by
    intro y
    refine Ne.isUnit ?_
    rw [Ne, key, not_not]
    have hy := y.2
    rw [Ideal.mem_primeCompl_iff, hpU, not_not] at hy
    exact hy
  refine ⟨IsLocalization.lift (M := p.primeCompl) (S := ξ) hg, ?_, ?_⟩
  · intro f h
    exact IsLocalization.lift_eq (M := p.primeCompl) (S := ξ) hg f
  · intro x
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
    set m := IsLocalization.mk' ξ a b
    have hm : m * algebraMap z ξ b = algebraMap z ξ a := IsLocalization.mk'_spec ξ a b
    have hΨ : IsLocalization.lift (M := p.primeCompl) (S := ξ) hg m * g b = g a := by
      have hc := congrArg (IsLocalization.lift (M := p.primeCompl) (S := ξ) hg) hm
      rwa [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hc
    have hb0 : g b ≠ 0 := (hg b).ne_zero
    have hbu : IsUnit (algebraMap z ξ b) := IsLocalization.map_units ξ b
    have e1 : IsUnitIn ξ (m : K) ↔ IsUnitIn ξ ((a : z) : K) := by
      rw [isUnitIn_iff_isUnit ξ m]
      have ha : ((a : z) : K) = ((algebraMap z ξ a : ξ) : K) := rfl
      rw [ha, isUnitIn_iff_isUnit ξ, ← hm, IsUnit.mul_iff]
      exact ⟨fun h => ⟨h, hbu⟩, fun h => h.1⟩
    rw [e1, ← key, ← hΨ, mul_eq_zero]
    exact ⟨fun h => Or.inl h, fun h => h.resolve_right hb0⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
