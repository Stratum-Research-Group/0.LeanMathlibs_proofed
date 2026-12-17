import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalLift
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.BlowupCompositionOfPowers
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IsBlowupCompOfComapEqPowMul : Prop :=
  ∀ (S N W : Scheme.{u}) (ν : N ⟶ S) [IsAffineHom ν] (π : W ⟶ N) (KK : N.IdealSheafData)
    (I₀ a : S.IdealSheafData) (s : ℕ),
    (∀ U : S.affineOpens, Function.Injective (ν.app U.1).hom) →
    (∀ U : S.affineOpens, ∀ y ∈ (a.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩,
      ∃ x ∈ a.ideal U, (ν.app U.1).hom x = y) →
    a.comap ν = I₀.comap ν ^ s * KK →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π KK →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I₀.comap (π ≫ ν)) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (π ≫ ν) a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.isBlowup_comp_of_comap_eq_pow_mul : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IsBlowupCompOfComapEqPowMul.{u} := by
  intro S N W ν _ π KK I₀ a s hinj hmod hprod hπ hI₀
  refine ⟨?_, fun T g hg => ?_⟩
  · rw [Scheme.IdealSheafData.comap_comp, hprod, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_pow hI₀ s) hπ.1
  · obtain ⟨h', hh'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.exists_lift_of_isLocallyPrincipalNonZeroDivisor ν a hinj hmod g hg
    have hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (KK.comap h') := by
      have e : a.comap g = (I₀.comap ν).comap h' ^ s * KK.comap h' := by
        rw [← hh', Scheme.IdealSheafData.comap_comp, hprod, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul,
          _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
      rw [e] at hg
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_right_of_mul hg
    obtain ⟨k, hk, hkuniq⟩ := hπ.2 T h' hK
    refine ⟨k, show k ≫ π ≫ ν = g by rw [← Category.assoc, hk, hh'], fun k₂ hk₂ => hkuniq k₂ ?_⟩
    have hk₂' : k₂ ≫ π ≫ ν = g := hk₂
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.lift_unique_of_isLocallyPrincipalNonZeroDivisor ν a hmod g hg _ _ (by rw [Category.assoc, hk₂']) hh'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.BlowupCompositionOfPowers
