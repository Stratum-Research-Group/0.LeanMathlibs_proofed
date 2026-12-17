import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Desingularization.FunctorialResolution.BlowupLifting.EffectiveCartierPowers
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Desingularization.FunctorialResolution

def IsBlowupCompOfComapEqPowMul : Prop :=
  ∀ (S N W : Scheme.{u}) (ν : N ⟶ S) [IsAffineHom ν] (π : W ⟶ N) (KK : N.IdealSheafData)
    (I₀ a : S.IdealSheafData) (s : ℕ),
    (∀ U : S.affineOpens, Function.Injective (ν.app U.1).hom) →
    (∀ U : S.affineOpens, ∀ y ∈ (a.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩,
      ∃ x ∈ a.ideal U, (ν.app U.1).hom x = y) →
    a.comap ν = I₀.comap ν ^ s * KK →
    Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π KK →
    Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I₀.comap (π ≫ ν)) →
    Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong (π ≫ ν) a

open Desingularization.FunctorialResolution.BlowupLifting in
theorem isBlowup_comp_of_comap_eq_pow_mul : IsBlowupCompOfComapEqPowMul.{u} := by
  intro S N W ν _ π KK I₀ a s hinj hmod hEq hπ hI₀
  
  have hpull : ∀ {T : Scheme.{u}} (h : T ⟶ N),
      a.comap (h ≫ ν) = I₀.comap (h ≫ ν) ^ s * KK.comap h := by
    intro T h
    rw [Scheme.IdealSheafData.comap_comp, hEq, Scheme.IdealSheafData.comap_mul,
      Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_comp]
  refine ⟨?_, ?_⟩
  · rw [hpull π]
    exact isEffectiveCartier_mul (isEffectiveCartier_pow hI₀ s) hπ.1
  · intro T g hg
    obtain ⟨h, hh⟩ := lift_exists ν a hinj hmod g hg
    have hK : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor
        (KK.comap h) := by
      have hg' := hg
      rw [← hh, hpull h] at hg'
      exact isEffectiveCartier_right_of_mul hg'
    obtain ⟨k, hk, hkuniq⟩ := hπ.2 T h hK
    refine ⟨k, show k ≫ π ≫ ν = g by rw [← Category.assoc, hk, hh], fun k' hk' => hkuniq k' ?_⟩
    exact lift_unique ν a hmod g hg (k' ≫ π) h (by rw [Category.assoc, hk']) hh

end Desingularization.FunctorialResolution
