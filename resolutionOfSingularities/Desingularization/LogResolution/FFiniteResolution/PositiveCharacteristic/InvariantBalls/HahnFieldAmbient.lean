import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.AmbientFieldLargeResidue
import Desingularization.LogResolution.ThickLocalUniformization.IsometricExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.HahnFieldEmbedding
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PerfectPrimeField
open Cardinal
open scoped NNReal
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords
universe u

theorem existsUniversalAmbientFieldLargeResidue_of_hahnField (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hHahnFieldLargeComplete : Desingularization.LogResolution.AdditiveWords.HahnFieldIsLargeComplete.{u}) : ExistsUniversalAmbientFieldLargeResidue k := by
  intro hExistsStableTranslationChart c
  obtain ⟨κ, _, _, _, hκ, hc, hemb⟩ := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.existsHahnFieldRealizingValuations k c
  obtain ⟨hp, hch⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  haveI : Fact (ringExpChar k).Prime := ⟨hp⟩
  haveI : CharP (Desingularization.AbsorbingWords.RealHahnSeries κ) (ringExpChar k) :=
    charP_of_injective_algebraMap (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ)).injective _
  haveI : CharP (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ)) (ringExpChar k) := inferInstance
  let f : κ →+* Desingularization.AbsorbingWords.RealHahnSeries κ := algebraMap κ (Desingularization.AbsorbingWords.RealHahnSeries κ)
  let φ : PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ) →+* κ := f.rangeRestrictFieldEquiv.symm.toRingHom.comp
    (Subfield.inclusion (bot_le : (⊥ : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) ≤ f.fieldRange))
  have hφ : ∀ x, f (φ x) = x := fun x =>
    congrArg Subtype.val (f.rangeRestrictFieldEquiv.apply_symm_apply (Subfield.inclusion bot_le x))
  letI : Algebra (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ)) κ := φ.toAlgebra
  haveI : Desingularization.LogResolution.IsPerfectPrimeField (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ)) := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.isPerfectPrimeField_bot (Desingularization.AbsorbingWords.RealHahnSeries κ) (ringExpChar k)
  have hT := hExistsStableTranslationChart (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ)) κ (ringExpChar k) hκ
  have hB' := (hHahnFieldLargeComplete (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ)) κ (ringExpChar k) hκ).1
  have hc' : #κ ≤ #(IsLocalRing.ResidueField (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)).valuationSubring) :=
    mk_le_of_injective ((IsLocalRing.residue _).comp (f.codRestrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)).valuationSubring fun a =>
      (NNReal.coe_le_one.1 (((congrArg norm (Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C (k := κ) a)).trans_le (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _))) :
        normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (f a) ≤ 1))).injective
  have hG := fun L hL n r hr => Desingularization.LogResolution.ThickLocalUniformization.IsometricExtension.exists_gauss_valuation_le (k := PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ)) hκ L hL n r hr
  have hB : @IsLargeHahnFieldOfCard (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.RealHahnSeries κ) _ _ _ (Desingularization.AbsorbingWords.instAlgebraRealHahnSeries (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ))) #κ :=
    @IsLargeHahnFieldOfCard.mk _ _ _ _ _ (Desingularization.AbsorbingWords.instAlgebraRealHahnSeries (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ))) _
      (fun L hL σ hσ => Desingularization.LogResolution.ThickLocalUniformization.IsometricExtension.exists_ringEquiv_extend_isometry hκ L hL σ hσ) hG
  have e : Desingularization.AbsorbingWords.instAlgebraRealHahnSeries (κ := κ) (PrimeField (Desingularization.AbsorbingWords.RealHahnSeries κ)) =
      (inferInstance : Algebra (⊥ : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.RealHahnSeries κ)) :=
    Algebra.algebra_ext _ _ fun x =>
      (Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C x).trans (((Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C (k := κ) (φ x)).symm).trans (hφ x))
  beta_reduce at hT hB'
  rw [e] at hT hB hB'
  exact ⟨Desingularization.AbsorbingWords.RealHahnSeries κ, inferInstance, inferInstance, Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete (Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete κ),
    Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ, inferInstance, #κ, hc, hemb, hB, hB', hc', hT⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
