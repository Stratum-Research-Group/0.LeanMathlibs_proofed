import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussNormNormalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_scaledExtension_through_ratFunc (hGE : GaussExtensionProperties vk) (hWeightedBoundProperties : WeightedBoundProperties vk) {n s : ℕ} {qr : PowerSeriesHom vk K (Fin n)} (hqm : IsDeformationMap qr)
    {ψ : PowerSeriesHom vk (RatFunc K) (Fin n)} (hψ : IsScaledExtension (toRatFunc k K) RatFunc.X qr ψ)
    {i : K →ₐ[k] K'} {v : Fin (s + 1) → K'} (hV : IsPurelyTranscendentalBy i v) {i₁ : RatFunc K →ₐ[k] K'}
    (hi₁ : ∀ f, i₁ (algebraMap K (RatFunc K) f) = i f) (hi₁X : i₁ RatFunc.X = v 0)
    (hV₁ : IsPurelyTranscendentalBy i₁ (fun b : Fin s => v b.succ)) :
    ∃ φ' : PowerSeriesHom vk K' (Fin n), IsDeformationMap φ' ∧ IsExtensionFixing i₁ (fun b : Fin s => v b.succ) ψ φ' ∧
      (∀ f d, coeff d (φ' (i f)) = v 0 ^ Finsupp.degree d * i (coeff d (qr f))) ∧ (∀ b, φ' (v b) = C (v b)) ∧
      IsScaledExtension i (v 0) qr φ' ∧ ∃ q' : PowerSeriesHom vk K' (Fin n), IsDeformationMap q' ∧ IsExtensionFixing i v qr q' ∧ ∀ f, φ' f = rescaleBy (fun _ => v 0) q' f := by
  obtain ⟨φ', hm, hext⟩ := (hGE.extM hV₁).1 ψ hψ.1
  have hcoef : ∀ f d, coeff d (φ' (i f)) = v 0 ^ Finsupp.degree d * i (coeff d (qr f)) := by
    intro f d
    have hi' : ∀ c, i₁ (toRatFunc k K c) = i c := hi₁
    rw [← hi' f, hext.1, hψ.2.1 f d, map_mul, map_pow, hi₁X, hi']
  have hfix : ∀ b, φ' (v b) = C (v b) := by
    intro b
    refine Fin.cases ?_ (fun b' => hext.2 b') b
    rw [← hi₁X, isExtensionFixing_apply_eq_map hext, hψ.2.2, map_C]; rfl
  have hscl : IsScaledExtension i (v 0) qr φ' := ⟨hm, hcoef, hfix 0⟩
  obtain ⟨q', hq'm, hq'⟩ := (hGE.extM hV).1 qr hqm
  refine ⟨φ', hm, hext, hcoef, hfix, hscl, q', hq'm, hq', ?_⟩
  obtain ⟨τ'', -, he⟩ := hWeightedBoundProperties.exists_deformation_eq_rescale q' (fun _ => v 0) hq'm
  have e : φ' = τ'' := by
    refine ExtensionFixing.algHom_ext_of_adjoin_eq_top _ hV.2 φ' τ'' ?_
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · rw [he, rescaleBy, isScaledExtension_apply hscl, isExtensionFixing_apply_eq_map hq']
    · rw [he, rescaleBy, hq'.2 a, hfix a, rescale_const_C]
  intro f; rw [e, he]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
