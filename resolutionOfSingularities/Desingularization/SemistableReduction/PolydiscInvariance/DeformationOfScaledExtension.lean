import Desingularization.SemistableReduction.PolydiscInvariance.GaussNormNormalization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_isDeformation_extendsFixing_of_isScaledExtension (hGE : GaussExtensionProperties k) (hWeightedBoundProperties : WeightedBoundProperties k) {n s : ℕ} {qr : SeriesAlgHom k K (Fin n)} (hqm : IsDeformation qr)
    {ψ : SeriesAlgHom k (RatFunc K) (Fin n)} (hψ : IsScaledExtension (toRatFunc k K) RatFunc.X qr ψ)
    {i : K →ₐ[k] K'} {v : Fin (s + 1) → K'} (hV : IsPureTranscendentalExtension i v) {i₁ : RatFunc K →ₐ[k] K'}
    (hi₁ : ∀ f, i₁ (algebraMap K (RatFunc K) f) = i f) (hi₁X : i₁ RatFunc.X = v 0)
    (hV₁ : IsPureTranscendentalExtension i₁ (fun b : Fin s => v b.succ)) :
    ∃ φ' : SeriesAlgHom k K' (Fin n), IsDeformation φ' ∧ ExtendsFixing i₁ (fun b : Fin s => v b.succ) ψ φ' ∧
      (∀ f d, coeff d (φ' (i f)) = v 0 ^ Finsupp.degree d * i (coeff d (qr f))) ∧ (∀ b, φ' (v b) = C (v b)) ∧
      IsScaledExtension i (v 0) qr φ' ∧ ∃ q' : SeriesAlgHom k K' (Fin n), IsDeformation q' ∧ ExtendsFixing i v qr q' ∧ ∀ f, φ' f = rescaleSeries (fun _ => v 0) q' f := by
  obtain ⟨φ', hm, hext⟩ := (hGE.extM hV₁).1 ψ hψ.1
  have hcoef : ∀ f d, coeff d (φ' (i f)) = v 0 ^ Finsupp.degree d * i (coeff d (qr f)) := by
    intro f d
    have hi' : ∀ c, i₁ (toRatFunc k K c) = i c := hi₁
    rw [← hi' f, hext.1, hψ.2.1 f d, map_mul, map_pow, hi₁X, hi']
  have hfix : ∀ b, φ' (v b) = C (v b) := by
    intro b
    refine Fin.cases ?_ (fun b' => hext.2 b') b
    rw [← hi₁X, extendsFixing_apply_eq_map hext, hψ.2.2, map_C]; rfl
  have hscl : IsScaledExtension i (v 0) qr φ' := ⟨hm, hcoef, hfix 0⟩
  obtain ⟨q', hq'm, hq'⟩ := (hGE.extM hV).1 qr hqm
  refine ⟨φ', hm, hext, hcoef, hfix, hscl, q', hq'm, hq', ?_⟩
  obtain ⟨τ'', -, he⟩ := hWeightedBoundProperties.exists_deformation_eq_rescale q' (fun _ => v 0) hq'm
  have e : φ' = τ'' := by
    refine ExtendedPresentation.algHom_ext_of_adjoin_eq_top _ hV.2 φ' τ'' ?_
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · rw [he, rescaleSeries, isScaledExtension_apply hscl, extendsFixing_apply_eq_map hq']
    · rw [he, rescaleSeries, hq'.2 a, hfix a, rescale_const_C]
  intro f; rw [e, he]

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
