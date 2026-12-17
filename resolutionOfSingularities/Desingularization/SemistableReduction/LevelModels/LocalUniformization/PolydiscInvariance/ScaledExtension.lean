import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TorusDeformationMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem prod_const_pow {σ : Type} (d : σ →₀ ℕ) (c : K) : (d.prod fun _ m => c ^ m) = c ^ Finsupp.degree d := by
  classical
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl

theorem coeff_rescale_const {σ : Type} (c : K) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (rescale (fun _ => c) F) = c ^ Finsupp.degree d * coeff d F := by
  rw [coeff_rescale, prod_const_pow]

theorem isScaledExtension_apply {σ : Type} {i : K →ₐ[k] K'} {u : K'} {q : PowerSeriesHom vk K σ} {ψ : PowerSeriesHom vk K' σ} (h : IsScaledExtension i u q ψ) (f : K) :
    ψ (i f) = rescale (fun _ => u) (MvPowerSeries.map (i : K →+* K') (q f)) := by
  ext d
  rw [coeff_rescale_const, coeff_map, h.2.1 f d]; rfl

theorem rescale_const_X {σ : Type} (c : K) (a : σ) : rescale (fun _ : σ => c) (X a) = C c * X a := by
  classical
  ext d; rw [coeff_rescale_const, coeff_C_mul, coeff_X]; split_ifs with h
  · subst h; simp
  · simp

theorem rescale_const_C {σ : Type} (c a : K) : rescale (fun _ : σ => c) (C a) = C a := by
  classical
  ext d; rw [coeff_rescale_const, coeff_C]; split_ifs with h
  · subst h; simp
  · simp

theorem isTranslationBy_of_isScaledExtension {σ : Type} {i : K →ₐ[k] K'} {u : K'} {q : PowerSeriesHom vk K σ} {ψ : PowerSeriesHom vk K' σ} (h : IsScaledExtension i u q ψ)
    {x : σ → K} {ε : σ → Bool} (ht : IsTranslationBy q x ε X 1) : IsTranslationBy ψ (fun a => i (x a)) ε X u := by
  intro a
  rw [isScaledExtension_apply h, ht a]
  split_ifs
  · simp [map_mul, map_add, rescale_const_X, rescale_const_C]
  · simp [map_add, rescale_const_X, rescale_const_C]

theorem isScaledExtension_eq_rescaleBy {σ : Type} {i : K →ₐ[k] K'} {u : K'} (hV : IsPurelyTranscendentalBy i ![u]) {q : PowerSeriesHom vk K σ} {ψ : PowerSeriesHom vk K' σ}
    (h : IsScaledExtension i u q ψ) {q' : PowerSeriesHom vk K' σ} (hq' : IsExtensionFixing i ![u] q q') (hWeightedBoundProperties : WeightedBoundProperties vk) (hm : IsDeformationMap q') :
    ∀ f, ψ f = rescaleBy (fun _ => u) q' f := by
  obtain ⟨τ'', -, he⟩ := hWeightedBoundProperties.exists_deformation_eq_rescale q' (fun _ => u) hm
  have e : ψ = τ'' := by
    refine ExtensionFixing.algHom_ext_of_adjoin_eq_top _ hV.2 ψ τ'' ?_
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · rw [he, rescaleBy, isScaledExtension_apply h, isExtensionFixing_apply_eq_map hq']
    · rw [Fin.fin_one_eq_zero a, he, rescaleBy, hq'.2 0]
      simp only [Matrix.cons_val_fin_one]
      rw [h.2.2, rescale_const_C]
  intro f; rw [e, he]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
