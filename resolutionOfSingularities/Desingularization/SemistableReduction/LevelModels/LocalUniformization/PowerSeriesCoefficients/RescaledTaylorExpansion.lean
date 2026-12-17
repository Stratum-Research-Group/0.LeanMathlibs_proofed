import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ComposeExpansions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallTranslations
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem coeff_rename_equiv {R : Type*} [CommSemiring R] {σ τ : Type} (e : σ ≃ τ) (p : MvPowerSeries σ R)
    (d : τ →₀ ℕ) : coeff d (rename e p) = coeff (Finsupp.equivMapDomain e.symm d) p := by
  have h : d = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) := by
    ext a; simp [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]
  conv_lhs => rw [h]
  exact coeff_embDomain_rename e.toEmbedding p _

theorem prod_pow_degree {σ : Type} {R : Type*} [CommMonoid R] (T : R) (d : σ →₀ ℕ) :
    (d.prod fun _ m => T ^ m) = T ^ Finsupp.degree d := by
  rw [Finsupp.prod, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]

noncomputable def rescaleRenameMap (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) :
    MvPowerSeries σ K →+* MvPowerSeries (Fin N) K' :=
  (rescale (fun _ => T)).comp (((rename e.symm : MvPowerSeries σ K' →ₐ[K'] _) : MvPowerSeries σ K' →+* _).comp
    (MvPowerSeries.map i.toRingHom))

theorem coeff_rescaleRenameMap (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (F : MvPowerSeries σ K)
    (d : Fin N →₀ ℕ) : coeff d (rescaleRenameMap i T e F) = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) F) := by
  simp only [rescaleRenameMap, RingHom.coe_comp, Function.comp_apply, coeff_rescale, prod_pow_degree]
  congr 1
  rw [RingHom.coe_coe, coeff_rename_equiv, coeff_map]
  simp

noncomputable def rescaledTaylorAlgHom (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (τ₀ : PowerSeriesHom vk K σ) :
    K →ₐ[k] MvPowerSeries (Fin N) K' :=
  { toRingHom := (rescaleRenameMap i T e).comp τ₀.toRingHom
    commutes' := fun c => by
      ext d
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
        RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
      rw [coeff_rescaleRenameMap]
      simp only [MvPowerSeries.algebraMap_apply, coeff_C]
      classical
      rw [coeff_C]
      by_cases hd : d = 0
      · subst hd; simp
      · have h2 : Finsupp.equivMapDomain e d ≠ 0 := fun h => hd (Finsupp.ext fun a => by
          simpa using DFunLike.congr_fun h (e a))
        simp [hd, h2] }

theorem rescaledTaylorAlgHom_apply (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (τ₀ : PowerSeriesHom vk K σ) (f : K) :
    rescaledTaylorAlgHom i T e τ₀ f = rescaleRenameMap i T e (τ₀ f) := by
  unfold rescaledTaylorAlgHom; rfl

theorem coeff_rescaledTaylorAlgHom (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (τ₀ : PowerSeriesHom vk K σ) (f : K)
    (d : Fin N →₀ ℕ) : coeff d (rescaledTaylorAlgHom i T e τ₀ f) = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f)) := by
  rw [rescaledTaylorAlgHom_apply]; exact coeff_rescaleRenameMap i T e (τ₀ f) d

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallTranslations
