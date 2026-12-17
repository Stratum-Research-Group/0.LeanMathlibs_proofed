import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.IntegralClosurePowers.BlowupOfNormalization
import Desingularization.FunctorialResolution.IntegralClosurePowers.PullbackOfIntegralClosurePowers
import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralClosurePowerSheaf
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.FunctorialResolution.IntegralClosurePowers

universe u

namespace Desingularization.FunctorialResolution.Ingredients

def NormalizedBlowupIntegralClosurePow : Prop :=
  ∀ (S W : Scheme.{u}) [IsNoetherian S] [IsReduced S] (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (K : S.IdealSheafData), IsNowhereDense (K.support : Set S) → IsNormalizedBlowup π K →
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ J : π.normalization.IdealSheafData,
      (∀ V : π.normalization.affineOpens,
        (J.ideal V : Set Γ(π.normalization, V)) = integralClosureSet ((K.comap π.fromNormalization).ideal V ^ d)) ∧
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π.toNormalization J

end Desingularization.FunctorialResolution.Ingredients

namespace Desingularization.FunctorialResolution

theorem normalizedBlowup_integralClosure_pow : Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupIntegralClosurePow.{u} := by
  intro S W _ _ π _ _ K _ hN
  obtain ⟨B, b, ν, hb, hcomp, hfin, hWn, UB, -, hiso, hdense⟩ := hN
  subst hcomp
  have hb' := (isBlowup_definitions_agree b K).1 hb
  have hloc : ∀ U : S.affineOpens, ∃ d₀ : ℕ, ∀ d ≥ d₀,
      Desingularization.Blowup.IsBlowupAlongIdealSheaf (normalizationLocal (ν ≫ b) U)
        (Desingularization.Blowup.specIdealSheaf
          (letI := ((ν ≫ b).app U).hom.toAlgebra
          integralClosureIdeal ((K.ideal U).map (algebraMap Γ(S, U)
            (integralClosure Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)))) ^ d))) := by
    intro U
    obtain ⟨DB⟩ := nonempty_blowupChartData hb' U
    haveI : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian U
    obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (K.ideal U) : (K.ideal U).FG)
    exact exists_isBlowup_normalization_integralClosure_pow DB hWn UB hiso hdense G hG
  choose d₀ hd₀ using hloc
  have hcov : ∀ x : S, ∃ U : S.affineOpens, x ∈ (U : S.Opens) := fun x => by
    have hx : x ∈ (⨆ i : S.affineOpens, (i : S.Opens)) := by
      rw [iSup_affineOpens_eq_top]; trivial
    exact TopologicalSpace.Opens.mem_iSup.1 hx
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : S.affineOpens => ((U : S.Opens) : Set S)) (fun U => (U : S.Opens).isOpen)
    (fun x _ => Set.mem_iUnion.2 (hcov x))
  refine ⟨t.sup d₀, fun d hd => ⟨integralClosurePow (K.comap (ν ≫ b).fromNormalization) d,
    fun V => rfl, ?_⟩⟩
  rw [isBlowup_definitions_agree]
  refine isBlowup_toNormalization_of_local (ν ≫ b) _ (t : Set S.affineOpens) ?_ ?_
  · intro x
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact ⟨U, hU, hxU⟩
  · intro U hU
    rw [show (integralClosurePow (K.comap (ν ≫ b).fromNormalization) d).comap
        (normalizationChart (ν ≫ b) U) = _ from
      comap_integralClosurePow_normalizationChart (ν ≫ b) K d U]
    exact hd₀ U d (le_trans (Finset.le_sup hU) hd)

end Desingularization.FunctorialResolution
