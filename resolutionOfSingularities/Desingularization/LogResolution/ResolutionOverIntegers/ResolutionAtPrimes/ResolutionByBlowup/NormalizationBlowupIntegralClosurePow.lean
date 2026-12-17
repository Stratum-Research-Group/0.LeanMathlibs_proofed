import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.InvariantLocalCenters
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.NormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.LocalBlowupIntegralClosurePow
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.NormalizationChartIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.IntegralClosurePowSheaf
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.IntegralClosurePowerBlowup

def ToNormalizationIsBlowupOfIntegralClosurePow : Prop :=
  ∀ (S W : Scheme.{u}) [IsNoetherian S] [IsReduced S] (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (K : S.IdealSheafData), IsNowhereDense (K.support : Set S) → IsNormalizedBlowup π K →
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ J : π.normalization.IdealSheafData,
      (∀ V : π.normalization.affineOpens,
        (J.ideal V : Set Γ(π.normalization, V)) = integralClosureIdeal ((K.comap π.fromNormalization).ideal V ^ d)) ∧
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.SingleBlowup.ResolutionByOneBlowup.IsBlowupAlong π.toNormalization J

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.IntegralClosurePowerBlowup

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers

theorem toNormalizationIsBlowupOfIntegralClosurePow : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.IntegralClosurePowerBlowup.ToNormalizationIsBlowupOfIntegralClosurePow.{u} := by
  intro S W _ _ π _ _ K _ hN
  obtain ⟨B, b, ν, hb, hνb, hνf, hWn, UB, -, hiso, hdense⟩ := hN
  subst hνb
  have hbH : Desingularization.Blowup.IsBlowupAlongIdealSheaf b K := hb
  have DB : ∀ U : S.affineOpens, BlowupChartData b K U := fun U => (nonempty_blowupChartData hbH U).some
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Finset S.affineOpens, ∀ x : S, ∃ U ∈ 𝒰, x ∈ (U : S.Opens) := by
    have hc := (isCompact_univ (X := S)).elim_finite_subcover (fun U : S.affineOpens => (U : Set S))
      (fun U => U.1.isOpen) (by
        intro x _
        have hx : x ∈ (⨆ U : S.affineOpens, (U : S.Opens)) := by
          rw [iSup_affineOpens_eq_top S]; trivial
        obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        exact Set.mem_iUnion.mpr ⟨U, hU⟩)
    obtain ⟨t, ht⟩ := hc
    refine ⟨t, fun x => ?_⟩
    obtain ⟨U, hU, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact ⟨U, hU, hx⟩
  have hG : ∀ U : S.affineOpens, ∃ G : Finset Γ(S, U), Ideal.span (G : Set Γ(S, U)) = K.ideal U := by
    intro U
    have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian U
    exact (IsNoetherian.noetherian (K.ideal U))
  choose G hGs using hG
  have : IsFinite ν := hνf
  have hloc := fun U : S.affineOpens => exists_isBlowupAlongIdealSheaf_integralClosureIdeal_pow (DB U) hWn UB hiso hdense (G U) (hGs U)
  choose e he using hloc
  refine ⟨𝒰.sup e, fun d hd => ⟨integralClosurePow (K.comap (ν ≫ b).fromNormalization) d, fun V => ?_, ?_⟩⟩
  · rw [integralClosurePow_ideal, coe_integralClosureIdeal]
  · show Desingularization.Blowup.IsBlowupAlongIdealSheaf _ _
    refine isBlowupAlongIdealSheaf_toNormalization_of_cover (ν ≫ b) _ (𝒰 : Set S.affineOpens) (fun x => ?_) fun U hU => ?_
    · obtain ⟨U, hU, hx⟩ := h𝒰 x
      exact ⟨U, hU, hx⟩
    · rw [comap_integralClosurePow_normalizationChart]
      exact he U d (le_trans (Finset.le_sup hU) hd)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers
