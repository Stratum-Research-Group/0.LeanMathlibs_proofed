import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LocalSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowPremises
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Submodule
universe u

namespace HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.exists_mem_space_one_mem_boundaryIdeal {j : ℕ} (F : EquivariantBoundaryVariety k K j) {R : Subalgebra k K} (hR : IsLocalSubalgebra R)
    (h1 : (1 : K) ∈ pullback F.X F.π R) : ∃ R1 ∈ F.X, Dominates R R1 ∧ (1 : K) ∈ F.π R1 := by
  by_contra hn
  push Not at hn
  have hX := isOpenSubspace_self_of_isNormalVariety F.var
  have s : {f | ∃ R1 ∈ F.X, Dominates R R1 ∧ f ∈ F.π R1} ⊆ nonUnitsIn R := by
    rintro f ⟨R1, h1X, d, hf⟩
    have fR1 : f ∈ R1 := apply_subset_of_isCoherentIdeal hX F.idl h1X hf
    refine ⟨d.1 fR1, fun u => ?_⟩
    have u1 : IsUnitIn R1 f := by
      by_contra nu
      exact (d.2 ⟨fR1, nu⟩).2 u
    exact hn R1 h1X d (one_mem_of_isUnitIn_mem (spanIn_eq_self_of_isCoherentIdeal hX F.idl h1X) hf u1)
  have h3 : (1 : K) ∈ nonUnitsIn R := by
    rw [← spanIn_nonUnitsIn_eq hR]; exact span_mono s h1
  exact h3.2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.eq_of_dominates_of_dominates {j : ℕ} (F : EquivariantBoundaryVariety k K j) {R R1 R2 : Subalgebra k K} (hR : IsLocalSubalgebra R) (h1 : R1 ∈ F.X)
    (h2 : R2 ∈ F.X) (d1 : Dominates R R1) (d2 : Dominates R R2) : R1 = R2 := by
  obtain ⟨O, hO, dO⟩ := exists_valuation_dominates hR
  exact F.var.2 R1 h1 R2 h2 O hO (dominates_trans dO d1) (dominates_trans dO d2)

end HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.blowupOffBoundaryIsSncPrincipal (k : Type u) [CommRing k] : BlowupOffBoundaryIsSncPrincipal k := by
  intro K _ _ p _ j F eqv V T r₀ hW I J hI hIc hJ hJc R hR h1
  obtain ⟨⟨W, ⟨J0, -, rfl⟩, hVW⟩, hsnc, -⟩ := hW
  obtain ⟨R0, hR0, g, hg, hg0, A, hA, ⟨q, hq, rfl⟩, hdom⟩ := hR
  have hRl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.IsLocalSubalgebra (localizationAt A q) := isLocalSubalgebra_localizationAt hq
  obtain ⟨R1, hR1, d1, o1⟩ := exists_mem_space_one_mem_boundaryIdeal F hRl h1
  obtain ⟨R1', hR1', -, -, -, -, -, -, d1'⟩ := hVW.1 hR0
  have e1 : R1 = R1' := eq_of_dominates_of_dominates F hRl hR1 hR1' d1 (dominates_trans hdom d1')
  subst e1
  have hV : IsOpenSubspace V V := isOpenSubspace_self_of_isOpenSubspace hVW
  have o0 : (1 : K) ∈ pullback F.X F.π R0 := subset_span ⟨R1, hR1, d1', o1⟩
  have oI : (1 : K) ∈ I R0 := one_mem_of_one_mem_radicalIn (spanIn_eq_self_of_isCoherentIdeal hV hI hR0) (hIc R0 hR0 o0)
  have oJ : (1 : K) ∈ J R0 := one_mem_of_one_mem_radicalIn (spanIn_eq_self_of_isCoherentIdeal hV hJ hR0) (hJc R0 hR0 o0)
  obtain ⟨normalChart, hA0, ⟨q0, hq0, hR0e⟩, -⟩ := hVW.2 R0 hR0
  have hN : ∀ x : K, IsIntegral R0 x → x ∈ R0 := by
    intro x hx; rw [hR0e] at hx ⊢; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_of_isIntegral hq0 hA0.2.2 x hx
  have gR0 : g ∈ R0 := apply_subset_of_isCoherentIdeal hV hI hR0 hg
  set B := Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / g) '' I R0) with hBdef
  have ginvB : g⁻¹ ∈ B := Algebra.subset_adjoin (Or.inr ⟨1, oI, one_div g⟩)
  have ginv : g⁻¹ ∈ localizationAt A q := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt A q; rw [hA]
    exact Algebra.subset_adjoin (isIntegral_algebraMap (R := B) (x := ⟨g⁻¹, ginvB⟩))
  have gU : IsUnitIn R0 g := by
    by_contra nu
    exact (hdom.2 ⟨gR0, nu⟩).2 ⟨hdom.1 gR0, hg0, ginv⟩
  have hBle : B ≤ R0 := by
    rw [hBdef, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨i, hi, rfl⟩)
    · exact hx
    · show i / g ∈ R0
      rw [div_eq_mul_inv]; exact mul_mem (apply_subset_of_isCoherentIdeal hV hI hR0 hi) gU.2.2
  have hAle : A ≤ R0 := by
    rw [hA]; unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization
    rw [Algebra.adjoin_le_iff]
    intro x hx
    apply hN
    let _ : Algebra B R0 := (Subalgebra.inclusion hBle).toRingHom.toAlgebra
    have : IsScalarTower B R0 K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact IsIntegral.tower_top hx
  have hRle : localizationAt A q ≤ R0 := by
    unfold localizationAt; rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAle hx
    · have bR0 : (b : K) ∈ R0 := hAle b.2
      have bu : IsUnitIn (localizationAt A q) (b : K) := _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.isUnitIn_localizationAt hb
      have u0 : IsUnitIn R0 (b : K) := by
        by_contra nu; exact (hdom.2 ⟨bR0, nu⟩).2 bu
      exact u0.2.2
  have e : localizationAt A q = R0 := le_antisymm hRle hdom.1
  rw [e]
  refine ⟨hsnc R0 hR0, 1, ?_⟩
  ext x; constructor
  · intro hx
    have hx' : x ∈ R0 := spanIn_subset (by rintro f ⟨R2, hR2, d2, hf⟩; exact d2.1 (apply_subset_of_isCoherentIdeal hV hJ hR2 hf)) hx
    have := smul_mem (span R0 ({1} : Set K)) (⟨x, hx'⟩ : R0) (subset_span rfl)
    have e2 : ((⟨x, hx'⟩ : R0) • (1 : K) : K) = x := by show x * 1 = x; exact mul_one x
    rw [e2] at this; exact this
  · intro hx
    exact span_mono (show ({1} : Set K) ⊆ {f | ∃ R ∈ V, Dominates R0 R ∧ f ∈ J R} from
      Set.singleton_subset_iff.2 ⟨R0, hR0, ⟨le_rfl, subset_rfl⟩, oJ⟩) hx

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
