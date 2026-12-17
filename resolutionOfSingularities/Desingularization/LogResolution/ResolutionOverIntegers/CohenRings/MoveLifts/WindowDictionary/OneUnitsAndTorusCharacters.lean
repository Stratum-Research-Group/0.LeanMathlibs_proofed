import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TwistedPointCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeparatedModels
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TwistedPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.TwistedPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UnitBallSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} (hC : UntiltFieldIsValued Vp) {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ)
include hC hξ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.norm_eq_one_of_norm_sub_one_lt_one {z : UntiltField Vp ξ} (hz : untiltFieldNorm Vp ξ (z - 1) < 1) : untiltFieldNorm Vp ξ z = 1 := by
  have h1 : untiltFieldNorm Vp ξ z ≤ 1 := by
    have e : z = (z - 1) + 1 := by ring
    rw [e]
    exact (untiltFieldNorm_add_le_max hC hξ _ _).trans (max_le hz.le (untiltFieldNorm_one hC hξ).le)
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have e : (1 : UntiltField Vp ξ) = -(z - 1) + z := by ring
  have h2 := untiltFieldNorm_add_le_max hC hξ (-(z - 1)) z
  rw [← e, untiltFieldNorm_one hC hξ, untiltFieldNorm_neg hC hξ] at h2
  exact absurd (lt_of_le_of_lt h2 (max_lt hz hlt)) (lt_irrefl 1)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.oneUnits : Subgroup (UntiltField Vp ξ)ˣ where
  carrier := {z | untiltFieldNorm Vp ξ ((z : UntiltField Vp ξ) - 1) < 1}
  one_mem' := by
    show untiltFieldNorm Vp ξ ((1 : UntiltField Vp ξ) - 1) < 1
    rw [sub_self, untiltFieldNorm_zero hC hξ]
    exact zero_lt_one
  mul_mem' := by
    intro a b ha hb
    show untiltFieldNorm Vp ξ ((a : UntiltField Vp ξ) * b - 1) < 1
    have e : (a : UntiltField Vp ξ) * b - 1 = a * (b - 1) + (a - 1) := by ring
    rw [e]
    refine lt_of_le_of_lt (untiltFieldNorm_add_le_max hC hξ _ _) (max_lt ?_ ha)
    rw [untiltFieldNorm_mul hC hξ, norm_eq_one_of_norm_sub_one_lt_one hC hξ ha, one_mul]
    exact hb
  inv_mem' := by
    intro a ha
    show untiltFieldNorm Vp ξ (((a⁻¹ : (UntiltField Vp ξ)ˣ) : UntiltField Vp ξ) - 1) < 1
    have e : ((a⁻¹ : (UntiltField Vp ξ)ˣ) : UntiltField Vp ξ) - 1
        = ((a⁻¹ : (UntiltField Vp ξ)ˣ) : UntiltField Vp ξ) * (-((a : UntiltField Vp ξ) - 1)) := by
      rw [mul_neg, mul_sub, Units.inv_mul, mul_one]; ring
    have hn : untiltFieldNorm Vp ξ ((a⁻¹ : (UntiltField Vp ξ)ˣ) : UntiltField Vp ξ) = 1 := by
      have h2 := untiltFieldNorm_mul hC hξ ((a⁻¹ : (UntiltField Vp ξ)ˣ) : UntiltField Vp ξ) (a : UntiltField Vp ξ)
      rw [Units.inv_mul, untiltFieldNorm_one hC hξ, norm_eq_one_of_norm_sub_one_lt_one hC hξ ha, mul_one] at h2
      exact h2.symm
    rw [e, untiltFieldNorm_mul hC hξ, hn, one_mul, untiltFieldNorm_neg hC hξ]
    exact ha
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {ξ : WittVector p O} {j : ℕ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.torusCharacter (γ : Fin j → (UntiltField Vp ξ)ˣ) (u : Fin j → ℤ) : UntiltField Vp ξ := ((∏ k, γ k ^ u k : (UntiltField Vp ξ)ˣ) : UntiltField Vp ξ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.unitCharacter_add (γ : Fin j → (UntiltField Vp ξ)ˣ) (l m : Fin j → ℤ) : torusCharacter γ (l + m) = torusCharacter γ l * torusCharacter γ m := by
  unfold torusCharacter
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2
  funext k
  rw [Pi.add_apply, zpow_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.unitCharacter_zero (γ : Fin j → (UntiltField Vp ξ)ˣ) : torusCharacter γ 0 = 1 := by
  simp [torusCharacter]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.prod_pow_mem_oneUnits (hC : UntiltFieldIsValued Vp) (hξ : IsDistinguished Vp ξ) (γ : Fin j → (UntiltField Vp ξ)ˣ) (hγ : ∀ k, γ k ∈ oneUnits hC hξ)
    (u : Fin j → ℤ) : (∏ k, γ k ^ u k : (UntiltField Vp ξ)ˣ) ∈ oneUnits hC hξ :=
  Subgroup.prod_mem _ fun k _ => Subgroup.zpow_mem _ (hγ k) _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.norm_unitCharacter_sub_one_lt_one (hC : UntiltFieldIsValued Vp) (hξ : IsDistinguished Vp ξ) (γ : Fin j → (UntiltField Vp ξ)ˣ) (hγ : ∀ k, γ k ∈ oneUnits hC hξ)
    (u : Fin j → ℤ) : untiltFieldNorm Vp ξ (torusCharacter γ u - 1) < 1 := prod_pow_mem_oneUnits hC hξ γ hγ u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.norm_unitCharacter_eq_one (hC : UntiltFieldIsValued Vp) (hξ : IsDistinguished Vp ξ) (γ : Fin j → (UntiltField Vp ξ)ˣ) (hγ : ∀ k, γ k ∈ oneUnits hC hξ)
    (u : Fin j → ℤ) : untiltFieldNorm Vp ξ (torusCharacter γ u) = 1 := norm_eq_one_of_norm_sub_one_lt_one hC hξ (norm_unitCharacter_sub_one_lt_one hC hξ γ hγ u)
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.untiltPoint_seminorm_zero (hC : UntiltFieldIsValued Vp) (Q : UntiltPoint Vp k K t) : Q.seminorm 0 = 0 := by
  rw [seminorm_eq_norm_eval Q Q.R.zero_mem]
  have e : (⟨0, Q.R.zero_mem⟩ : Q.R) = 0 := rfl
  rw [e, map_zero, untiltFieldNorm_zero hC Q.dist, NNReal.coe_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.untiltIdealNorm_le_of_seminorm_eq_on_span (hC : UntiltFieldIsValued Vp) {V : PointSpace k K}
    (sep : ∀ R ∈ V, ∀ R' ∈ V, ∀ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) → Dominates O R →
      Dominates O R' → R = R') {J : IdealSheaf k K} {Q Q' : UntiltPoint Vp k K t} {R : Subalgebra k K} (hRV : R ∈ V)
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) (hc' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q' R) {S : Set K} (hSR : S ⊆ R) (hJ : J R = spanIn R S)
    (hS : ∀ s ∈ S, Q'.seminorm s = Q.seminorm s) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J Q' ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J Q := by
  have uQ : ∀ R' ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R' → R' = R :=
    fun R' hR' h => MoveInvariantSeminorm.center_unique hC sep Q hR' hRV h hc
  have uQ' : ∀ R' ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q' R' → R' = R :=
    fun R' hR' h => MoveInvariantSeminorm.center_unique hC sep Q' hR' hRV h hc'
  have hz : (0 : K) ∈ J R := by
    rw [hJ]
    exact (Submodule.span R S).zero_mem
  have hM0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J Q := by
    have h0 := MoveInvariantSeminorm.valuation_le_untiltIdealNorm_of_mem hC Q hRV hc uQ hSR hJ hz
    rwa [untiltPoint_seminorm_zero hC Q] at h0
  have hsub : ∀ s ∈ S, s ∈ J R := fun s hs => by
    rw [hJ]
    exact Submodule.subset_span hs
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  refine csSup_le ⟨_, R, hRV, hc', 0, hz, rfl⟩ ?_
  rintro t ⟨R', hR', hcR', f, hf, rfl⟩
  obtain rfl := uQ' R' hR' hcR'
  rw [hJ] at hf
  refine (MoveInvariantSeminorm.seminorm_le_of_mem_spanIn hC Q' hc' hSR _ hM0 (fun s hs => ?_) f hf).2
  rw [hS s hs]
  exact MoveInvariantSeminorm.valuation_le_untiltIdealNorm_of_mem hC Q hRV hc uQ hSR hJ (hsub s hs)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.untiltIdealNorm_eq_of_seminorm_eq_on_span (hC : UntiltFieldIsValued Vp) {V : PointSpace k K}
    (sep : ∀ R ∈ V, ∀ R' ∈ V, ∀ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) → Dominates O R →
      Dominates O R' → R = R') {J : IdealSheaf k K} {Q Q' : UntiltPoint Vp k K t} {R : Subalgebra k K} (hRV : R ∈ V)
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) (hc' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q' R) {S : Set K} (hSR : S ⊆ R) (hJ : J R = spanIn R S)
    (hS : ∀ s ∈ S, Q'.seminorm s = Q.seminorm s) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J Q' = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J Q :=
  le_antisymm (untiltIdealNorm_le_of_seminorm_eq_on_span hC sep hRV hc hc' hSR hJ hS)
    (untiltIdealNorm_le_of_seminorm_eq_on_span hC sep hRV hc' hc hSR hJ fun s hs => (hS s hs).symm)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization
