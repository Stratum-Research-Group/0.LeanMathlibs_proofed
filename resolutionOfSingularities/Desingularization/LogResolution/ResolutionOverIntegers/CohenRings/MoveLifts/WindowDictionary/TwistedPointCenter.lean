import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TwistedPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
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
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable {j : ℕ} (G : TorusGrading k K j) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) (χ : (Fin j → ℤ) → UntiltField Vp P.ξ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.seminorm_eq_norm_eval {x : K} (hx : x ∈ P.R) : P.seminorm x = (untiltFieldNorm Vp P.ξ (P.η ⟨x, hx⟩) : ℝ) := by
  rw [UntiltPoint.seminorm, dif_pos hx]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.norm_twist_sub_eval_lt_one (hC : UntiltFieldIsValued Vp) (B : Subalgebra k K) (hB : G.IsHomogeneous B) (hBP : B ≤ P.R)
    (hχ1 : ∀ l, untiltFieldNorm Vp P.ξ (χ l - 1) < 1) (hle : ∀ x ∈ B, P.seminorm x ≤ 1) {x : K} (hx : x ∈ B) :
    untiltFieldNorm Vp P.ξ (twist G P χ x - P.η ⟨x, hBP hx⟩) < 1 := by
  have h1 : x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule B := hB hx
  obtain ⟨_, h⟩ := Submodule.iSup_induction (fun l => G.pc l ⊓ Subalgebra.toSubmodule B)
    (motive := fun x => ∃ hxB : x ∈ B, untiltFieldNorm Vp P.ξ (twist G P χ x - P.η ⟨x, hBP hxB⟩) < 1) h1
    (fun l y hy => ⟨hy.2, by
      rw [twist_of_mem_homogeneousPiece G P χ (⟨hy.1, hBP hy.2⟩ : y ∈ homogeneousPiece G P l)]
      rw [show χ l * P.η ⟨y, hBP hy.2⟩ - P.η ⟨y, hBP hy.2⟩ = (χ l - 1) * P.η ⟨y, hBP hy.2⟩ by ring,
        untiltFieldNorm_mul hC P.dist]
      have hv : untiltFieldNorm Vp P.ξ (P.η ⟨y, hBP hy.2⟩) ≤ 1 := by
        have := hle y hy.2
        rw [seminorm_eq_norm_eval P (hBP hy.2)] at this
        exact_mod_cast this
      calc _ ≤ untiltFieldNorm Vp P.ξ (χ l - 1) * 1 := mul_le_mul_of_nonneg_left hv zero_le
        _ < 1 := by rw [mul_one]; exact hχ1 l⟩)
    ⟨zero_mem _, by
      rw [twist_zero]
      show untiltFieldNorm Vp P.ξ (0 - P.η 0) < 1
      rw [map_zero, sub_zero, untiltFieldNorm_zero hC P.dist]; exact zero_lt_one⟩
    (fun x y hx hy => by
      obtain ⟨hx, ex⟩ := hx
      obtain ⟨hy, ey⟩ := hy
      refine ⟨add_mem hx hy, ?_⟩
      rw [twist_add G P χ (mem_gradedSupport_of_isHomogeneous G P hB hBP hx) (mem_gradedSupport_of_isHomogeneous G P hB hBP hy)]
      have e : P.η ⟨x + y, hBP (add_mem hx hy)⟩ = P.η ⟨x, hBP hx⟩ + P.η ⟨y, hBP hy⟩ :=
        map_add P.η ⟨x, hBP hx⟩ ⟨y, hBP hy⟩
      rw [e, show twist G P χ x + twist G P χ y - (P.η ⟨x, hBP hx⟩ + P.η ⟨y, hBP hy⟩) =
        (twist G P χ x - P.η ⟨x, hBP hx⟩) + (twist G P χ y - P.η ⟨y, hBP hy⟩) by ring]
      exact lt_of_le_of_lt (untiltFieldNorm_add_le_max hC P.dist _ _) (max_lt ex ey))
  exact h

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable {j : ℕ} (G : TorusGrading k K j) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) (χ : (Fin j → ℤ) → UntiltField Vp P.ξ)
variable [IsDomain (UntiltRing Vp P.ξ)] (B : Subalgebra k K) (hB : G.IsHomogeneous B) (hBP : B ≤ P.R)
  (hχ : ∀ l m, χ (l + m) = χ l * χ m) (hχ0 : χ 0 = 1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization.twistedPoint_isCenter (hC : UntiltFieldIsValued Vp) (hχ1 : ∀ l, untiltFieldNorm Vp P.ξ (χ l - 1) < 1) {R : Subalgebra k K}
    (hRB : R ∈ spec B) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter (twistedPoint G P χ B hB hBP hχ hχ0) R := by
  obtain ⟨q, hq, rfl⟩ := hRB
  have hle : ∀ x ∈ B, P.seminorm x ≤ 1 := fun x hx => (hc.2 x (le_localizationAt B q hx)).1
  have hd := P.dist
  have hB1 : ∀ (x : K) (hx : x ∈ B), untiltFieldNorm Vp P.ξ (twist G P χ x) ≤ 1 ∧
      (untiltFieldNorm Vp P.ξ (twist G P χ x) < 1 ↔ (x ∈ B ∧ ∀ hx' : x ∈ B, (⟨x, hx'⟩ : B) ∈ q)) := by
    intro x hx
    have hcl := norm_twist_sub_eval_lt_one G P χ hC B hB hBP hχ1 hle hx
    have hv : untiltFieldNorm Vp P.ξ (P.η ⟨x, hBP hx⟩) ≤ 1 := by
      have := hle x hx; rw [seminorm_eq_norm_eval P (hBP hx)] at this; exact_mod_cast this
    obtain ⟨h1, h2⟩ := untiltFieldNorm_lt_one_iff_of_sub_lt_one hC hd hcl hv
    refine ⟨h1, h2.trans ⟨fun hlt => ⟨hx, fun hx' => ?_⟩, fun ⟨_, hq'⟩ => ?_⟩⟩
    · have hlt' : P.seminorm x < 1 := by rw [seminorm_eq_norm_eval P (hBP hx)]; exact_mod_cast hlt
      have hn := ((hc.2 x (le_localizationAt B q hx)).2).1 hlt'
      by_contra hnq
      exact hn ((isUnitIn_localizationAt_iff hq ⟨x, hx'⟩).2 hnq)
    · have hn : ¬ IsUnitIn (localizationAt B q) x := fun hU => ((isUnitIn_localizationAt_iff hq ⟨x, hx⟩).1 hU) (hq' hx)
      have := ((hc.2 x (le_localizationAt B q hx)).2).2 hn
      rw [seminorm_eq_norm_eval P (hBP hx)] at this; exact_mod_cast this
  have hqg : twistKer G P χ B hB hBP hχ hχ0 ≤ q := by
    intro b hb
    have e3 : twist G P χ b = 0 := (RingHom.mem_ker).1 hb
    have hlt : untiltFieldNorm Vp P.ξ (twist G P χ b) < 1 := by rw [e3, untiltFieldNorm_zero hC hd]; exact zero_lt_one
    exact ((hB1 b b.2).2.1 hlt).2 b.2
  have hunit : ∀ s : B, s ∉ q → untiltFieldNorm Vp P.ξ (twist G P χ s) = 1 := by
    intro s hs
    exact le_antisymm (hB1 s s.2).1 (not_lt.1 fun hlt => hs (((hB1 s s.2).2.1 hlt).2 s.2))
  have hRle : localizationAt B q ≤ (twistedPoint G P χ B hB hBP hχ hχ0).R := by
    intro x hx
    obtain ⟨a, s, hs, e⟩ := (mem_localizationAt_iff hq).1 hx
    exact (mem_localizationAt_iff (instIsPrimeTwistKer G P χ B hB hBP hχ hχ0)).2 ⟨a, s, fun h => hs (hqg h), e⟩
  refine ⟨hRle, fun f hf => ?_⟩
  obtain ⟨a, s, hs, e⟩ := (mem_localizationAt_iff hq).1 hf
  have hfs : f * s = a := by rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hs)]
  have key := localizedTwist_mul_twist_eq G P χ B hB hBP hχ hχ0 ⟨f, hRle hf⟩ a s hfs
  have hvg : (twistedPoint G P χ B hB hBP hχ hχ0).seminorm f = untiltFieldNorm Vp P.ξ (twist G P χ a) := by
    rw [seminorm_eq_norm_eval _ (hRle hf)]
    have e4 := congrArg (untiltFieldNorm Vp P.ξ) key
    rw [untiltFieldNorm_mul hC hd, hunit s hs, mul_one] at e4
    exact congrArg _ e4
  have hvP : P.seminorm f = untiltFieldNorm Vp P.ξ (P.η ⟨a, hBP a.2⟩) := by
    have hfP : f ∈ P.R := hc.1 hf
    rw [seminorm_eq_norm_eval _ hfP]
    have e5 : P.η ⟨f, hfP⟩ * P.η ⟨s, hBP s.2⟩ = P.η ⟨a, hBP a.2⟩ := by
      rw [← map_mul]; exact congrArg P.η (Subtype.ext hfs)
    have hsP : untiltFieldNorm Vp P.ξ (P.η ⟨s, hBP s.2⟩) = 1 := by
      have h1 := (hle s s.2)
      have h2 : ¬ P.seminorm s < 1 := fun hlt => ((hc.2 s (le_localizationAt B q s.2)).2.1 hlt) (isUnit_localizationAt_of_not_mem hs)
      rw [seminorm_eq_norm_eval P (hBP s.2)] at h1 h2
      exact le_antisymm (by exact_mod_cast h1) (by exact_mod_cast not_lt.1 h2)
    have e6 := congrArg (untiltFieldNorm Vp P.ξ) e5
    rw [untiltFieldNorm_mul hC hd, hsP, mul_one] at e6
    exact congrArg _ e6
  have hPc := hc.2 f hf
  obtain ⟨hb1, hb2⟩ := hB1 a a.2
  have hcl := norm_twist_sub_eval_lt_one G P χ hC B hB hBP hχ1 hle a.2
  have hv : untiltFieldNorm Vp P.ξ (P.η ⟨a, hBP a.2⟩) ≤ 1 := by
    have := hle a a.2; rw [seminorm_eq_norm_eval P (hBP a.2)] at this; exact_mod_cast this
  obtain ⟨-, h3⟩ := untiltFieldNorm_lt_one_iff_of_sub_lt_one hC hd hcl hv
  refine ⟨by rw [hvg]; exact_mod_cast hb1, ?_⟩
  rw [hvg, ← hPc.2, hvP]
  constructor
  · intro h; exact_mod_cast h3.1 (by exact_mod_cast h)
  · intro h; exact_mod_cast h3.2 (by exact_mod_cast h)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization
