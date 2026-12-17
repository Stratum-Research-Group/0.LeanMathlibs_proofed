import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.UnitScalingLaurentMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormConstantOnBallIff
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem supNormOnBall_le_idealNorm_iff_isBallInUnitBall (hL : AlgebraicLemmas vk) (hC : LogTaylorCalculus vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hBU : BoundedOnBlowupAndDivisors vk) (hSA : CoeffSpanProperties vk)
    (A : LocalizedFrame vk) (t W : IdealSheaf vk A.K) (w : A.Point) (x y : Subalgebra vk.integer A.K) (c : LogCoordinates y (A.boundaryIdeal y))
    (τ : PowerSeriesHom vk A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (r : ℝ) (ht : A.F.IsAdmissibleIdeal A.variety t) (hW : A.F.IsAdmissibleIdeal A.variety W)
    (hw : w ∈ A.F.tube A.variety) (hx : IsCenterOnModel A.F W w x) (hy : IsCenterOnModel A.F t w y) (hxy : Dominates x y) (hτ : IsDeformationMap τ)
    (hT : IsLogTranslation c 1 τ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (supNormOnBall A.F t W r w ≤ A.idealNorm W w ↔ IsBallInUnitBall A.boundaryIdeal τ x w r) := by
  obtain ⟨R₁, p, s, T, hR₁, hd, hp, hpR, hpU, -, hTR, hsT, hSpanEq, hTs, hxsp, hnorm, hsU⟩ :=
    exists_normalizedBlowupChart_of_dominates hL A.pp hW hw hx hy hxy
  have hcx := hx.2
  have hcy := hy.2
  have hdx : Dominates x R₁ := dominates_trans hxy hd
  have hyPt : IsPoint y := isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1
  have hxPt : IsPoint x := isPoint_of_mem_normalizedBlowup hL A.F.var hW.1 hx.1
  have hyloc : IsLocalSubalgebra y := (hL.base.pt hyPt).1
  have hxloc : IsLocalSubalgebra x := (hL.base.pt hxPt).1
  have hπy : A.boundaryIdeal y = span y {p} := pullback_eq_span_of_dominates hL hR₁ hp hyloc hd
  have hπyR : A.boundaryIdeal y ⊆ y := by
    rw [hπy]; exact spanIn_subset_of_subset (by simpa using hd.1 hpR)
  have hp0 : p ≠ 0 := hpU.2.1
  have hkeep : MapsCoeffsInto τ (y : Set A.K) := mapsCoeffsInto_of_isLogTranslation hL hyPt c τ hτ hT
  have hpBd : IsBoundedOnPolydisc w (fun _ => r) (τ p) (w.v p) :=
    isBoundedOnPolydisc_of_hasCoeffsIn_span hWeightedBoundProperties hcy (hasCoeffsIn_span_apply_boundaryGenerator hL hSA hyPt hπyR c τ hτ hT hπy hp0) (hd.1 hpR) hr0 hr1
  have hρ : ∀ _ : Fin c.r ⊕ Fin c.c ⊕ Fin c.d, (0 : ℝ) ≤ r := fun _ => hr0
  have hpx : p ∈ x := hdx.1 hpR
  have monoBd : (∀ f ∈ x, IsBoundedOnPolydisc w (fun _ => r) (τ f) 1) → ∀ m ∈ x, p ∈ radical x {m} →
      IsBoundedOnPolydisc w (fun _ => r) (τ m) (w.v m) :=
    fun h m hm hpm => hBU.mono τ hρ hτ hcx.1 h hpx hpU hpBd hm hpm
  have hTay := (hC.taylor_expansion A.K A.j A.F t W ht hW w hw y hy c τ hτ hT).2 r hr0 hr1
  have hpullW : pullback A.F.X W y = span y (W R₁) := hL.idls.pull_at A.F.var hR₁ hyloc hd
  have hpullx : pullback A.F.X W y ⊆ span x {s} := by
    rw [hpullW, hSpanEq]; exact spanIn_subset_spanIn hxy.1 (spanIn_subset_spanIn hdx.1 hTs)
  have hTy : T ⊆ y := fun z hz => hd.1 (hTR hz)
  have hTpull : T ⊆ pullback A.F.X W y := by
    rw [hpullW, hSpanEq]; exact fun z hz => subset_spanIn _ _ (subset_spanIn _ _ hz)
  have hnm : A.idealNorm W w = w.v s := hnorm
  constructor
  · intro hB
    have hbd : ∀ f ∈ pullback A.F.X W y, ∀ d, w.v (coeff d (τ f)) * r ^ Finsupp.degree d ≤ w.v s :=
      fun f hf d => (hTay.1 f hf d).trans (hnm ▸ hB)
    have hyBd : ∀ f ∈ y, IsBoundedOnPolydisc w (fun _ => r) (τ f) 1 :=
      fun f hf => hWeightedBoundProperties.keeps hcy (fun _ => ⟨hr0, hr1⟩) (hkeep f hf)
    have hTBd : ∀ f ∈ T, IsBoundedOnPolydisc w (fun _ => r) (τ f) (w.v s) := fun f hf =>
      ⟨fun d => hcy.1 (hkeep f (hTy hf) d), fun d => by rw [hWeightedBoundProperties.rp_const]; exact hbd f (hTpull hf) d⟩
    have hall : ∀ f ∈ x, IsBoundedOnPolydisc w (fun _ => r) (τ f) 1 :=
      hBU.up τ hρ hτ (hL.base.pt hyPt).2.1 hcy.1 hTy hsT hsU hyBd hTBd hxsp hcx
    exact ⟨hall, fun m hm => monoBd hall m hm.1 ((mem_monomials_pullback_iff_mem_radical hL hR₁ hp hxloc hdx).1 hm).2.2⟩
  · intro hBall
    have hall := hBall.1
    have hsx : s ∈ x := hdx.1 (hTR hsT)
    have hprad : p ∈ radical x {s} := by
      have h1 : p ∈ pullback A.F.X A.F.π R₁ :=
        subset_spanIn _ _ ⟨R₁, hR₁, ⟨le_rfl, subset_rfl⟩, by rw [hp]; exact subset_spanIn _ _ rfl⟩
      obtain ⟨-, n, hn⟩ := hW.2.2 R₁ hR₁ h1
      refine ⟨hpx, n, spanIn_subset_spanIn hdx.1 ?_ hn⟩
      rw [hSpanEq]; exact spanIn_subset_spanIn hdx.1 hTs
    have hsBd := monoBd hall s hsx hprad
    obtain ⟨f, hf, d, hfd⟩ := hTay.2
    rw [← hfd, hnm]
    obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton.1 (hpullx hf)
    have hm := (hWeightedBoundProperties.mul hρ (hall a ha) hsBd).2 d
    rw [← map_mul, one_mul, hWeightedBoundProperties.rp_const] at hm
    exact hm

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormConstantOnBallIff
