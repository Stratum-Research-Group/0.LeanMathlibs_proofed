import Desingularization.SemistableReduction.PolydiscInvariance.BallSupremumIdealNorm
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.LogTranslationCoeffSpans
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.ConstantNormIffBallInUnitBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.ballSup_le_idealNorm_iff (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hWeightedBoundProperties : WeightedBoundProperties k) (hBU : BoundednessLiftsToBlowup k) (hSA : CoeffSpanProperties k)
    (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (t W : Desingularization.LogRegularModels.IdealSheaf k A.K) (w : A.Point) (x y : Subalgebra k A.K) (c : Desingularization.LogRegularModels.LogCoordinates y (A.uniformizerIdeal y))
    (τ : SeriesAlgHom k A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (r : ℝ) (ht : A.F.IsAdmissibleIdeal A.space t) (hW : A.F.IsAdmissibleIdeal A.space W)
    (hw : w ∈ A.F.tube A.space) (hx : IsCenterOnNormalizedBlowup A.F W w x) (hy : IsCenterOnNormalizedBlowup A.F t w y) (hxy : Desingularization.LogRegularModels.Dominates x y) (hτ : IsDeformation τ)
    (hT : IsLogTranslation c 1 τ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (ballSup A.F t W r w ≤ A.idealNorm W w ↔ BallInUnitBall A.uniformizerIdeal τ x w r) := by
  obtain ⟨R₁, p, s, T, hR₁, hd, hp, hpR, hpU, -, hTR, hsT, hSpanEq, hTs, hxsp, hnorm, hsU⟩ :=
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.exists_generator_attaining_idealNorm_of_dominates hL A.pp hW hw hx hy hxy
  have hcx := hx.2
  have hcy := hy.2
  have hdx : Desingularization.LogRegularModels.Dominates x R₁ := dominates_trans hxy hd
  have hyPt : IsPoint y := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1
  have hxPt : IsPoint x := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.isPoint_of_mem_normalizedBlowup hL A.F.var hW.1 hx.1
  have hyloc : IsLocalSubalgebra y := (hL.base.pt hyPt).1
  have hxloc : IsLocalSubalgebra x := (hL.base.pt hxPt).1
  have hπy : A.uniformizerIdeal y = Desingularization.LogRegularModels.spanIn y {p} := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.pullback_boundaryIdeal_eq_spanIn_singleton hL hR₁ hp hyloc hd
  have hπyR : A.uniformizerIdeal y ⊆ y := by
    rw [hπy]; exact spanIn_subset_of_subset (by simpa using hd.1 hpR)
  have hp0 : p ≠ 0 := hpU.2.1
  have hkeep : PreservesCoeffs τ (y : Set A.K) := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.preservesCoeffs_of_isLogTranslation hL hyPt c τ hτ hT
  have hpBd : IsBoundedOnPolydisc w (fun _ => r) (τ p) (w.v p) :=
    isBoundedOnPolydisc_of_hasCoeffsIn_spanIn hWeightedBoundProperties hcy (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.hasCoeffsIn_spanIn_apply_generator_of_isLogTranslation hL hSA hyPt hπyR c τ hτ hT hπy hp0) (hd.1 hpR) hr0 hr1
  have hρ : ∀ _ : Fin c.r ⊕ Fin c.c ⊕ Fin c.d, (0 : ℝ) ≤ r := fun _ => hr0
  have hpx : p ∈ x := hdx.1 hpR
  have monoBd : (∀ f ∈ x, IsBoundedOnPolydisc w (fun _ => r) (τ f) 1) → ∀ m ∈ x, p ∈ Desingularization.LogRegularModels.radical x {m} →
      IsBoundedOnPolydisc w (fun _ => r) (τ m) (w.v m) :=
    fun h m hm hpm => hBU.mono τ hρ hτ hcx.1 h hpx hpU hpBd hm hpm
  have hTay := (hC.taylorExpansion A.K A.j A.F t W ht hW w hw y hy c τ hτ hT).2 r hr0 hr1
  have hpullW : Desingularization.LogRegularModels.pullback A.F.X W y = Desingularization.LogRegularModels.spanIn y (W R₁) := hL.idls.pull_at A.F.var hR₁ hyloc hd
  have hpullx : Desingularization.LogRegularModels.pullback A.F.X W y ⊆ Desingularization.LogRegularModels.spanIn x {s} := by
    rw [hpullW, hSpanEq]; exact spanIn_subset_spanIn hxy.1 (spanIn_subset_spanIn hdx.1 hTs)
  have hTy : T ⊆ y := fun z hz => hd.1 (hTR hz)
  have hTpull : T ⊆ Desingularization.LogRegularModels.pullback A.F.X W y := by
    rw [hpullW, hSpanEq]; exact fun z hz => subset_spanIn _ _ (subset_spanIn _ _ hz)
  have hnm : A.idealNorm W w = w.v s := hnorm
  constructor
  · intro hB
    have hbd : ∀ f ∈ Desingularization.LogRegularModels.pullback A.F.X W y, ∀ d, w.v (coeff d (τ f)) * r ^ Finsupp.degree d ≤ w.v s :=
      fun f hf d => (hTay.1 f hf d).trans (hnm ▸ hB)
    have hyBd : ∀ f ∈ y, IsBoundedOnPolydisc w (fun _ => r) (τ f) 1 :=
      fun f hf => hWeightedBoundProperties.keeps hcy (fun _ => ⟨hr0, hr1⟩) (hkeep f hf)
    have hTBd : ∀ f ∈ T, IsBoundedOnPolydisc w (fun _ => r) (τ f) (w.v s) := fun f hf =>
      ⟨fun d => hcy.1 (hkeep f (hTy hf) d), fun d => by rw [hWeightedBoundProperties.rp_const]; exact hbd f (hTpull hf) d⟩
    have hall : ∀ f ∈ x, IsBoundedOnPolydisc w (fun _ => r) (τ f) 1 :=
      hBU.up τ hρ hτ (hL.base.pt hyPt).2.1 hcy.1 hTy hsT hsU hyBd hTBd hxsp hcx
    exact ⟨hall, fun m hm => monoBd hall m hm.1 ((_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.mem_monomials_pullback_iff hL hR₁ hp hxloc hdx).1 hm).2.2⟩
  · intro hBall
    have hall := hBall.1
    have hsx : s ∈ x := hdx.1 (hTR hsT)
    have hprad : p ∈ Desingularization.LogRegularModels.radical x {s} := by
      have h1 : p ∈ Desingularization.LogRegularModels.pullback A.F.X A.F.π R₁ :=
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

end Desingularization.SemistableReduction.CubeTranslations.ConstantNormIffBallInUnitBall
