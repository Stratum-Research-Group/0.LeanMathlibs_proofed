import Desingularization.SemistableReduction.LocalDominatingModels.StableIdealOfGammaRadius
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.SuccPowIdeal
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes.ExistsGammaRadius
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.exists_isStable_idealNorm_eq_gammaRadius (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (DE : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsStableIdealNormEq k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {s I p : Desingularization.LogRegularModels.IdealSheaf k A.K} {ν : ℕ}
    (hs : A.IsStable s) (hI : A.IsStable I) (hp : A.IsStable p) (hν : 1 ≤ ν) :
    ∃ (a b c E D : Desingularization.LogRegularModels.IdealSheaf k A.K) (d : ℕ), A.IsStable a ∧ A.IsStable b ∧ A.IsStable c ∧ A.IsStable E ∧ A.IsStable D ∧ 0 < d ∧
    (∀ t : Desingularization.LogRegularModels.IdealSheaf k A.K, A.F.IsAdmissibleIdeal A.space t → ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space t, IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space E) R →
      IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space p) R ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space b) R ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space c) R ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space s) R ∧
      IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space (addIdeal D c)) R) ∧
    (∀ w ∈ A.F.tube A.space, A.ModelBoundsTaylorNorm s p w → A.ModelBoundsTaylorNorm s c w → A.ModelBoundsTaylorNorm s D w → A.ModelBoundsTaylorNorm s E w) ∧
    ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenterOnBlowup A.F s w →
      A.idealNorm c w = A.idealNorm s w ^ d * ballSup A.F s I 1 w ∧ A.idealNorm D w = A.idealNorm s w ^ d * maxDerivNorm A.F s (BirationalAlgebra.integralClosureIdeal I) ν w ∧
      A.idealNorm b w = A.idealNorm c w ^ ν.factorial ∧ A.idealNorm a w = A.idealNorm b w * _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s (BirationalAlgebra.integralClosureIdeal I) ν w ^ ν.factorial ∧
      A.idealNorm a w ≤ A.idealNorm b w ∧ A.ModelBoundsTaylorNorm s c w ∧
      (maxDerivNorm A.F s (BirationalAlgebra.integralClosureIdeal I) ν w = ballSup A.F s (BirationalAlgebra.integralClosureIdeal I) 1 w → A.ModelBoundsTaylorNorm s D w) := by
  obtain ⟨hI', hSI⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.isStable_integralClosureIdeal L FC A hI
  set I' := BirationalAlgebra.integralClosureIdeal I with hI'def
  obtain ⟨ν₀, hν₀⟩ := C.bound _ _ _ s I' hs.1 hI'.1
  have hD := fun n => DE A s I' n hs hI' hSI
  choose D₀ e hD₀ using hD
  set N := max ν ν₀ with hN
  set d := (Finset.range (N + 1)).sup e + 1 with hd
  have hed : ∀ n ≤ N, e n ≤ d := fun n hn =>
    le_trans (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hn))) (Nat.le_succ _)
  have hst := C.see.st A
  set Dm : ℕ → Desingularization.LogRegularModels.IdealSheaf k A.K := fun n => mulIdeal (D₀ n) (powIdeal s (d - e n)) with hDm
  have hDmst : ∀ n, A.IsStable (Dm n) := fun n => (hst.2.2 _ _ (hD₀ n).1 ((hst.2.2 s s hs hs).2.2 _)).1
  have hDmnm : ∀ n ≤ N, ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenterOnBlowup A.F s w →
      A.idealNorm (Dm n) w = A.idealNorm s w ^ d * maxDerivNorm A.F s I' n w := by
    intro n hn w hw hg
    have h0 := (hD₀ n).2 w hw hg
    simp only [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.idealNorm] at h0 ⊢
    show Desingularization.LogRegularModels.idealNorm A.F.X (mulIdeal (D₀ n) (powIdeal s (d - e n))) w = _
    have hpowQ := ((hst.2.2 s s hs hs).2.2 (d - e n)).1.1
    rw [(L.valuation_point.norm_ops A.F.var (hD₀ n).1.1.1 hpowQ hw.2.2).1, (L.valuation_point.norm_ops A.F.var hs.1.1 hs.1.1 hw.2.2).2.2.1, h0]
    conv_rhs => rw [← Nat.add_sub_cancel' (hed n hn), pow_add]
    ring
  set M := ν.factorial with hM
  have hMpos : 0 < M := Nat.factorial_pos ν
  set c := Dm ν₀ with hc
  set D := Dm ν with hDdef
  set T : ℕ → Desingularization.LogRegularModels.IdealSheaf k A.K := fun n => mulIdeal (powIdeal (Dm n) (M / (ν - n))) (powIdeal c (M - M / (ν - n))) with hT
  have hTst : ∀ n, A.IsStable (T n) := fun n =>
    (hst.2.2 _ _ ((hst.2.2 _ _ (hDmst n) (hDmst n)).2.2 _) ((hst.2.2 _ _ (hDmst ν₀) (hDmst ν₀)).2.2 _)).1
  set b := succPowIdeal c (M - 1) with hb
  set a := partialSumIdeal T (ν - 1) with ha
  set E := mulIdeal (mulIdeal (mulIdeal (mulIdeal p c) D) s) (addIdeal D c) with hE
  have hcst : A.IsStable c := hDmst ν₀
  have hDst : A.IsStable D := hDmst ν
  have hbst : A.IsStable b := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.isStable_succPowIdeal C A hcst _
  have hast : A.IsStable a := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.isStable_partialSumIdeal C A hTst _
  have hm := fun x y (hx : A.IsStable x) (hy : A.IsStable y) => (hst.2.2 x y hx hy).1
  have hadd : A.IsStable (addIdeal D c) := (hst.2.2 D c hDst hcst).2.1
  have hEst : A.IsStable E := hm _ _ (hm _ _ (hm _ _ (hm _ _ hp hcst) hDst) hs) hadd
  refine ⟨a, b, c, E, D, d, hast, hbst, hcst, hEst, hDst, Nat.succ_pos _, ?_, ?_, ?_⟩
  · intro t ht R hR hER
    have pm := fun x y (hx : A.IsStable x) (hy : A.IsStable y) => C.cn.pr_mul ht hx.1 hy.1 hR
    obtain ⟨h4, h5⟩ := (pm _ _ (hm _ _ (hm _ _ (hm _ _ hp hcst) hDst) hs) hadd).1 hER
    obtain ⟨h3, hsR⟩ := (pm _ _ (hm _ _ (hm _ _ hp hcst) hDst) hs).1 h4
    obtain ⟨h2, -⟩ := (pm _ _ (hm _ _ hp hcst) hDst).1 h3
    obtain ⟨hpR, hcR⟩ := (pm _ _ hp hcst).1 h2
    exact ⟨hpR, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.isPrincipalAt_pullback_succPowIdeal C A ht hcst hR hcR _, hcR, hsR, h5⟩
  · intro w hw hsp hsc hsD
    have hg : IsLogRegularAtCenterOnBlowup A.F s w := (C.see.ops A s p p hs.1 hp.1 hp.1 w hw).2.2.2.2.1 hsp
    have hss : A.ModelBoundsTaylorNorm s s w := ((C.see.ops A s s s hs.1 hs.1 hs.1 w hw).2.2.2.2.2 hg).1
    have ops := fun x y (hx : A.IsStable x) (hy : A.IsStable y) => C.see.ops A s x y hs.1 hx.1 hy.1 w hw
    refine (ops _ _ (hm _ _ (hm _ _ (hm _ _ hp hcst) hDst) hs) hadd).1.2 ⟨?_, (ops D c hDst hcst).2.1 hsD hsc⟩
    refine (ops _ _ (hm _ _ (hm _ _ hp hcst) hDst) hs).1.2 ⟨?_, hss⟩
    refine (ops _ _ (hm _ _ hp hcst) hDst).1.2 ⟨?_, hsD⟩
    exact (ops _ _ hp hcst).1.2 ⟨hsp, hsc⟩
  · intro w hw hg
    have hB' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.ballSup_one_pos C A hs.1 hI'.1 hw hg
    have hspos : 0 < A.idealNorm s w := ((C.num _ _ _ s s hs.1 hs.1 w hw).2 hg).2.1
    have hS : 0 < A.idealNorm s w ^ d := pow_pos hspos d
    have hBicl : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s I' r w = ballSup A.F s I r w :=
      fun r h0 h1 => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.ballSup_integralClosureIdeal C A hs.1 hw hg L hI.1 hI'.1 r h0 h1
    have hcn : A.idealNorm c w = A.idealNorm s w ^ d * ballSup A.F s I' 1 w :=
      (hDmnm ν₀ (le_max_right _ _) w hw hg).trans (by rw [hν₀ w hw hg])
    have hcn' : A.idealNorm c w = A.idealNorm s w ^ d * ballSup A.F s I 1 w := by rw [hcn, hBicl 1 zero_le_one le_rfl]
    have hDn : A.idealNorm D w = A.idealNorm s w ^ d * maxDerivNorm A.F s I' ν w := hDmnm ν (le_max_left _ _) w hw hg
    have hbn : A.idealNorm b w = A.idealNorm c w ^ M := by rw [hb, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.idealNorm_succPowIdeal L C A hcst hw, Nat.sub_add_cancel hMpos]
    have hcpos : 0 < A.idealNorm c w := by rw [hcn]; exact mul_pos hS hB'
    have hbpos : 0 < A.idealNorm b w := by rw [hbn]; exact pow_pos hcpos M
    set x : ℕ → ℝ := fun n => maxDerivNorm A.F s I' n w / ballSup A.F s I' 1 w with hx
    have hxc : ∀ n, 0 ≤ x n ∧ x n ≤ 1 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.maxDerivNorm_div_ballSup_one_nonneg_and_le_one C A hs.1 hI'.1 hw hg
    have hTn : ∀ n < ν, A.idealNorm (T n) w = A.idealNorm b w * x n ^ (M / (ν - n)) := by
      intro n hn
      have hq : M / (ν - n) ≤ M := Nat.div_le_self _ _
      show Desingularization.LogRegularModels.idealNorm A.F.X (mulIdeal (powIdeal (Dm n) (M / (ν - n))) (powIdeal c (M - M / (ν - n)))) w = _
      have hp1 := ((hst.2.2 _ _ (hDmst n) (hDmst n)).2.2 (M / (ν - n))).1.1
      have hp2 := ((hst.2.2 _ _ hcst hcst).2.2 (M - M / (ν - n))).1.1
      rw [(L.valuation_point.norm_ops A.F.var hp1 hp2 hw.2.2).1,
        (L.valuation_point.norm_ops A.F.var (hDmst n).1.1 (hDmst n).1.1 hw.2.2).2.2.1,
        (L.valuation_point.norm_ops A.F.var hcst.1.1 hcst.1.1 hw.2.2).2.2.1]
      have e1 : Desingularization.LogRegularModels.idealNorm A.F.X (Dm n) w = A.idealNorm s w ^ d * (x n * ballSup A.F s I' 1 w) := by
        rw [show x n * ballSup A.F s I' 1 w = maxDerivNorm A.F s I' n w by simp only [hx]; rw [div_mul_cancel₀ _ hB'.ne']]
        exact hDmnm n (le_trans hn.le (le_max_left _ _)) w hw hg
      have e2 : Desingularization.LogRegularModels.idealNorm A.F.X c w = A.idealNorm s w ^ d * ballSup A.F s I' 1 w := hcn
      have e3 : A.idealNorm b w = (A.idealNorm s w ^ d * ballSup A.F s I' 1 w) ^ M := by rw [hbn, hcn]
      rw [e1, e2, e3]; exact mul_pow_mul_pow_sub_eq_pow_mul_pow hq
    obtain ⟨hall, n₀, hn₀, heq⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.idealNorm_partialSumIdeal_isGreatest L C A hTst hw (ν - 1)
    have hn₀' : n₀ < ν := by omega
    have hmax : ∀ n < ν, x n ^ (M / (ν - n)) ≤ x n₀ ^ (M / (ν - n₀)) := by
      intro n hn
      have h := hall n (by omega)
      rw [heq, hTn n hn, hTn n₀ hn₀'] at h
      exact le_of_mul_le_mul_left h hbpos
    have hgam := pow_eq_sSup_rpow_pow_factorial hν x (fun n => (hxc n).1) hn₀' hmax
    have han : A.idealNorm a w = A.idealNorm b w * _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s I' ν w ^ M := by
      rw [ha, heq, hTn n₀ hn₀', hgam]; rfl
    have hg1 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s I' ν w ≤ 1 := sSup_rpow_inv_sub_le_one hν x hxc
    have hg0 : 0 ≤ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s I' ν w := sSup_rpow_inv_sub_nonneg hν x (fun n => (hxc n).1)
    refine ⟨hcn', hDn, hbn, han, ?_, ?_, ?_⟩
    · rw [han]; exact mul_le_of_le_one_right hbpos.le (pow_le_one₀ hg0 hg1)
    · refine ((C.num _ _ _ s c hs.1 hcst.1 w hw).1).2 ⟨hg, ?_⟩
      obtain ⟨η, hη, hgη, hsη, hJη⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.exists_gaussPoint_ball C A hs.1 hw hg 1 zero_le_one le_rfl
      rw [← (hJη c hcst.1).1]
      have h1 := hDmnm ν₀ (le_max_right _ _) η hη hgη
      rw [hν₀ η hη hgη, (hJη I' hI'.1).2 1 zero_le_one le_rfl, max_self, hsη, ← hcn] at h1
      exact h1.le
    · intro hord
      refine ((C.num _ _ _ s D hs.1 hDst.1 w hw).1).2 ⟨hg, ?_⟩
      obtain ⟨η, hη, hgη, hsη, hJη⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.exists_gaussPoint_ball C A hs.1 hw hg 1 zero_le_one le_rfl
      rw [← (hJη D hDst.1).1]
      have h1 := hDmnm ν (le_max_left _ _) η hη hgη
      have h2 := ((C.num _ _ _ s I' hs.1 hI'.1 η hη).2 hgη).2.2.2.1 ν
      rw [(hJη I' hI'.1).2 1 zero_le_one le_rfl, max_self, ← hord] at h2
      exact calc A.idealNorm D η = A.idealNorm s η ^ d * maxDerivNorm A.F s I' ν η := h1
        _ ≤ A.idealNorm s w ^ d * maxDerivNorm A.F s I' ν w := by
          rw [hsη]; exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hspos.le d)
        _ = A.idealNorm D w := hDn.symm

end Desingularization.SemistableReduction.Cubes.ExistsGammaRadius
