import Desingularization.SemistableReduction.LocalDominatingModels.GammaRadius
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.GammaRadiusCongr
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes.ExistsGammaRadius
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.existsGammaRadius (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (_Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (DE : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsStableIdealNormEq k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius k := by
  intro A s I p ν hs hI hp hν
  obtain ⟨a, b, c, E, D, d, hast, hbst, hcst, hEst, hDst, hd, hPr, hSeeE, hN⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.exists_isStable_idealNorm_eq_gammaRadius L C FC DE A hs hI hp hν
  obtain ⟨hI', -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.isStable_integralClosureIdeal L FC A hI
  set I' := BirationalAlgebra.integralClosureIdeal I with hI'def
  set M := ν.factorial with hM
  have hMpos : 0 < M := Nat.factorial_pos ν
  refine ⟨a, b, c, E, d, hEst, ?_⟩
  intro s' hs' hLR hEpr
  have hst := C.see.st A
  have hpowst : A.IsStable (powIdeal s d) := (hst.2.2 s s hs hs).2.2 d
  have hHst : A.IsStable (mulIdeal I (powIdeal s d)) := (hst.2.2 _ _ hI hpowst).1
  set V0 : Desingularization.LogRegularModels.Model k A.K := {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s | IsLogRegular (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R} with hV0
  set V : Desingularization.LogRegularModels.Model k A.K := {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s' | IsLogRegular (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R} ∩
    {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s' | ∃ y ∈ V0, Desingularization.LogRegularModels.Dominates R y} ∩ {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s' | IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space E) R} ∩
    {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s' | pullback A.space c R ⊆ Desingularization.LogRegularModels.pullback A.space D R} with hV
  have hO0 := C.cn.opens hs.1 hEst.1 hEst.1 _ (List.mem_cons_self ..)
  have hO1 := C.cn.opens hs'.1 hEst.1 hEst.1 _ (List.mem_cons_self ..)
  have hO2 := C.cn.opens hs'.1 hEst.1 hEst.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hO3 := C.cn.opens hs'.1 hDst.1 hcst.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hOp := C.cn.pre hs.1 hs'.1 hO0.1 hO0.2.1
  have hI12 := (C.cn.inter hs'.1 hO1.1 hO1.2.1 hOp.1 hOp.2).1
  have hI123 := (C.cn.inter hs'.1 hI12.1 hI12.2 hO2.1 hO2.2.1).1
  have hVo := (C.cn.inter hs'.1 hI123.1 hI123.2 hO3.1 hO3.2.1).1
  have hVtop : ⊤ ∈ V := ⟨⟨⟨hO1.2.2, ⟨hO1.2.2.1, ⊤, hO0.2.2, dominates_top_top⟩⟩, hO2.2.2⟩, hO3.2.2⟩
  have hVX : A.F.tube V ⊆ A.F.tube A.space := by
    rw [← _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.tube_normalizedBlowup L A hs'.1]; exact tube_mono A.F (fun R hR => hR.1.1.1.1)
  have key : ∀ w ∈ A.F.tube V, ∃ S y, S ∈ V ∧ w.HasCenter S ∧ y ∈ V0 ∧ Desingularization.LogRegularModels.Dominates S y ∧ IsCenterOnNormalizedBlowup A.F s w y ∧
      IsCenterOnNormalizedBlowup A.F s' w S ∧ IsLogRegularAtCenterOnBlowup A.F s w ∧ w ∈ A.F.tube A.space ∧ (∀ J, A.F.IsAdmissibleIdeal A.space J → (∀ n, maxDerivNorm A.F s' J n w = maxDerivNorm A.F s J n w) ∧
        ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s' J r w = ballSup A.F s J r w) ∧
      maxDerivNorm A.F s I' ν w = ballSup A.F s I' 1 w ∧ maxDerivNorm A.F s I ν w = ballSup A.F s I 1 w := by
    intro w hwV
    have hwX := hVX hwV
    obtain ⟨-, -, S, hSV, hcS⟩ := hwV
    obtain ⟨⟨⟨hS1, hS2⟩, hS3⟩, hS4⟩ := hSV
    obtain ⟨y, hy, hdom⟩ := hS2.2
    have hCy : IsCenterOnNormalizedBlowup A.F s w y := ⟨hy.1, hasCenter_of_dominates hcS hdom⟩
    have hg : IsLogRegularAtCenterOnBlowup A.F s w := ⟨y, hCy, hy.2⟩
    have hCS : IsCenterOnNormalizedBlowup A.F s' w S := ⟨hS1.1, hcS⟩
    have hlb := C.lb.good A.pp hs.1 hs'.1 hwX hCy hCS hy.2 ((hLR w hwX y S hCy hCS).2 hy.2)
    have hBicl : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s I' r w = ballSup A.F s I r w :=
      fun r h0 h1 => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.ballSup_integralClosureIdeal C A hs.1 hwX hg L hI.1 hI'.1 r h0 h1
    obtain ⟨hcn, hDn, -⟩ := hN w hwX hg
    have hPadd := (hPr s' hs'.1 S hS1.1 hS3.2).2.2.2.2
    have hle : A.idealNorm c w ≤ A.idealNorm D w :=
      (C.cn.level hs'.1 hDst.1 hcst.1 hS1.1 hPadd ⟨hwX.1, hwX.2.1, S, rfl, hcS⟩).1 hS4.2
    rw [hcn, hDn] at hle
    have hspos : 0 < A.idealNorm s w ^ d := pow_pos ((C.num _ _ _ s s hs.1 hs.1 w hwX).2 hg).2.1 d
    have hle2 := le_of_mul_le_mul_left hle hspos
    have hDle := ((C.num _ _ _ s I' hs.1 hI'.1 w hwX).2 hg).2.2.2.1 ν
    have hord' : maxDerivNorm A.F s I' ν w = ballSup A.F s I' 1 w := by
      rw [hBicl 1 zero_le_one le_rfl] at hDle ⊢; exact le_antisymm hDle hle2
    have hord := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.maxDerivNorm_eq_ballSup_one_congr C A hs.1 hwX hg hI.1 hI'.1 (fun r h0 h1 => (hBicl r h0 h1).symm) ν).2 hord'
    exact ⟨S, y, ⟨⟨⟨hS1, hS2⟩, hS3⟩, hS4⟩, hcS, hy, hdom, hCy, hCS, hg, hwX, hlb.2.2, hord', hord⟩
  have mulf : ∀ w ∈ A.F.tube A.space, ∀ y, IsCenterOnNormalizedBlowup A.F s w y → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback A.F.X A.F.π) y →
      (∀ n, maxDerivNorm A.F s (mulIdeal I (powIdeal s d)) n w = maxDerivNorm A.F s I n w * A.idealNorm s w ^ d) ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s (mulIdeal I (powIdeal s d)) r w = ballSup A.F s I r w * A.idealNorm s w ^ d := by
    intro w hw y hCy hgy
    have hy' : y ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (powIdeal s d) := by rw [L.nbl2.pow A.F.var hs.1.1 hd]; exact hCy.1
    have hPrAt : IsPrincipalAtCenterOnBlowup A.F s (powIdeal s d) w := ⟨y, hCy, (L.normalizedBlowupChartDescription.var A.F.var hpowst.1.1).2.2.1 y hy'⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, hmul⟩ := (C.num _ _ _ s I hs.1 hI.1 w hw).2 ⟨y, hCy, hgy⟩
    have h := hmul (powIdeal s d) A.pp hpowst.1 hPrAt
    have hn : Desingularization.LogRegularModels.idealNorm A.F.X (powIdeal s d) w = A.idealNorm s w ^ d := (L.valuation_point.norm_ops A.F.var hs.1.1 hs.1.1 hw.2.2).2.2.1 d
    rw [hn] at h; exact h
  refine ⟨V, ⟨⟨hs', hHst, hast, hbst, hcst⟩, hMpos, hVo.1, hVo.2, hVtop, fun y hy => hy.1.1.1.2, ?_⟩, ?_, ?_, ?_⟩
  · intro w hwV Λ hΛ0 hΛ
    obtain ⟨S, y, hSV, hcS, hy, hdom, hCy, hCS, hg, hwX, hlb, hord', hord⟩ := key w hwV
    obtain ⟨hcn, hDn, hbn, han, hab, -, -⟩ := hN w hwX hg
    have gI := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.gammaRadius_spec C A hs.1 hwX hg hI.1 ν hν hord
    have gI' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.gammaRadius_spec C A hs.1 hwX hg hI'.1 ν hν hord'
    have hBicl : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s I' r w = ballSup A.F s I r w :=
      fun r h0 h1 => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.ballSup_integralClosureIdeal C A hs.1 hwX hg L hI.1 hI'.1 r h0 h1
    have hGeq : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s I ν w = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s I' ν w :=
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.gammaRadius_eq_of_ballSup_eq C A hs.1 hwX hg hI.1 hI'.1 (fun r h0 h1 => (hBicl r h0 h1).symm) ν hν hord
    have hspos : 0 < A.idealNorm s w := ((C.num _ _ _ s s hs.1 hs.1 w hwX).2 hg).2.1
    have hB1 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.ballSup_one_pos C A hs.1 hI.1 hwX hg
    have hcpos : 0 < A.idealNorm c w := by rw [hcn]; positivity
    have hbpos : 0 < A.idealNorm b w := by rw [hbn]; positivity
    have hΛeq : Λ = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s I' ν w := by
      have h2 : Λ ^ M = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s I' ν w ^ M := by
        rw [han] at hΛ; exact mul_right_cancel₀ hbpos.ne' (hΛ.trans (mul_comm _ _))
      exact (pow_left_inj₀ hΛ0 gI'.1.le (Nat.factorial_ne_zero ν)).1 h2
    have hΛeq' : Λ = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s I ν w := hΛeq.trans hGeq.symm
    have hΛpos : 0 < Λ := hΛeq ▸ gI'.1
    have hΛ1 : Λ ≤ 1 := hΛeq ▸ gI'.2.1
    obtain ⟨η, hη, hgη, hsη, hJη⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.exists_gaussPoint_ball C A hs.1 hwX hg Λ hΛ0 hΛ1
    obtain ⟨hcnη, -, hbnη, hanη, -⟩ := hN η hη hgη
    have hcη : A.idealNorm c η = A.idealNorm c w := by
      rw [hcnη, hcn, hsη, (hJη I hI.1).2 1 zero_le_one le_rfl, max_eq_right hΛ1]
    have hbη : A.idealNorm b η = A.idealNorm b w := by rw [hbnη, hbn, hcη]
    have hordη : maxDerivNorm A.F s I' ν η = ballSup A.F s I' 1 η := by
      refine (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.maxDerivNorm_eq_ballSup_one_iff C A hs.1 hI'.1 hη hgη ν).2 (fun r h0 h1 => ?_)
      rw [(hJη I' hI'.1).2 1 zero_le_one le_rfl, (hJη I' hI'.1).2 r h0 h1, max_eq_right hΛ1]
      have h2 := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.maxDerivNorm_eq_ballSup_one_iff C A hs.1 hI'.1 hwX hg ν).1 hord' (max Λ r) (le_trans hΛ0 (le_max_left _ _))
        (max_le hΛ1 h1)
      have h3 : r ^ ν ≤ (max Λ r) ^ ν := pow_le_pow_left₀ h0 (le_max_right _ _) ν
      exact le_trans (mul_le_mul_of_nonneg_left h3 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.ballSup_one_pos C A hs.1 hI'.1 hwX hg).le) h2
    have gη := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.gammaRadius_spec C A hs.1 hη hgη hI'.1 ν hν hordη
    have hΓη : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s I' ν η ≤ Λ := by
      refine (gη.2.2.2.2 Λ hΛpos hΛ1).1 ?_
      rw [(hJη I' hI'.1).2 Λ hΛ0 hΛ1, max_self, (hJη I' hI'.1).2 1 zero_le_one le_rfl, max_eq_right hΛ1]
      rw [hΛeq, gI'.2.2.1]; exact le_of_eq (mul_comm _ _)
    have hmw := mulf w hwX y hCy hy.2
    refine ⟨hΛ1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hlb a hast.1).2 Λ hΛ0 hΛ1, ← (hJη a hast.1).1]
      show A.idealNorm a η ≤ A.idealNorm a w
      rw [hanη, hbη, han]
      refine mul_le_mul_of_nonneg_left ?_ hbpos.le
      rw [← hΛeq]; exact pow_le_pow_left₀ gη.1.le hΓη M
    · rw [(hlb b hbst.1).2 Λ hΛ0 hΛ1, ← (hJη b hbst.1).1]; exact hbη.le
    · rw [(hlb c hcst.1).2 Λ hΛ0 hΛ1, ← (hJη c hcst.1).1]; exact hcη.le
    · rw [(hlb _ hHst.1).2 Λ hΛ0 hΛ1, hmw.2 Λ hΛ0 hΛ1, hcn, hΛeq', gI.2.2.1]; ring
    · intro r hr hr1
      have hr0 : 0 ≤ r := hΛ0.trans hr.le
      rw [(hlb _ hHst.1).2 Λ hΛ0 hΛ1, (hlb _ hHst.1).2 r hr0 hr1, hmw.2 Λ hΛ0 hΛ1, hmw.2 r hr0 hr1]
      refine mul_lt_mul_of_pos_right ?_ (pow_pos hspos d)
      rw [hΛeq', gI.2.2.1]
      have h2 := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.maxDerivNorm_eq_ballSup_one_iff C A hs.1 hI.1 hwX hg ν).1 hord r hr0 hr1
      have h3 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s I ν w ^ ν < r ^ ν := pow_lt_pow_left₀ (hΛeq' ▸ hr) gI.1.le (by omega)
      nlinarith
    · intro h1
      obtain ⟨-, hbS, hcS', -, -⟩ := hPr s' hs'.1 S hSV.1.1.1.1 hSV.1.2.2
      refine ⟨⟨S, hCS, ?_⟩, ⟨S, hCS, hbS⟩, ⟨S, hCS, hcS'⟩⟩
      have hle : ∀ w' ∈ A.F.tube {S}, Desingularization.LogRegularModels.idealNorm A.F.X a w' ≤ Desingularization.LogRegularModels.idealNorm A.F.X b w' := by
        intro w' hw'
        have hw'V : w' ∈ A.F.tube V := tube_mono A.F (Set.singleton_subset_iff.2 hSV) hw'
        obtain ⟨-, -, S', hS', hcS''⟩ := hw'
        rw [Set.mem_singleton_iff.1 hS'] at hcS''
        exact (hN w' (hVX hw'V) ⟨y, ⟨hy.1, hasCenter_of_dominates hcS'' hdom⟩, hy.2⟩).2.2.2.2.1
      have heq := C.cn.pr_of_le hs'.1 hast.1 hbst.1 hSV.1.1.1.1 hbS hle ⟨hwX.1, hwX.2.1, S, rfl, hcS⟩
        (show A.idealNorm a w = A.idealNorm b w by rw [← hΛ, h1, one_pow, one_mul])
      obtain ⟨g, hgb⟩ := hbS
      exact ⟨g, heq.trans hgb⟩
  · intro y hy
    have h := hPr s' hs'.1 y hy.1.1.1.1 hy.1.2.2
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · intro w hwX hsp hordI
    have hg : IsLogRegularAtCenterOnBlowup A.F s w := (C.see.ops A s p p hs.1 hp.1 hp.1 w hwX).2.2.2.2.1 hsp
    obtain ⟨R, hR, hgoodR⟩ := hg
    obtain ⟨S, hS, huniq⟩ := C.cn.ex hs'.1 hwX
    have hLRw := hLR w hwX R S hR hS
    have hlb := C.lb.good A.pp hs.1 hs'.1 hwX hR hS hgoodR (hLRw.2 hgoodR)
    have hBicl : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s I' r w = ballSup A.F s I r w :=
      fun r h0 h1 => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.ballSup_integralClosureIdeal C A hs.1 hwX ⟨R, hR, hgoodR⟩ L hI.1 hI'.1 r h0 h1
    have hord' := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.maxDerivNorm_eq_ballSup_one_congr C A hs.1 hwX ⟨R, hR, hgoodR⟩ hI.1 hI'.1
      (fun r h0 h1 => (hBicl r h0 h1).symm) ν).1 hordI
    obtain ⟨hcn, hDn, -, -, -, hsc, hsD⟩ := hN w hwX ⟨R, hR, hgoodR⟩
    obtain ⟨S', hS', hPS'⟩ := hEpr w hwX (hSeeE w hwX hsp hsc (hsD hord'))
    have hSS : S' = S := huniq S' hS'
    rw [hSS] at hPS'
    have hPadd := (hPr s' hs'.1 S hS.1 hPS').2.2.2.2
    have hle : A.idealNorm c w ≤ A.idealNorm D w := by
      rw [hcn, hDn, hord', hBicl 1 zero_le_one le_rfl]
    have hinc := (C.cn.level hs'.1 hDst.1 hcst.1 hS.1 hPadd ⟨hwX.1, hwX.2.1, S, rfl, hS.2⟩).2 hle
    have hSV : S ∈ V := ⟨⟨⟨⟨hS.1, hlb.1⟩, ⟨hS.1, R, ⟨hR.1, hgoodR⟩, hLRw.1⟩⟩, ⟨hS.1, hPS'⟩⟩, ⟨hS.1, hinc⟩⟩
    exact ⟨hwX.1, hwX.2.1, S, hSV, hS.2⟩
  · intro w hwV
    obtain ⟨S, y, hSV, hcS, hy, hdom, hCy, hCS, hg, hwX, hlb, hord', hord⟩ := key w hwV
    obtain ⟨hcn, hDn, hbn, han, hab, -, -⟩ := hN w hwX hg
    have gI := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.gammaRadius_spec C A hs.1 hwX hg hI.1 ν hν hord
    have hBicl : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ballSup A.F s I' r w = ballSup A.F s I r w :=
      fun r h0 h1 => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.ballSup_integralClosureIdeal C A hs.1 hwX hg L hI.1 hI'.1 r h0 h1
    have hGeq : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s I ν w = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s I' ν w :=
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.gammaRadius_eq_of_ballSup_eq C A hs.1 hwX hg hI.1 hI'.1 (fun r h0 h1 => (hBicl r h0 h1).symm) ν hν hord
    have hGs' : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s' I ν w = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s I ν w :=
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.gammaRadius_congr A ν (fun n => (hlb I hI.1).1 n) ((hlb I hI.1).2 1 zero_le_one le_rfl)
    have hmw := mulf w hwX y hCy hy.2
    refine ⟨hGs' ▸ gI.1, by rw [hGs', hGeq, han, mul_comm], ?_, ?_⟩
    · intro hsee
      obtain ⟨hgs', hle⟩ := (C.num _ _ _ s' I hs'.1 hI.1 w hwX).1.1 hsee
      refine le_antisymm (hGs' ▸ gI.2.1) ?_
      have hD0 := ((C.num _ _ _ s' I hs'.1 hI.1 w hwX).2 hgs').1
      have hB' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.ballSup_one_pos C A hs'.1 hI.1 hwX hgs'
      have hx1 : 1 ≤ maxDerivNorm A.F s' I 0 w / ballSup A.F s' I 1 w := by
        rw [hD0, le_div_iff₀ hB', one_mul]; exact hle
      refine le_trans ?_ ((exists_eq_sSup_and_le_sSup_of_lt hν (fun n => (maxDerivNorm A.F s' I n w / ballSup A.F s' I 1 w) ^
        ((1:ℝ) / ((ν - n : ℕ) : ℝ)))).2 0 (by omega))
      exact Real.one_le_rpow hx1 (by positivity)
    · obtain ⟨n, hn, he⟩ := gI.2.2.2.1
      refine ⟨n, hn, ?_⟩
      rw [hGs', (hlb _ hHst.1).1 n, hmw.1 n, hcn]
      linear_combination (A.idealNorm s w ^ d) * he

end Desingularization.SemistableReduction.Cubes
