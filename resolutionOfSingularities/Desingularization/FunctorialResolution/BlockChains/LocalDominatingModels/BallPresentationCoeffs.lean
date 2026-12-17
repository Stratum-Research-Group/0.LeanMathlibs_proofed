import Desingularization.SemistableReduction.LocalDominatingModels.BallPresentationCoeffs
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.BallPresentationOfLogRegular
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.DominationAndPullAlong
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.idealNorm_mul_pow_pullAlong_eq (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {s H a b c : Desingularization.LogRegularModels.IdealSheaf k A.K}
    {V : Desingularization.LogRegularModels.Model k A.K} {M e : ℕ} (hrad : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRadiusFunction A s V H a b c M e) {z : Subalgebra k B.K}
    (hz : z ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundSpace A B i T s V a b c M) {u : Desingularization.LogRegularModels.SeminormPoint k B.K} (hu : u ∈ B.F.tube {z}) {w : Desingularization.LogRegularModels.SeminormPoint k A.K}
    (hr : IsRestriction i u w) : B.idealNorm (mulIdeal (principalIdeal (T ^ e)) (pullAlong i A.space c)) u = u.v T ^ e * A.idealNorm c w := by
  obtain ⟨hs, -, ha, hb, hc⟩ := hrad.st
  obtain ⟨R', hR', hd, huB, huz, hTz, w', -, hr', hnm, -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.exists_restriction_of_mem_tube_roundSpace L Fm C hcube hrad hz hu
  obtain rfl := Desingularization.SemistableReduction.Cubes.RoundIdealPullback.eq_of_isRestriction hr hr'
  have hzl : BirationalAlgebra.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz.1
  have hJ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_principalIdeal_pow Fm C hcube e
  have hJr := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_roundIdeal Fm C hcube hs ha hb hc M
  have hT : B.idealNorm (principalIdeal (T ^ e)) u = u.v T ^ e :=
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.idealNorm_eq_toFun_of_pullback_eq_spanIn L B.F.var hJr.1.1 hJ.1.1 hz.1 huz (by
      rw [pullback_apply_eq_of_isDeterminedBelow L.idls B.F.var hR' hzl hd (isDeterminedBelow_principalIdeal _ _ _)]; rfl) (Subalgebra.pow_mem _ hTz e)).trans
      (toFun_pow u (huz.1 hTz) e)
  unfold _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.idealNorm at hT hnm ⊢
  rw [(L.valuation_point.norm_ops B.F.var hJ.1.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube hc).1.1 huB.2.2).1, hT, hnm c hc.1.1]
end

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.exists_ballPresentation_coeff_eq_idealNorm (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i T N s V H a b c M e}
    (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) (hrad : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRadiusFunction A s V H a b c M e) :
    ∀ z ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundSpace A B i T s V a b c M, ∀ u ∈ B.F.tube {z}, u.v T < 1 → ∃ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i) ∧ ∃ f ∈ y,
      (∀ u' ∈ B.F.tube {z}, u'.v (i f) ≤ B.idealNorm (mulIdeal (principalIdeal (T ^ e)) (pullAlong i A.space c)) u') ∧
      ∃ p, IsBallPresentation i A.uniformizerIdeal y ![T] T p ∧ ∃ d, d ≠ 0 ∧
        u.v (coeff d (p.τ (i f))) = B.idealNorm (mulIdeal (principalIdeal (T ^ e)) (pullAlong i A.space c)) u := by
  intro z hz u hu hΛ1
  obtain ⟨hs, hH, -, -, -⟩ := hrad.st
  have hVs : V ⊆ Desingularization.LogRegularModels.normalizedBlowup A.space s := hrad.op.1
  obtain ⟨y, hyV, hyz⟩ := hz.2.1
  have hyPt : BirationalAlgebra.IsPoint y := isPoint_of_mem_of_isNormalVariety L.var (L.normalizedBlowupChartDescription.var A.F.var hs.1.1).1 (hVs hyV)
  have hgood : Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal y := hrad.good y hyV
  have hπy : A.uniformizerIdeal y ⊆ y := ExistsSimultaneousSlices.pullback_subset A.F A.F.idl y
  obtain ⟨p, hp⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.BallPresentation.exists_isBallPresentation_of_isLogRegular L FC i (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.isPureTranscendentalBasis_of_isOneVariableCube hcube) A.uniformizerIdeal hgood hyPt hπy
  obtain ⟨cc, τ₀, eq, hτ0, hτT, hkeep, hcoef⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.exists_logCoordinates_of_isBallPresentation L FC i A.uniformizerIdeal hyPt hp
  have at_pt : ∀ u' ∈ B.F.tube {z}, ∃ w', IsRestriction i u' w' ∧ w' ∈ A.F.tube A.space ∧ w' ∈ A.F.tube V ∧
      IsCenterOnNormalizedBlowup A.F s w' y ∧ IsLogRegularAtCenterOnBlowup A.F s w' ∧ u'.v T ^ M * A.idealNorm b w' = A.idealNorm a w' ∧ u'.HasCenter z ∧ T ∈ z ∧
      B.idealNorm (mulIdeal (principalIdeal (T ^ e)) (pullAlong i A.space c)) u' = u'.v T ^ e * A.idealNorm c w' := by
    intro u' hu'
    obtain ⟨-, -, -, -, huz, hTz, w', hw', hr', -, hwall, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.exists_restriction_of_mem_tube_roundSpace L Fm C hcube hrad hz hu'
    have cy : w'.HasCenter y := hasCenter_of_isRestriction hr' huz hyz
    exact ⟨w', hr', hw', ⟨hw'.1, hw'.2.1, y, hyV, cy⟩, ⟨hVs hyV, cy⟩, ⟨y, ⟨hVs hyV, cy⟩, hgood⟩, hwall, huz, hTz,
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.idealNorm_mul_pow_pullAlong_eq L Fm C hcube hrad hz hu' hr'⟩
  obtain ⟨w, hr, hw, hwV, hCn, hGd, hwall, huz, hTz, hnmE⟩ := at_pt u hu
  have hΛ0 : 0 ≤ u.v T := u.nonneg T
  have hnum := hrad.num w hwV (u.v T) hΛ0 hwall
  obtain ⟨ν, hν⟩ := C.bound A.K A.j A.F s H hs.1 hH.1
  obtain ⟨hD0, hpos, hmono, hDle, -, -, hBsr, -, -, -⟩ := (C.num A.K A.j A.F s H hs.1 hH.1 w hw).2 hGd
  have hνw := hν w hw hGd
  have hνc : ∀ n, ν ≤ n → maxDerivNorm A.F s H n w = maxDerivNorm A.F s H ν w := fun n hn =>
    le_antisymm ((hDle n).trans hνw.symm.le) (hmono hn)
  have hD0p : 0 < maxDerivNorm A.F s H 0 w := by rw [hD0]; exact hpos
  obtain ⟨n, hn1, hnΛ⟩ := BallPresentation.exists_one_le_mul_pow_eq_of_lt_one (fun n => maxDerivNorm A.F s H n w) (fun r => ballSup A.F s H r w) ν hΛ0 hΛ1
    hD0p.le hmono hνc (fun r h0 h1 => (hBsr r h0 h1).1) (fun r h0 h1 => (hBsr r h0 h1).2)
    (fun r h0 h1 => hnum.2.2.2.2.2.1 r h0 h1)
  have htay := C.taylorExpansion A.K A.j A.F s H hs.1 hH.1 w hw y hCn cc τ₀ hτ0 hτT
  obtain ⟨f, hf, d₀, hd₀n, hd₀v⟩ := (htay.1 n).2
  have hBle := (htay.2 (u.v T) hΛ0 hΛ1.le).1 f hf d₀
  have hDpos : 0 < maxDerivNorm A.F s H n w := hD0p.trans_le (hmono (Nat.zero_le n))
  obtain ⟨hdeg, hval⟩ := BallPresentation.ne_zero_and_mul_pow_eq_of_le hΛ0 hΛ1 hn1 hDpos hnΛ hd₀n hd₀v hBle
  have hfy : f ∈ y := ExistsSimultaneousSlices.pullback_subset A.F hH.1.1 y hf
  have hdd : Finsupp.equivMapDomain eq (Finsupp.equivMapDomain eq.symm d₀) = d₀ := by ext; simp
  refine ⟨y, hyV, hyz, f, hfy, ?_, p, hp, Finsupp.equivMapDomain eq.symm d₀, ?_, ?_⟩
  · intro u' hu'
    obtain ⟨w', hr', hw', hwV', hCn', hGd', hwall', -, -, hnmE'⟩ := at_pt u' hu'
    have htay' := C.taylorExpansion A.K A.j A.F s H hs.1 hH.1 w' hw' y hCn' cc τ₀ hτ0 hτT
    have h0 := (htay'.2 0 le_rfl zero_le_one).1 f hf 0
    have hdeg0 : Finsupp.degree (0 : (Fin cc.r ⊕ Fin cc.c ⊕ Fin cc.d) →₀ ℕ) = 0 := by simp
    rw [coeff_zero_eq_constantCoeff_apply, hτ0, hdeg0, pow_zero, mul_one, hr'.2 f] at h0
    have hnum' := hrad.num w' hwV' (u'.v T) (u'.nonneg T) hwall'
    have hmonoR := ((C.num A.K A.j A.F s H hs.1 hH.1 w' hw').2 hGd').2.2.2.2.2.2.2.1 0 (u'.v T) le_rfl
      (u'.nonneg T) hnum'.1
    rw [hnmE']
    calc u'.v (i f) ≤ ballSup A.F s H 0 w' := h0
      _ ≤ ballSup A.F s H (u'.v T) w' := hmonoR
      _ = A.idealNorm c w' * u'.v T ^ e := hnum'.2.2.2.2.1
      _ = u'.v T ^ e * A.idealNorm c w' := mul_comm _ _
  · intro h0
    apply hdeg
    rw [← hdd, h0]
    simp
  · rw [hcoef, hdd, hnmE, degree_equivMapDomain]
    have hc1 : coeff d₀ (τ₀ f) ∈ y := hkeep f hfy d₀
    have hc2 : i (coeff d₀ (τ₀ f)) ∈ u.R := huz.1 (hyz.1 ((apply_mem_map_iff (i := i)).2 hc1))
    have hTu : T ∈ u.R := huz.1 hTz
    rw [u.mul _ (u.R.pow_mem hTu _) _ hc2, toFun_pow u hTu, ← hr.2, mul_comm, hval, hnum.2.2.2.2.1, mul_comm]
end Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
