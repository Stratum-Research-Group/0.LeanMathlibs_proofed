import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.OneVariableCubePullbacks
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem idealNorm_mul_pow_eq (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hcube : IsCubeInOneVariable A B i T N) {s H a b c : IdealSheaf vk A.K}
    {V : ModelSpace vk A.K} {M e : ℕ} (hrad : IsRadiusFunction A s V H a b c M e) {z : Subalgebra vk.integer B.K}
    (hz : z ∈ wallBlowup A B i T s V a b c M) {u : SeminormPoint vk B.K} (hu : u ∈ B.F.tube {z}) {w : SeminormPoint vk A.K}
    (hr : IsRestriction i u w) : B.idealNorm (idealMul (principalIdeal (T ^ e)) (pullbackIdeal i A.variety c)) u = u.v T ^ e * A.idealNorm c w := by
  obtain ⟨hs, -, ha, hb, hc⟩ := hrad.st
  obtain ⟨R', hR', hd, huB, huz, hTz, w', -, hr', hnm, -, -⟩ := exists_of_mem_tube_of_mem_wallBlowup L Fm C hcube hrad hz hu
  obtain rfl := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PullbackIdeal.eq_of_isRestriction hr hr'
  have hzl : CommutativeAlgebra.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz.1
  have hJ := isStableIdeal_principalIdeal_pow Fm C hcube e
  have hJr := isStableIdeal_wallBlowupIdeal Fm C hcube hs ha hb hc M
  have hT : B.idealNorm (principalIdeal (T ^ e)) u = u.v T ^ e :=
    (idealNorm_eq_toFun_of_pullback_eq_span L B.F.var hJr.1.1 hJ.1.1 hz.1 huz (by
      rw [pullback_eq_of_isDeterminedByDominated L.idls B.F.var hR' hzl hd (isDeterminedByDominated_principalIdeal _ _ _)]; rfl) (Subalgebra.pow_mem _ hTz e)).trans
      (toFun_pow u (huz.1 hTz) e)
  unfold LocalizedFrame.idealNorm at hT hnm ⊢
  rw [(L.valuation_point.norm_ops B.F.var hJ.1.1 (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube hc).1.1 huB.2.2).1, hT, hnm c hc.1.1]
end

theorem exists_isBallPresentation_coeff_eq_idealNorm (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (FC : FamilyLemmas vk) {A B : LocalizedFrame vk} {i T N s V H a b c M e}
    (hcube : IsCubeInOneVariable A B i T N) (hrad : IsRadiusFunction A s V H a b c M e) :
    ∀ z ∈ wallBlowup A B i T s V a b c M, ∀ u ∈ B.F.tube {z}, u.v T < 1 → ∃ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer)) ∧ ∃ f ∈ y,
      (∀ u' ∈ B.F.tube {z}, u'.v (i f) ≤ B.idealNorm (idealMul (principalIdeal (T ^ e)) (pullbackIdeal i A.variety c)) u') ∧
      ∃ p, IsBallPresentation i A.boundaryIdeal y ![T] T p ∧ ∃ d, d ≠ 0 ∧
        u.v (coeff d (p.τ (i f))) = B.idealNorm (idealMul (principalIdeal (T ^ e)) (pullbackIdeal i A.variety c)) u := by
  intro z hz u hu hΛ1
  obtain ⟨hs, hH, -, -, -⟩ := hrad.st
  have hVs : V ⊆ normalizedBlowup A.variety s := hrad.op.1
  obtain ⟨y, hyV, hyz⟩ := hz.2.1
  have hyPt : CommutativeAlgebra.IsPoint y := isPoint_of_mem_variety L.var (L.normalizedBlowup_properties.var A.F.var hs.1.1).1 (hVs hyV)
  have hgood : HasLogCoordinates A.boundaryIdeal y := hrad.good y hyV
  have hπy : A.boundaryIdeal y ⊆ y := ExistsSimultaneousSlices.pullback_subset A.F A.F.idl y
  obtain ⟨p, hp⟩ := BallPresentation.exists_isBallPresentation L FC i (BallFamilies.ExistsBallFamily.isPureTranscendentalGeneratedBy_of_isCubeInOneVariable hcube) A.boundaryIdeal hgood hyPt hπy
  obtain ⟨cc, τ₀, eq, hτ0, hτT, hkeep, hcoef⟩ := exists_isLogTranslation_of_isBallPresentation L FC i A.boundaryIdeal hyPt hp
  have at_pt : ∀ u' ∈ B.F.tube {z}, ∃ w', IsRestriction i u' w' ∧ w' ∈ A.F.tube A.variety ∧ w' ∈ A.F.tube V ∧
      IsCenterOnModel A.F s w' y ∧ HasLogCoordinatesAtCenter A.F s w' ∧ u'.v T ^ M * A.idealNorm b w' = A.idealNorm a w' ∧ u'.HasCenter z ∧ T ∈ z ∧
      B.idealNorm (idealMul (principalIdeal (T ^ e)) (pullbackIdeal i A.variety c)) u' = u'.v T ^ e * A.idealNorm c w' := by
    intro u' hu'
    obtain ⟨-, -, -, -, huz, hTz, w', hw', hr', -, hwall, -⟩ := exists_of_mem_tube_of_mem_wallBlowup L Fm C hcube hrad hz hu'
    have cy : w'.HasCenter y := hasCenter_of_isRestriction hr' huz hyz
    exact ⟨w', hr', hw', ⟨hw'.1, hw'.2.1, y, hyV, cy⟩, ⟨hVs hyV, cy⟩, ⟨y, ⟨hVs hyV, cy⟩, hgood⟩, hwall, huz, hTz,
      idealNorm_mul_pow_eq L Fm C hcube hrad hz hu' hr'⟩
  obtain ⟨w, hr, hw, hwV, hCn, hGd, hwall, huz, hTz, hnmE⟩ := at_pt u hu
  have hΛ0 : 0 ≤ u.v T := u.nonneg T
  have hnum := hrad.num w hwV (u.v T) hΛ0 hwall
  obtain ⟨ν, hν⟩ := C.bound A.K A.j A.F s H hs.1 hH.1
  obtain ⟨hD0, hpos, hmono, hDle, -, -, hBsr, -, -, -⟩ := (C.num A.K A.j A.F s H hs.1 hH.1 w hw).2 hGd
  have hνw := hν w hw hGd
  have hνc : ∀ n, ν ≤ n → maxTaylorCoeffNorm A.F s H n w = maxTaylorCoeffNorm A.F s H ν w := fun n hn =>
    le_antisymm ((hDle n).trans hνw.symm.le) (hmono hn)
  have hD0p : 0 < maxTaylorCoeffNorm A.F s H 0 w := by rw [hD0]; exact hpos
  obtain ⟨n, hn1, hnΛ⟩ := BallPresentation.exists_one_le_mul_pow_eq_of_lt_one (fun n => maxTaylorCoeffNorm A.F s H n w) (fun r => supNormOnBall A.F s H r w) ν hΛ0 hΛ1
    hD0p.le hmono hνc (fun r h0 h1 => (hBsr r h0 h1).1) (fun r h0 h1 => (hBsr r h0 h1).2)
    (fun r h0 h1 => hnum.2.2.2.2.2.1 r h0 h1)
  have htay := C.taylor_expansion A.K A.j A.F s H hs.1 hH.1 w hw y hCn cc τ₀ hτ0 hτT
  obtain ⟨f, hf, d₀, hd₀n, hd₀v⟩ := (htay.1 n).2
  have hBle := (htay.2 (u.v T) hΛ0 hΛ1.le).1 f hf d₀
  have hDpos : 0 < maxTaylorCoeffNorm A.F s H n w := hD0p.trans_le (hmono (Nat.zero_le n))
  obtain ⟨hdeg, hval⟩ := BallPresentation.ne_zero_and_mul_pow_eq hΛ0 hΛ1 hn1 hDpos hnΛ hd₀n hd₀v hBle
  have hfy : f ∈ y := ExistsSimultaneousSlices.pullback_subset A.F hH.1.1 y hf
  have hdd : Finsupp.equivMapDomain eq (Finsupp.equivMapDomain eq.symm d₀) = d₀ := by ext; simp
  refine ⟨y, hyV, hyz, f, hfy, ?_, p, hp, Finsupp.equivMapDomain eq.symm d₀, ?_, ?_⟩
  · intro u' hu'
    obtain ⟨w', hr', hw', hwV', hCn', hGd', hwall', -, -, hnmE'⟩ := at_pt u' hu'
    have htay' := C.taylor_expansion A.K A.j A.F s H hs.1 hH.1 w' hw' y hCn' cc τ₀ hτ0 hτT
    have h0 := (htay'.2 0 le_rfl zero_le_one).1 f hf 0
    have hdeg0 : Finsupp.degree (0 : (Fin cc.r ⊕ Fin cc.c ⊕ Fin cc.d) →₀ ℕ) = 0 := by simp
    rw [coeff_zero_eq_constantCoeff_apply, hτ0, hdeg0, pow_zero, mul_one, hr'.2 f] at h0
    have hnum' := hrad.num w' hwV' (u'.v T) (u'.nonneg T) hwall'
    have hmonoR := ((C.num A.K A.j A.F s H hs.1 hH.1 w' hw').2 hGd').2.2.2.2.2.2.2.1 0 (u'.v T) le_rfl
      (u'.nonneg T) hnum'.1
    rw [hnmE']
    calc u'.v (i f) ≤ supNormOnBall A.F s H 0 w' := h0
      _ ≤ supNormOnBall A.F s H (u'.v T) w' := hmonoR
      _ = A.idealNorm c w' * u'.v T ^ e := hnum'.2.2.2.2.1
      _ = u'.v T ^ e * A.idealNorm c w' := mul_comm _ _
  · intro h0
    apply hdeg
    rw [← hdd, h0]
    simp
  · rw [hcoef, hdd, hnmE, degree_equivMapDomain]
    have hc1 : coeff d₀ (τ₀ f) ∈ y := hkeep f hfy d₀
    have hc2 : i (coeff d₀ (τ₀ f)) ∈ u.R := huz.1 (hyz.1 ((mem_map_iff (i := i)).2 hc1))
    have hTu : T ∈ u.R := huz.1 hTz
    rw [u.mul _ (u.R.pow_mem hTu _) _ hc2, toFun_pow u hTu, ← hr.2, mul_comm, hval, hnum.2.2.2.2.1, mul_comm]
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
