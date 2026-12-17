import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.DoubleChartHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UntiltReesPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltReesPrimesOfFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfUntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance IsLocalRing NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

theorem exists_point_center_of_one_not_mem_boundaryIdeal {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {κ k L : Type u} [Field κ] [CommRing k] [Field L] [Algebra k L]
    [FaithfulSMul k L] (sd : DoubleChartSide p C κ k L) (po : sd.HasCenters V) (h0 : (sd.π : L) ≠ 0) {R' : Subalgebra k L} (hR' : R' ∈ sd.blowupModel)
    (h1 : (1 : L) ∉ sd.boundaryIdeal R') : ∃ w : LocalSeminorm k L, w.R = ⊤ ∧ w.IsCentredAt R' ∧ (∀ a ∈ sd.R, w.v a ≤ 1) ∧ 0 < w.v sd.π ∧ w.v sd.π < 1 := by
  obtain ⟨w, -, hw, c⟩ := (sd.b0.model.surj sd.model hR').1
  have hle := po.le R' hR'
  refine ⟨w, hw, c, fun a ha => (c.2 a (hle ha)).1, (w.nonneg _).lt_of_ne' fun e => ?_, (c.2 _ (hle sd.π.2)).2.2 fun hu => h1 ?_⟩
  · exact (w.supp _ (hw ▸ trivial)).1 e ⟨hw ▸ trivial, h0, hw ▸ trivial⟩
  · rw [po.pi R' hR']
    exact Submodule.mem_span_singleton.2 ⟨⟨_, hu.2.2⟩, inv_mul_cancel₀ h0⟩

variable {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] {red₀ : Λ →+* κ} {e m : ℕ} {s₀ : Fin e → Λ}
  {t : Fin m → Λ} {φ : Λ →+* Λ} {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra κ Kb] {jj : ℕ}
  {F : EquivariantBoundaryVariety Λ K jj} {Fb : EquivariantBoundaryVariety κ Kb jj} {red : Λ →+* κ} {D : DoubleChart p Λ K κ Kb} {T : Finset K} {Tb : Finset Kb}
  (hB : FrobeniusLiftBase Λ p κ red₀ s₀ t φ) (bx : CompletionAndChartHypotheses Λ κ) (h : DoubleChartHypotheses V t F Fb red D T Tb) (hAC : MonicPolynomialsHaveRoots V) (hF1 : BoundedSeminormsArePullbacks V κ)
  (pu : (untiltSide hB bx h).HasCenters V) (pt : (tiltSide hB bx h).HasCenters V)

include hB hAC in
theorem exists_untiltPoint_tiltPoint_of_corresponds {ju jt : D.S →+* WittVector p O} (hu : LiesOnChart V D.C ju)
    (hc : Corresponds V D.C ju ((WittVector.constantCoeff).comp jt)) :
    ∃ (P : UntiltPoint V Λ K t) (τP : TiltPoint V κ Kb), D.IsChartLift V P ju ∧
      D.IsChartForm V τP ((WittVector.constantCoeff).comp jt) ∧ D.Corresponds V P τP := by
  obtain ⟨P, hP⟩ := exists_untiltPoint_isChartLift hB hAC hu
  obtain ⟨τP, hτ⟩ := existsTiltPointOfChartPoint V Λ K κ Kb D _ hc.1
  exact ⟨P, τP, hP, hτ, _, _, hP, hτ, hc⟩

include hAC in
theorem iSup_valuation_untiltSide_eq_tiltSide {ju jt wu wt} (hu : LiesOnChart V D.C ju) (hc : Corresponds V D.C ju ((WittVector.constantCoeff).comp jt))
    (su : (untiltSide hB bx h).HasValuesOf V wu ju)
    (st : (tiltSide hB bx h).HasValuesOf V wt jt) : ⨆ f ∈ T, wu.v f = ⨆ f ∈ Tb, wt.v f := by
  obtain ⟨P, τP, hP, hτ, c⟩ := exists_untiltPoint_tiltPoint_of_corresponds (Kb := Kb) hB hAC hu hc
  rw [iSup_eq_untiltMaxNorm_of_untiltSide_hasValuesOf hB bx h hP su, iSup_eq_tiltMaxNorm_of_tiltSide_hasValuesOf hB bx h hτ st]
  exact h.mp.2.2.2.2.2.2.1 P τP c

include hAC pu pt in
theorem untiltSide_center_le_iff_tiltSide_center_le (hT : CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ κ hB) {ju₁ jt₁ ju₂ jt₂ Ru₁ Rt₁ Ru₂ Rt₂} (hu₁ : LiesOnChart V D.C ju₁)
    (ht₁ : LiesOnChart V (tiltChart D.C) jt₁) (hc₁ : Corresponds V D.C ju₁ ((WittVector.constantCoeff).comp jt₁)) (hu₂ : LiesOnChart V D.C ju₂)
    (ht₂ : LiesOnChart V (tiltChart D.C) jt₂) (hc₂ : Corresponds V D.C ju₂ ((WittVector.constantCoeff).comp jt₂))
    (a₁ : (untiltSide hB bx h).IsCenter V ju₁ Ru₁)
    (b₁ : (tiltSide hB bx h).IsCenter V jt₁ Rt₁) (a₂ : (untiltSide hB bx h).IsCenter V ju₂ Ru₂) (b₂ : (tiltSide hB bx h).IsCenter V jt₂ Rt₂) :
    Ru₂ ≤ Ru₁ ↔ Rt₂ ≤ Rt₁ := by
  obtain ⟨P₁, τ₁, hP₁, hτ₁, c₁⟩ := exists_untiltPoint_tiltPoint_of_corresponds (Kb := Kb) hB hAC hu₁ hc₁
  obtain ⟨P₂, τ₂, hP₂, hτ₂, c₂⟩ := exists_untiltPoint_tiltPoint_of_corresponds (Kb := Kb) hB hAC hu₂ hc₂
  exact hT hAC K Kb jj F Fb red D T Tb h.ch h.sub h.chb h.subb h.surj h.rc h.pi h.pib h.mp P₁ P₂ τ₁ τ₂ _ _ _ _ c₁ c₂
    ((isCenterOfUntiltPointIn_iff_untiltSide_isCenter hB bx h pu hP₁ _).2 a₁) ((isCenterOfUntiltPointIn_iff_untiltSide_isCenter hB bx h pu hP₂ _).2 a₂) ((isCenterOfTiltPointIn_iff_tiltSide_isCenter hB bx h pt ht₁ hτ₁ _).2 b₁)
    ((isCenterOfTiltPointIn_iff_tiltSide_isCenter hB bx h pt ht₂ hτ₂ _).2 b₂)

include hAC hF1 pu in
theorem untiltSide_exists_isCenter_of_one_not_mem : ∀ R' ∈ (untiltSide hB bx h).blowupModel, (1 : K) ∉ (untiltSide hB bx h).boundaryIdeal R' → ∃ j, LiesOnChart V D.C j ∧ (untiltSide hB bx h).IsCenter V j R' := by
  intro R' hR' h1
  obtain ⟨w, hw, c, hle, h0, hlt⟩ := exists_point_center_of_one_not_mem_boundaryIdeal _ pu (UntiltIntegralClosureOfNormBound.uniformizer_ne_zero hB D) hR' h1
  obtain ⟨P, hP⟩ := UntiltIntegralClosureOfNormBound.exists_untiltPoint_liesOver_of_le_one V hB hAC hF1 h.ch w hw hle
    (by simpa using UntiltIntegralClosureOfNormBound.toFun_lt_one_of_not_isUnit D w hw hle hlt (UntiltIntegralClosureOfNormBound.not_isUnit_p hB))
    fun i => UntiltIntegralClosureOfNormBound.toFun_lt_one_of_not_isUnit D w hw hle hlt (UntiltIntegralClosureOfNormBound.not_isUnit_param hB i)
  obtain ⟨j, hj⟩ := existsChartLiftOfUntiltPoint_of_frobeniusLiftBase V Λ K κ Kb hB hAC red D P h.rc (fun x => by rw [← hP.1, hw]; trivial)
    (fun x => hP.2 _ ▸ hle x x.2) (hP.2 _ ▸ h0) (hP.2 _ ▸ hlt)
  exact ⟨j, hj.2.1, hR', w, untiltSide_hasValuesOf_of_liesOver hB bx h hj hP, c⟩

include hF1 pt in
theorem tiltSide_exists_isCenter_of_one_not_mem : ∀ R' ∈ (tiltSide hB bx h).blowupModel, (1 : Kb) ∉ (tiltSide hB bx h).boundaryIdeal R' →
    ∃ j, LiesOnChart V (tiltChart D.C) j ∧ (tiltSide hB bx h).IsCenter V j R' := by
  intro R' hR' h1
  obtain ⟨w, hw, c, hle, h0, hlt⟩ := exists_point_center_of_one_not_mem_boundaryIdeal _ pt (TiltIntegralClosureOfNormBound.tiltUniformizer_ne_zero D) hR' h1
  obtain ⟨q, -, hq⟩ := (baseRingProperties_residueField hB).base.top (show IsFractionField D.Rb from h.chb.2.1)
  obtain ⟨P, hP⟩ := TiltIntegralClosureOfNormBound.exists_tiltPoint_liesOver_of_localizationAt V hF1 w D.Rb h.chb.1 q (hw.trans hq)
  obtain ⟨τ, hτ⟩ := existsChartFormOfTiltPoint V Λ K κ Kb red D P h.rc (fun x => by rw [← hP.1, hw]; trivial)
    (fun x => hP.2 _ ▸ hle x x.2) (hP.2 _ ▸ h0) (hP.2 _ ▸ hlt)
  obtain ⟨j, hj, rfl⟩ := exists_liesOnChart_tiltChart_comp_eq hτ.2.1
  exact ⟨j, hj, hR', w, tiltSide_hasValuesOf_of_liesOver hB bx h hτ hP, c⟩

include hAC hF1 pu pt in
theorem nonempty_matchedPair_tiltSide_untiltSide (hT : CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ κ hB) : Nonempty (MatchedPair V true (tiltSide hB bx h) (untiltSide hB bx h)) := by
  obtain ⟨r₀, γ, I, hI, hα, -, hU, -⟩ := h.mp.2.2.2.2.2.2.2
  refine ⟨⟨rfl, CharP.cast_eq_zero κ p, fun jo js wo ws c so ss => (iSup_valuation_untiltSide_eq_tiltSide hB bx h hAC c.2.1 c.2.2 ss so).symm, r₀, γ, I, hI, hα,
    fun j j'' w w'' hj hj'' hin hw hw'' => ?_, fun j j'' R' hj hj'' hin hc => ?_,
    fun _ _ _ _ _ _ _ _ c₁ c₂ a₁ b₁ a₂ b₂ => (untiltSide_center_le_iff_tiltSide_center_le hB bx h hAC pu pt hT c₁.2.1 c₁.1 c₁.2.2 c₂.2.1 c₂.1 c₂.2.2 b₁ a₁ b₂ a₂).symm,
    tiltSide_exists_isCenter_of_one_not_mem hB bx h hF1 pt⟩⟩
  · obtain ⟨P, hP⟩ := exists_untiltPoint_isChartLift hB hAC hj
    obtain ⟨Q, hQ⟩ := exists_untiltPoint_isChartLift hB hAC hj''
    exact (iSup_eq_untiltMaxNorm_of_untiltSide_hasValuesOf hB bx h hQ hw'').trans ((hU P Q j j'' hP hQ hin).trans (iSup_eq_untiltMaxNorm_of_untiltSide_hasValuesOf hB bx h hP hw).symm)
  · obtain ⟨P, hP⟩ := exists_untiltPoint_isChartLift hB hAC hj
    obtain ⟨Q, hQ⟩ := exists_untiltPoint_isChartLift hB hAC hj''
    obtain ⟨w, hw⟩ := exists_over_untiltPoint hB P
    obtain ⟨w', hw'⟩ := exists_over_untiltPoint hB Q
    obtain ⟨h1, h2⟩ := reesPrimesConstantOnPolydisc_of_frobeniusLiftBase V Λ κ hB hAC K Kb D T _ P j h.ch h.mp.1 h.mp.2.2.1 hP (ite_normAt_prod_pos_and_le_one hj hI hα)
      (fun Q' j' hQ' hin' => hU P Q' j j' hP hQ' hin') Q j'' hQ hin
    have e₁ : w.v = P.seminorm := funext hw.2
    have e₂ : w'.v = Q.seminorm := funext hw'.2
    exact isCenter_of_isCenter_of_valuation_lt_iff _ (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hB) pu hj hj'' (untiltSide_hasValuesOf_of_liesOver hB bx h hP hw) (untiltSide_hasValuesOf_of_liesOver hB bx h hQ hw') (by rw [e₁, e₂]; exact h1)
      (by rw [e₁, e₂]; exact h2) hc

include hAC hF1 pu pt in
theorem nonempty_matchedPair_untiltSide_tiltSide (hT : CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ κ hB) : Nonempty (MatchedPair V false (untiltSide hB bx h) (tiltSide hB bx h)) := by
  obtain ⟨r₀, γ, I, hI, hα, -, -, hU⟩ := h.mp.2.2.2.2.2.2.2
  have := hB.charZero
  have hr : ∀ j : D.S →+* WittVector p O,
      (fun i => if i ∈ I then (normAt V (tiltChart D.C) j (∏ l, (tiltChart D.C).coord l ^ γ l) : ℝ) else 1) =
      fun i => if i ∈ I then (V.v ((WittVector.constantCoeff).comp j (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1 :=
    fun j => by simp only [normAt_tiltChart_eq_v_comp]; rfl
  refine ⟨⟨rfl, ⟨CharP.cast_eq_zero κ p, (RingHom.charZero_iff (FaithfulSMul.algebraMap_injective Λ K)).1 this⟩,
    fun jo js wo ws c so ss => iSup_valuation_untiltSide_eq_tiltSide hB bx h hAC c.1 c.2.2 so ss, r₀, γ, I, hI, hα,
    fun j j'' w w'' hj hj'' hin hw hw'' => ?_, fun j j'' R' hj hj'' hin hc => ?_,
    fun _ _ _ _ _ _ _ _ c₁ c₂ a₁ b₁ a₂ b₂ => untiltSide_center_le_iff_tiltSide_center_le hB bx h hAC pu pt hT c₁.1 c₁.2.1 c₁.2.2 c₂.1 c₂.2.1 c₂.2.2 a₁ b₁ a₂ b₂,
    untiltSide_exists_isCenter_of_one_not_mem hB bx h hAC hF1 pu⟩⟩
  · obtain ⟨P, hP⟩ := exists_tiltPoint_isChartForm (Kb := Kb) hj
    obtain ⟨Q, hQ⟩ := exists_tiltPoint_isChartForm (Kb := Kb) hj''
    rw [hr, inPolydisc_tiltChart_iff] at hin
    exact (iSup_eq_tiltMaxNorm_of_tiltSide_hasValuesOf hB bx h hQ hw'').trans ((hU P Q _ _ hP hQ hin).trans (iSup_eq_tiltMaxNorm_of_tiltSide_hasValuesOf hB bx h hP hw).symm)
  · obtain ⟨P, hP⟩ := exists_tiltPoint_isChartForm (Kb := Kb) hj
    obtain ⟨Q, hQ⟩ := exists_tiltPoint_isChartForm (Kb := Kb) hj''
    obtain ⟨w, hw⟩ := exists_over_tiltPoint hP
    obtain ⟨w', hw'⟩ := exists_over_tiltPoint hQ
    rw [hr, inPolydisc_tiltChart_iff] at hin
    obtain ⟨h1, h2⟩ := tiltReesPrimesEqOfMaxNormConstOnPolydisc_of_frobeniusLiftBase V Λ κ hB hAC K Kb D Tb _ P _ h.chb h.mp.2.1 h.mp.2.2.2.1 hP
      (fun i => congrFun (hr j) i ▸ ite_normAt_prod_pos_and_le_one hj hI hα i) (fun Q' j' hQ' hin' => hU P Q' _ j' hP hQ' hin') Q _ hQ hin
    have e₁ : w.v = P.seminorm := funext hw.2
    have e₂ : w'.v = Q.seminorm := funext hw'.2
    exact isCenter_of_isCenter_of_valuation_lt_iff _ (FrobeniusLiftBase.BlowupFoundations.gradingProperties κ) pt hj hj'' (tiltSide_hasValuesOf_of_liesOver hB bx h hP hw) (tiltSide_hasValuesOf_of_liesOver hB bx h hQ hw') (by rw [e₁, e₂]; exact h1)
      (by rw [e₁, e₂]; exact h2) hc

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
