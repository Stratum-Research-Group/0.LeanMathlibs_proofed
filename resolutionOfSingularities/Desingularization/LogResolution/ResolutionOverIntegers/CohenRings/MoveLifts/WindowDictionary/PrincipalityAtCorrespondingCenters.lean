import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CorrespondingPointsInTubes
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.SeminormPointLiftOfFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartCorrespondenceTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.PrincipalityTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison NNReal
universe u

namespace ChartUnitProducts

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isCentredAt_of_dominates {w : LocalSeminorm k K} {R S : Subalgebra k K} (hS : w.IsCentredAt S) (h : Dominates S R) : w.IsCentredAt R := by
  refine ⟨h.1.trans hS.1, fun f hf => ⟨(hS.2 f (h.1 hf)).1, ?_⟩⟩
  rw [(hS.2 f (h.1 hf)).2]
  exact ⟨fun a b => a ⟨h.1 hf, b.2.1, h.1 b.2.2⟩, fun a => (h.2 ⟨hf, a⟩).2⟩

theorem toFun_eq_one_of_isUnitIn {w : LocalSeminorm k K} {R : Subalgebra k K} (hc : w.IsCentredAt R) {u : K} (hu : IsUnitIn R u) : w.v u = 1 :=
  le_antisymm (hc.2 u hu.1).1 (not_lt.1 fun h => ((hc.2 u hu.1).2.1 h) hu)

theorem toFun_prod (w : LocalSeminorm k K) {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ w.R) :
    w.v (∏ i ∈ s, f i) = ∏ i ∈ s, w.v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w.one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, w.mul _ (hf a) _ (prod_mem fun i _ => hf i), ih]

theorem toFun_pow (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) : ∀ n : ℕ, w.v (x ^ n) = w.v x ^ n
  | 0 => by simp [w.one]
  | n + 1 => by rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, toFun_pow w hx n, pow_succ]

theorem coe_prod_zpow_eq_prod_pow_toNat {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (ha : ∀ i, 0 ≤ a i) :
    ((∏ i, e i ^ a i : Kˣ) : K) = ∏ i, (e i : K) ^ (a i).toNat := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_lhs => rw [← Int.toNat_of_nonneg (ha i)]
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

theorem chartUnits_mem {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i)
    (i : Fin C.r) : (C.e i : K) ∈ R := by
  classical
  have h := C.mem (Pi.single i 1) ((hC _).2 fun j => by
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_apply, hj])
  rw [coe_prod_zpow_eq_prod_pow_toNat C.e _ (fun j => by by_cases hj : j = i <;> simp [Pi.single_apply, hj])] at h
  rwa [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp), Pi.single_eq_same,
    Int.toNat_one, pow_one] at h

theorem toFun_prod_zpow_chartUnits {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i)
    (w : LocalSeminorm k K) (hRw : R ≤ w.R) (a : Fin C.r → ℤ) (ha : ∀ i, 0 ≤ a i) :
    w.v ((∏ i, C.e i ^ a i : Kˣ) : K) = ∏ i, w.v (C.e i) ^ (a i).toNat := by
  rw [coe_prod_zpow_eq_prod_pow_toNat C.e a ha, toFun_prod w _ _ (fun i => pow_mem (hRw (chartUnits_mem C hC i)) _)]
  exact Finset.prod_congr rfl fun i _ => toFun_pow w (hRw (chartUnits_mem C hC i)) _
end

end ChartUnitProducts

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.PrincipalityTransfer.ChartUnitProducts

theorem principalIffAtCorrespondingCenters_of_existsSncCoordsSameNorms (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red₀ s t φ)
    (hN : ExistsSncCoordsSameNorms V Λ κ hB) (hTub : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent V Λ κ hB) (hOf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.SeminormPointLiftsToUntiltPoint Λ t κ p)
    (hEveryPointCorrespondsToTilt : ∀ (n : ℕ) (S : Type u) [CommRing S], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.EveryPointCorrespondsToTilt V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift V n S)
    (hUL : ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [Field Kb] [Algebra κ Kb], ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K κ Kb hB)
    (hBΛ : ChartAxioms Λ) (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) (hNΛ : NormalizedBlowupProperties Λ) (hVTΛ : ValuativeCriterion Λ)
    (hBk : ChartAxioms κ) (hVk : VarietyProperties κ) (hIk : IdealSheafProperties κ) (hPk : ValuativePointProperties κ) (hNk : NormalizedBlowupProperties κ) (hVTk : ValuativeCriterion κ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters.HasPrincipalIffAtCorrespondingCenters V Λ κ hB := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj T O' Ob J Jb L Lb D hCoh hM hPo hD hM₂ hPo₂ hInv P τP R Rb hC hR hRb hR1 hs hsb
  have hPV := principal_of_valuativeCriterion Λ hVΛ hIΛ hPΛ hVTΛ
  have hPVb := principal_of_valuativeCriterion κ hVk hIk hPk hVTk
  have hNG := normGenerated_of_idealSheafProperties Λ hIΛ hNΛ hPΛ
  have hNGb := normGenerated_of_idealSheafProperties κ hIk hNk hPk
  have hNP := normPullback_of_idealSheafProperties Λ hIΛ hNΛ hPΛ
  have hNPb := normPullback_of_idealSheafProperties κ hIk hNk hPk
  have hCG := cosupportGenerated_of_varietyProperties Λ hVΛ hIΛ hNΛ hPΛ
  have hCGb := cosupportGenerated_of_varietyProperties κ hVk hIk hNk hPk
  have hPrincipalIffPowPrincipal := principalIffPowPrincipal_of_chartAxioms Λ hBΛ hVΛ
  have hTPt := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsTiltPointOfChartPoint V Λ K κ Kb
  have hNCb : NormalizedBlowupValuativeCriterion κ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.normalizedBlowupValuativeCriterion_of_properties κ hBk hVk hNk hPk
  obtain ⟨C, Cb, hr, hCs, hCbs, hnorm⟩ := hN hAC hF1 K Kb jj T O' Ob J Jb hCoh hM hPo P τP R Rb hC hR hRb hR1 hs
  obtain ⟨hPart1, hPart2⟩ := exists_corresponds_mem_tubes V Λ κ hB hTub hEveryPointCorrespondsToTilt hCB hUL hBΛ hVΛ hIΛ hPΛ hNΛ hBk hVk hIk hPk hNk hAC hF1
    K Kb jj T O' Ob J Jb hCoh hM hPo P τP R Rb hC hR hRb hR1
  have hM' := hM
  obtain ⟨⟨hO, hOb, -⟩, hJi, -, hJbi, -, -⟩ := hM'
  obtain ⟨-, hL'i, hL'cos, hLbi, hLbcos, hLnorm⟩ := hM₂
  have hRn : R ∈ normalizedBlowup O' J := hR.1
  have hRbn : Rb ∈ normalizedBlowup Ob Jb := hRb.1
  obtain ⟨R₁, hR₁O, hd₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRn
  obtain ⟨Rb₁, hRb₁O, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRbn
  have hOv : IsNormalVariety O' := hVΛ.openVar K O' T.F.X T.F.var hO ⟨R₁, hR₁O⟩
  have hObv : IsNormalVariety Ob := hVk.openVar Kb Ob T.Fb.X T.Fb.var hOb ⟨Rb₁, hRb₁O⟩
  have hRb1 : (1 : Kb) ∉ pullback T.Fb.X T.Fb.π Rb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPointCenter.one_notMem_pullback_of_isCenterOfTiltPointIn V T hIk hPk hOb hC hRb
  have hb₀ : (1 : K) ∉ pullback T.F.X T.F.π R₁ := by
    intro h; apply hR1
    rw [hIΛ.pull_self T.F.var T.F.idl (hO.1 hR₁O)] at h
    exact Submodule.subset_span ⟨R₁, hO.1 hR₁O, hd₁, h⟩
  have htz : ∀ P' ∈ untiltTube T (normalizedBlowup O' J) R, ∀ w : LocalSeminorm Λ K, P'.LiesOver w → w.IsCentredAt R → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' := by
    rintro P' ⟨-, w2, hov2, hwX, hπw, -⟩ w hov hc
    have hRe : w.R = w2.R := hov.1.trans hov2.1.symm
    exact ⟨hRe ▸ hwX, hRe ▸ hπw, R₁, ⟨hR₁O, hb₀⟩, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.PrincipalityTransfer.ChartUnitProducts.isCentredAt_of_dominates hc hd₁⟩
  have hprodeq : ∀ (P' : UntiltPoint V Λ K t) (τ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ Kb) (w : LocalSeminorm Λ K) (wb : LocalSeminorm κ Kb), T.Corresponds P' τ' →
      IsCenterOfUntiltPointIn (normalizedBlowup O' J) P' R → IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τ' Rb → P'.LiesOver w → τ'.LiesOver wb →
      ∀ a : Fin C.r → ℤ, ∏ i, w.v (C.e i) ^ (a i).toNat =
        ∏ j, wb.v (Cb.e j) ^ (a (Fin.cast hr.symm j)).toNat := by
    intro P' τ' w wb hC' hU hT hov hovb a
    refine Fintype.prod_equiv (finCongr hr) _ _ fun i => ?_
    rw [hov.2, hovb.2, hnorm P' τ' R Rb hC' hU hT le_rfl i]
    simp
  constructor
  · intro hPr
    obtain ⟨g, hg⟩ := (hPrincipalIffPowPrincipal K O' J L R D hOv hJi hL'i hRn hD).1 hPr
    obtain ⟨hgR, hg0, hrad⟩ := hCG K T.F.X O' J (idealPow L D) T.F.π R g T.F.var hO hJi hL'i hRn hL'cos hg
    obtain ⟨a, haQ, u, hu, hgu⟩ := C.mono g hgR hg0 hrad
    have ha : ∀ i, 0 ≤ a i := (hCs a).1 haQ
    have hab : ∀ j, 0 ≤ a (Fin.cast hr.symm j) := fun j => ha _
    have hmbR : ((∏ j, Cb.e j ^ (a (Fin.cast hr.symm j)) : Kbˣ) : Kb) ∈ Rb :=
      Cb.mem _ ((hCbs _).2 hab)
    obtain ⟨⟨hWi, hWv⟩, hWn⟩ := hNPb Kb Ob Jb Lb Rb hObv hJbi hLbi hRbn
    refine hPVb Kb (normalizedBlowup Ob Jb) (pullback Ob Lb) Rb _ 1 hWv hWi hRbn hmbR (Units.ne_zero _) one_pos ?_
    intro wb hwb hcb
    rw [pow_one, hWn wb hcb]
    obtain ⟨τ', hτ'T, hτ'w⟩ := exists_tiltPoint_mem_tiltTube_liesOver V T hAC hF1 hBk hM hRbn hwb hcb
    obtain ⟨P', hP'U, hC'⟩ := hPart1 τ' hτ'T
    obtain ⟨w, hov, hc⟩ := hP'U.1.2
    rw [← hLnorm P' τ' w wb hC' hov hτ'w (htz P' hP'U w hov hc),
      hNG K O' J (idealPow L D) R g w hOv hJi hL'i hRn hg hc, hgu,
      w.mul _ (hc.1 hu.1) _ (hc.1 (C.mem a haQ)), toFun_eq_one_of_isUnitIn hc hu, one_mul,
      toFun_prod_zpow_chartUnits C hCs w hc.1 a ha, toFun_prod_zpow_chartUnits Cb hCbs wb hcb.1 _ hab]
    exact hprodeq P' τ' w wb hC' hP'U.1 hτ'T.1 hov hτ'w a
  · rintro ⟨gb, hgb⟩
    obtain ⟨hgbR, hgb0, hradb⟩ :=
      hCGb Kb T.Fb.X Ob Jb Lb T.Fb.π Rb gb T.Fb.var hOb hJbi hLbi hRbn hLbcos hgb
    obtain ⟨ab, habQ, ub, hub, hgbu⟩ := Cb.mono gb hgbR hgb0 hradb
    have hab : ∀ j, 0 ≤ ab j := (hCbs ab).1 habQ
    have ha : ∀ i, 0 ≤ ab (Fin.cast hr i) := fun i => hab _
    have hmR : ((∏ i, C.e i ^ (ab (Fin.cast hr i)) : Kˣ) : K) ∈ R := C.mem _ ((hCs _).2 ha)
    obtain ⟨⟨hWi, hWv⟩, hWn⟩ := hNP K O' J (idealPow L D) R hOv hJi hL'i hRn
    refine (hPrincipalIffPowPrincipal K O' J L R D hOv hJi hL'i hRn hD).2
      (hPV K (normalizedBlowup O' J) (pullback O' (idealPow L D)) R _ 1 hWv hWi hRn hmR (Units.ne_zero _) one_pos ?_)
    intro w hw hc
    rw [pow_one, hWn w hc]
    obtain ⟨P', hP'U, hP'w⟩ := exists_untiltPoint_mem_untiltTube_liesOver V T hB hAC hF1 hOf hEveryPointCorrespondsToTilt hTPt hNCb hBΛ hVΛ hIΛ hPΛ hVk hIk hPk hM hRn hR1 hw hc
    obtain ⟨τ', hτ'T, hC'⟩ := hPart2 P' hP'U
    obtain ⟨wb, hovb, hcb⟩ := hτ'T.1.2
    rw [hLnorm P' τ' w wb hC' hP'w hovb (htz P' hP'U w hP'w hc),
      hNGb Kb Ob Jb Lb Rb gb wb hObv hJbi hLbi hRbn hgb hcb, hgbu,
      wb.mul _ (hcb.1 hub.1) _ (hcb.1 (Cb.mem ab habQ)), toFun_eq_one_of_isUnitIn hcb hub, one_mul,
      toFun_prod_zpow_chartUnits C hCs w hc.1 _ ha, toFun_prod_zpow_chartUnits Cb hCbs wb hcb.1 ab hab, hprodeq P' τ' w wb hC' hP'U.1 hτ'T.1 hP'w hovb]
    simp
end

theorem principalIffAtCorrespondingCentersEveryBase_of_transferNorm (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    (hN : TransferNormAtEveryBase p Λ kb) (hTub : TubesAtEveryBase p Λ kb) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters.HasPrincipalIffAtCorrespondingCentersForAllBases p Λ kb := by
  intro O _ _ _ Vp red e m s t φ hB
  have hF := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.isFrobeniusFinite_of_frobeniusLiftBase hB
  exact principalIffAtCorrespondingCenters_of_existsSncCoordsSameNorms Vp Λ kb hB (hN O Vp red s t φ hB) (hTub O Vp red s t φ hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.seminormPointLiftsToUntiltPoint_of_frobeniusLiftBase Λ p kb red s t φ hB)
    (fun n S _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.everyPointCorrespondsToTilt Vp n S) (fun n S _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.correspondenceIffNearTeichmullerLift Vp n S)
    (fun K Kb _ _ _ _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.existsUntiltPointOfLiftOfBoundaryParameters Vp Λ K kb Kb hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativeCriterion Λ hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.chartAxioms kb) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.varietyProperties kb) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.idealSheafProperties kb) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativePointProperties kb)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.normalizedBlowupProperties kb hF) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativeCriterion kb)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.PrincipalityTransfer
