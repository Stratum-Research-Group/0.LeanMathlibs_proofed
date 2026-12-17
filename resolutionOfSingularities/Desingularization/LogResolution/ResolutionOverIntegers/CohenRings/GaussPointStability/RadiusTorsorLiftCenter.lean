import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeLiftCenterOnBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdealProductAdmissibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts.isUnitIn_of_one_mem_spanIn {k L : Type u} [CommRing k] [Field L] [Algebra k L] {R : Subalgebra k L} {m : L} (hm : m ∈ R)
    (h : (1 : L) ∈ spanIn R {m}) : IsUnitIn R m := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  have ha' : (a : L) * m = 1 := ha
  have hm0 : m ≠ 0 := by rintro rfl; simp at ha'
  refine ⟨hm, hm0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left ha']
  exact a.2

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts.radiusTorsorLiftHasCenterOnBlowup_of_chartAxioms (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hPt : ValuativePointProperties k) (hTo : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hBlowupCovered : BlowupOfWeightIdealProductIsCovered k) :
    RadiusTorsorLiftHasCenterOnBlowup k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Dd r T Wp Vp hT hH hRad P hP hPX
  obtain ⟨hloc, hAC, hCy, hp, hBO, hBig, hBig'', hr, hv'', hNq, hDq, hWp, hVpW, hVne, hVinv, hunit, -, -⟩ := id hH
  obtain ⟨hD1, -, hTO⟩ := hRad
  have hDom : IsDomain (UntiltRing V P.ξ) := (hCy P.ξ P.dist).2.1
  have hT0 : T ≠ 0 := fun h => hT (h ▸ isAlgebraic_zero)
  obtain ⟨hPR, h1π, ⟨_, ⟨R₁, hR₁, rfl⟩, hcen⟩, -⟩ := hP
  have hR₁' := hR₁
  obtain ⟨R', hR'V, -, -, -, A₁, -, hR₁A, hdom⟩ := hR₁'
  have hR₁loc : IsLocalSubalgebra R₁ := (hB.spec_iff.1 hR₁A).1
  obtain ⟨Jw, -, hWpe⟩ := hWp
  have hR'W := hVpW.1 hR'V
  rw [hWpe] at hR'W
  obtain ⟨Rc, hRcX, -, -, -, -, -, -, hdomc⟩ := hR'W
  obtain ⟨A, m₁, m₂, hTorsorChart, hRcA, huc, hm₁0, hm₂0⟩ := WeightIdealProductDescent.exists_radiusTorsorChart_isUnitIn hTO hRcX
  obtain ⟨R₃, hR₃A, hd₃⟩ := WeightIdealProductDescent.exists_dominates_comapBase_of_mem_spec hB hRcA
  obtain ⟨hAch, -, hAX, hm₁A, hm₂A, -, -, hgen⟩ := hTorsorChart
  have hu1 : IsUnitIn R₁ (algebraMap K' K'' (m₂ / m₁) * T ^ r) := CubeVariety.isUnitIn_of_dominates hdom (CubeVariety.isUnitIn_of_dominates hdomc huc)
  have hρu : algebraMap K' K'' (m₁ / m₂) * (algebraMap K' K'' (m₂ / m₁) * T ^ r) = T ^ r := by
    rw [← mul_assoc, ← map_mul, show m₁ / m₂ * (m₂ / m₁) = 1 by field_simp, map_one, one_mul]
  obtain ⟨w, hw⟩ := hTo mt t K' p O V hCy P
  have hwc : w.IsCentredAt (comapBase (K := K') R₁) := (GaussPoint.isCenter_iff_isCenteredAt hw).1 hcen
  have hd₁ : Dominates (comapBase (K := K') R₁) R₃ :=
    ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase hdom) (ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase hdomc) hd₃)
  have hwc₃ : w.IsCentredAt R₃ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.isCentredAt_of_dominates hwc hd₁
  have hAR₃ : A ≤ R₃ := (hB.spec_iff.1 hR₃A).2.1
  have hm₂R₃ : IsUnitIn R₃ m₂ := isUnitIn_of_one_mem_spanIn (hAR₃ hm₂A) (by rw [← (hgen R₃ hR₃A).2]; exact hD1 R₃ (hAX hR₃A))
  have hR₃P : R₃ ≤ P.R := by rw [← hw.1]; exact hwc₃.1
  have hPA : P.R ∈ spec A := hV.chart_mem X'.F.var hAX hPR (le_trans hAR₃ hR₃P)
  have hm₁u : IsUnitIn P.R m₁ :=
    isUnitIn_of_one_mem_spanIn (hR₃P (hAR₃ hm₁A)) (by rw [← (hgen P.R hPA).1]; exact h1π)
  have hm₂u : IsUnitIn P.R m₂ := ⟨hR₃P hm₂R₃.1, hm₂0, hR₃P hm₂R₃.2.2⟩
  have hρU : IsUnitIn w.R (m₁ / m₂) := by
    rw [hw.1]
    refine ⟨?_, div_ne_zero hm₁0 hm₂0, ?_⟩
    · rw [div_eq_mul_inv]; exact P.R.mul_mem hm₁u.1 hm₂u.2.2
    · rw [inv_div, div_eq_mul_inv]; exact P.R.mul_mem hm₂u.1 hm₁u.2.2
  have hρR₁ : m₁ / m₂ ∈ comapBase (K := K') R₁ := by
    apply hd₁.1
    rw [div_eq_mul_inv]; exact R₃.mul_mem (hAR₃ hm₁A) hm₂R₃.2.2
  have hnorm : w.v (m₁ / m₂) = untiltIdealNorm X'.F.X X'.F.π P := by
    have hinv1 : w.v m₂⁻¹ = 1 := by
      have hU : IsUnitIn R₃ m₂⁻¹ := ⟨hm₂R₃.2.2, inv_ne_zero hm₂0, by rw [inv_inv]; exact hm₂R₃.1⟩
      have h1 := hwc₃.2 _ hU.1
      exact le_antisymm h1.1 (not_lt.1 fun h => h1.2.1 h hU)
    obtain ⟨⟨g, hg, hge⟩, -⟩ := hPt.norm (J := X'.F.π) (T := {m₁}) X'.F.var (hAX hR₃A) hwc₃ (Set.finite_singleton _)
      (Set.singleton_nonempty _) (by rintro x rfl; exact hAR₃ hm₁A) (hgen R₃ hR₃A).1
    rw [Set.mem_singleton_iff.1 hg] at hge
    rw [GaussPoint.untiltIdealNorm_eq_idealNorm hw, hge, div_eq_mul_inv, w.mul _ (hwc₃.1 (hAR₃ hm₁A)) _ (hwc₃.1 hm₂R₃.2.2), hinv1, mul_one]
  have hwρle : w.v (m₁ / m₂) ≤ 1 := (hwc.2 _ hρR₁).1
  have hwρpos : 0 < w.v (m₁ / m₂) := by
    rcases (w.nonneg (m₁ / m₂)).lt_or_eq with h | h
    · exact h
    · exact absurd ((w.supp _ hρU.1).1 h.symm) (not_not.2 hρU)
  set Λ : ℝ := w.v (m₁ / m₂) ^ ((r : ℝ)⁻¹) with hΛdef
  have hΛpos : 0 < Λ := Real.rpow_pos_of_pos hwρpos _
  have hΛle : Λ ≤ 1 := Real.rpow_le_one (w.nonneg _) hwρle (inv_nonneg.2 (Nat.cast_nonneg _))
  have hΛr : Λ ^ r = w.v (m₁ / m₂) := Real.rpow_inv_natCast_pow (w.nonneg _) hr.ne'
  obtain ⟨c, hc⟩ := V.exists_val (Real.toNNReal Λ) (Real.toNNReal_pos.2 hΛpos) (Real.toNNReal_le_one.2 hΛle)
  have hcv : ((V.v c : NNReal) : ℝ) = Λ := by rw [hc, Real.coe_toNNReal _ hΛpos.le]
  have hc0 : c ≠ 0 := by
    intro h; rw [h, map_zero] at hcv; simp at hcv; exact hΛpos.ne' hcv.symm
  have htn := untiltFieldNorm_teichmullerUntilt V hCy P.dist c
  have ht0 : teichmullerUntilt V P.ξ c ≠ 0 := by
    intro h
    rw [h, ((hCy P.ξ P.dist).2.2.2.2.1 0).mpr rfl] at htn
    exact hc0 (V.eq_zero c htn.symm)
  obtain ⟨w'', hw''⟩ := hTo mt t K'' p O V hCy (extendByTranscendental P T hT (teichmullerUntilt V P.ξ c))
  have hres : ∀ g, w''.v (algebraMap K' K'' g) = w.v g := fun g => by
    rw [hw''.2, hw.2]; exact extendByTranscendental_seminorm_algebraMap P T hT _ g
  have hRin : ∀ g ∈ w.R, algebraMap K' K'' g ∈ w''.R := fun g hg => by
    rw [hw''.1]; exact algebraMap_mem_extensionSubalgebra P T hT _ (hw.1 ▸ hg)
  have hTu : IsUnitIn w''.R T := by rw [hw''.1]; exact isUnitIn_liftSupport_of_ne_zero P T hT ht0
  have hwT : w''.v T = Λ := by
    rw [hw''.2]
    unfold UntiltPoint.seminorm
    split_ifs with h1
    · show ((untiltFieldNorm V P.ξ (extensionHom P T hT _ ⟨T, h1⟩) : ℝ)) = _
      rw [extensionHom_element, htn, hcv]
    · exact absurd (element_mem_extensionSubalgebra P T hT (teichmullerUntilt V P.ξ c)) h1
  have hτ : w''.v T ^ r = w.v (m₁ / m₂) := by rw [hwT, hΛr]
  have hN : ∀ x : K', IsIntegral w.R x → x ∈ w.R := by
    rw [hw.1]
    have hvar := X'.F.var
    obtain ⟨⟨s, -, -, hch, hXe⟩, -⟩ := hvar
    have hS' := hPR
    rw [hXe] at hS'
    simp only [Set.mem_iUnion] at hS'
    obtain ⟨A', hA's, hSA'⟩ := hS'
    exact (hB.pt ⟨A', hch A' hA's, hSA'⟩).2.1
  obtain ⟨Bc, -, hBinv, hR₁B, hBsub⟩ := (hBlowupCovered K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' _ Dd r T Wp Vp hH).2.2 R₁ hR₁
  have hBR₁ : Bc ≤ R₁ := (hB.spec_iff.1 hR₁B).2.1
  have hBb : ∀ b ∈ Bc, b ∈ w''.R ∧ w''.v b ≤ 1 := by
    refine Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.homogeneous_induction X''.F.G hBinv (fun b => b ∈ w''.R ∧ w''.v b ≤ 1) ?_ ?_ ?_
    · intro e b hb hbe
      obtain ⟨g, n, hgn⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.exists_eq_mul_pow_of_mem_piece X' X'' hv'' hT0 hbe
      have := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.mem_point_and_toFun_le_one_of_homogeneous w w'' hr hres hRin hTu hτ hρU hN hu1 hρu hwc (hBR₁ hb) hgn
      exact ⟨this.1, this.2.1⟩
    · exact ⟨w''.R.zero_mem, by rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.localSeminorm_apply_zero]; norm_num⟩
    · intro x y hx hy
      exact ⟨w''.R.add_mem hx.1 hy.1, (w''.add _ hx.1 _ hy.1).trans (max_le hx.2 hy.2)⟩
  have hR₂ : localizationAt Bc (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.centerIdeal w'' Bc hBb) ∈ normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r) := hBsub ⟨_, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.centerIdeal_isPrime w'' Bc hBb, rfl⟩
  have hcen₂ : w''.IsCentredAt (localizationAt Bc (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.centerIdeal w'' Bc hBb)) := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.isCentredAt_localizationAt_centerIdeal w'' Bc hBb
  refine ⟨c, hc0, by rw [hcv, hΛr, hnorm], ?_⟩
  intro _
  exact ⟨_, hR₂, (GaussPoint.isCenter_iff_isCenteredAt hw'').2 hcen₂⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts
