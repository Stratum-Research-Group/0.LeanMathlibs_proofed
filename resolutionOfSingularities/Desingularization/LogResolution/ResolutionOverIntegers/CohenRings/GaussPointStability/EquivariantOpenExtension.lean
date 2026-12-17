import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.IdealNormSupBound
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase boundaryTube IsBase)
universe u

namespace StableExtension
variable (k : Type u) [CommRing k]

theorem equivariantOpenExtendsToStable_of_openMoveRefl [IsLocalRing k] (hI : IdealSheafProperties k) (hC : IntegralClosureProperties k) (hVT : ValuativeCriterion k) (hP : ValuativePointProperties k) (hV : VarietyProperties k)
    (hM : ModelProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupCalculus k) (hBlowupOpenOfIdealNormEq : BlowupOpenOfIdealNormEq k) (hMonomialIdealStableOnEquiv : MonomialIdealStableOnEquivariant k) (hRefl : GaussPoint.OpenMoveRefl k)
    (hGS : GlobalStabilisation k) : EquivariantOpenExtendsToStable k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hBlowupModel hAC hCy hUnc F₀ N l X' hB hBig I U hIq hUo hUne hUinv hUeq
  have hXv : IsNormalVariety X'.F.X := X'.F.var
  have hXo : IsOpenSubspace X'.F.X X'.F.X := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormIntegralClosure.isOpenSubspace_self hV hXv
  have hXm : X'.F.IsBlowupModel X'.F.X := (hM.self X'.F).1
  obtain ⟨Jst, D, hD, hst, hnorm, hconst⟩ :=
    hGS K K' p O V κ red e mt s t φ hBlowupModel hAC hCy hUnc F₀ N l X' hB hBig I hIq
  refine ⟨Jst, hst, ?_⟩
  have hJ2 : X'.F.IsAdmissibleIdeal X'.F.X (idealPow I D) := (hM.qops hXm hXo hIq hIq).2.2.1 D
  have hone : X'.F.IsAdmissibleIdeal X'.F.X unitIdeal := by
    refine ⟨(hI.ops hIq.1 hIq.1).2.2.2.2, (hI.ops_inv hIq.1 hIq.2.1 hIq.2.1).2.2.2.2, fun R hR x hx => ?_⟩
    have hπq := (hM.var hXm).2.2.2.1
    have hxR : x ∈ R := (hI.at_pt hXo hπq.1 hR).1 hx
    exact ⟨hxR, 1, by rw [pow_one]; exact Submodule.subset_span (show x ∈ (R : Set K') from hxR)⟩
  have hJc : X'.F.IsAdmissibleIdeal X'.F.X (idealMul (idealPow I D) unitIdeal) := (hM.qops hXm hXo hJ2 hone).1
  have hnJc : ∀ w : LocalSeminorm k K', (∃ R ∈ X'.F.X, w.IsCentredAt R) →
      idealNorm X'.F.X (idealMul (idealPow I D) unitIdeal) w = idealNorm X'.F.X I w ^ D := by
    intro w hc
    obtain ⟨h1, -⟩ := hP.norm_ops hXv hJ2.1 hone.1 hc
    obtain ⟨-, -, h3, -⟩ := hP.norm_ops hXv hIq.1 hIq.1 hc
    obtain ⟨R, hR, hcR⟩ := hc
    obtain ⟨-, -, -, -, -, -, h7⟩ := hP.norm_ops hXv hone.1 hone.1 ⟨R, hR, hcR⟩
    have h8 : idealNorm X'.F.X unitIdeal w = 1 :=
      (h7 R hR hcR).2 (show (1 : K') ∈ (R : Set K') from R.one_mem)
    rw [h1, h3 D, h8, mul_one]
  have hcont : ∀ R ∈ X'.F.X, idealMul (idealPow I D) unitIdeal R ⊆ idealIntegralClosure R (Jst R) := by
    apply Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormIntegralClosure.subset_idealIntegralClosure_of_idealNorm_le hI hC hVT hP hV hM hst.1 hJc.1
    intro w hw
    obtain ⟨R, hR, hc⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormIntegralClosure.exists_isCentredAt_of_mem_tube hM hw.1
    rw [hnJc w ⟨R, hR, hc⟩, hnorm w hw]
    have h0 : 0 ≤ idealNorm X'.F.X I w := (hP.norm_ops hXv hIq.1 hIq.1 ⟨R, hR, hc⟩).2.2.2.2.1
    exact pow_le_pow_left₀ h0 (idealNorm_le_supClosedMoves hP hRefl hBlowupModel hAC hCy hB hBig hIq.1 hw) D
  have hopen : IsOpenSubspace U (normalizedBlowup X'.F.X (idealPow I D)) := by
    rw [hN2.pow hXv hIq.1 hD]; exact hUo
  have hprinc : ∀ R ∈ U, IsPrincipalAt (pullback X'.F.X unitIdeal) R := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormIntegralClosure.exists_mem_dominates_of_mem_normalizedBlowup (hUo.1 hR)
    exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormIntegralClosure.isPrincipalAt_pullback_unitIdeal hR₀ hd
  have hW : X'.F.IsBlowupModel (normalizedBlowup X'.F.X I) := hM.isModel_blowup hXm hIq
  have hnv : IsNormalVariety (normalizedBlowup X'.F.X I) := (hN.var hXv hIq.1).1
  have hUv : IsNormalVariety U := hV.openVar K' U _ hnv hUo hUne
  have hUX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver U X'.F.X := fun R hR => Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormIntegralClosure.exists_mem_dominates_of_mem_normalizedBlowup (hUo.1 hR)
  have hUo' : IsOpenSubspace U U := ⟨subset_rfl, hUo.2⟩
  have hpq : X'.F.IsAdmissibleIdeal U (pullback X'.F.X I) := hM.pullbackIdealQuasiCoherent K' l X'.F _ U I hW hUo hIq
  have hmono : ∀ R ∈ U, IsMonomialIdealAt (pullback X'.F.X X'.F.π) (pullback X'.F.X I) R :=
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormIntegralClosure.isMonomialIdealAt_of_isCosupportedIn_of_isPrincipalAt hI hUo' hpq.1 hpq.2.2 (fun R hR => (hN.var hXv hIq.1).2.2.1 R (hUo.1 hR))
  have hstab : IsStableOn V t (some N) X' U U (pullback X'.F.X I) :=
    (hMonomialIdealStableOnEquiv K K' p O V mt t hAC hCy F₀.toEquivariantBoundaryVariety (some N) l X' F₀.pe hB _ U hW hUo hUinv hUeq).1
      _ hpq.1 hpq.2.1 hpq.2.2 hmono
  have htr : ∀ Q : UntiltPoint V k K' t, (∃ R ∈ U, IsCenter Q R) →
      untiltIdealNorm U (pullback X'.F.X I) Q = untiltIdealNorm X'.F.X I Q := by
    rintro Q ⟨R, hR, hc⟩
    obtain ⟨wQ, hwQ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t K' p O V hCy Q
    rw [MoveCenter.untiltIdealNorm_eq_idealNorm hwQ, MoveCenter.untiltIdealNorm_eq_idealNorm hwQ]
    exact hP.norm_pull hXv hUv hUX hIq.1 ⟨R, hR, (MoveCenter.isCenter_iff_isCenteredAt hwQ R).1 hc⟩
  have htube : ∀ w ∈ X'.F.tube U, idealNorm X'.F.X Jst w = idealNorm X'.F.X (idealMul (idealPow I D) unitIdeal) w := by
    intro w hw
    have hwX : w ∈ X'.F.tube X'.F.X := by
      rw [← (hM.var hW).2.2.2.2.1]
      obtain ⟨R, hR, hc⟩ := hw.2.2
      exact ⟨hw.1, hw.2.1, R, hUo.1 hR, hc⟩
    obtain ⟨R₀, hR₀, hc₀⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormIntegralClosure.exists_isCentredAt_of_mem_tube hM hwX
    rw [hnJc w ⟨R₀, hR₀, hc₀⟩]
    by_cases hπ : idealNorm X'.F.X X'.F.π w < 1
    · have hz : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X := ⟨hwX, hπ⟩
      have hG : supIdealNormOverClosedMoves V t N X' I w = idealNorm X'.F.X I w := by
        apply hconst w hz
        intro P Q hPw hmv
        have hPU : P ∈ untiltTube (V := V) (t := t) X'.F U :=
          GaussPoint.mem_untiltTube_of_mem_boundaryTube hPw (show w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F U from ⟨hw, hπ⟩)
        obtain ⟨RQ, hRQ, hs, -⟩ := hUeq.2 P hPU Q hmv
        rw [← htr Q ⟨RQ, hRQ, hs.2.1⟩, ← htr P hPU.2.2.1]
        exact hstab.2.2.2 P hPU Q hmv
      rw [hnorm w hz, hG]
    · rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormIntegralClosure.idealNorm_eq_one_of_not_boundaryIdeal_lt_one hI hP hV hst.1 hR₀ hc₀ hπ,
        Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormIntegralClosure.idealNorm_eq_one_of_not_boundaryIdeal_lt_one hI hP hV hIq hR₀ hc₀ hπ, one_pow]
  exact hBlowupOpenOfIdealNormEq K' l X'.F X'.F.X U Jst (idealPow I D) unitIdeal hXm hst.1 hJ2 hone hcont hopen hprinc htube

end StableExtension
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
