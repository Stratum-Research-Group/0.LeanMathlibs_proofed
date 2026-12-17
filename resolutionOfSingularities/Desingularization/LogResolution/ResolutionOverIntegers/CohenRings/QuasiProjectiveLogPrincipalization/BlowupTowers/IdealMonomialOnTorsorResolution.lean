import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerNormCongruence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.WideWindowMonomiality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorOverSncDomain
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorCongr
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.CountableTranscendenceDegree
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.OrderReductionCongr
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableBlowupLevel (exists_dominates_of_normalizedBlowup_chain radiusTorsor_eq_space isAdmissibleIdeal_idealAdd_idealPow isAdmissibleIdeal_pullback stableOfEqOn_isCosupportedIn_boundary isCosupportedIn_of_isMonomialIdealAt)
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem radiusExponentLargeEnough_of_trdeg_le (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) {r₀ : ℕ}
    (h : 4 * (Algebra.trdeg Λ K + m + e + 1) + 1 ≤ (r₀ : Cardinal)) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.RadiusExponentLargeEnough p F r₀ := by
  have hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  obtain ⟨⟨sc, -, ⟨A, hA⟩, hch, -⟩, -⟩ := F.var
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorChartBase.trdeg_lt_alephZero_of_isNormalAffineChart A (hch A hA))
  intro W hW R hR h1 δ hδ
  have hδ' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DepthDimension.dimAddPDegreeEq_unique hδ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.dimAddPDegreeEq_of_mem_boundary hB hFN F hsc W hW R hR h1)
  rw [hn] at h hδ'
  rw [Cardinal.toNat_natCast] at hδ'
  have h' : 4 * (n + m + e + 1) + 1 ≤ r₀ := by exact_mod_cast h
  omega

theorem radiusExponent_pos_of_trdeg_le {K : Type u} [Field K] [Algebra Λ K] {r₀ : ℕ}
    (h : 4 * (Algebra.trdeg Λ K + m + e + 1) + 1 ≤ (r₀ : Cardinal)) : 0 < r₀ := by
  rcases Nat.eq_zero_or_pos r₀ with h0 | h0
  · subst h0
    simp at h
  · exact h0

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem idealMonomialOnTorsorResolution_of_initialTorsorCondition (hT0 : InitialTorsorConditionOnTorusFrames Λ p κ red s t φ) (hO1a : OrderReductionOnRadiusTorsorFrames Λ p κ red s t φ) (hO1 : OrderReductionOnTorusFrames Λ p κ red s t φ)
    (hSK : StablePullbackOnTorusFrames Λ p κ red s t φ) (hPU : PullToExtensionInvertibleOfTorsor Λ) (hPR : BoundaryNormEqOfUntiltRestrictsTo Λ p κ red s t φ) :
    IdealMonomialOnTorsorResolutionOfWideWindow Λ p κ red s t φ := by
  intro hMB j H Hp _ _ Tp r₀ O _ _ _ Vp If hp hsnc hprin hQP htors _ hr₀ hAC hBoundedSeminormsPullback hCy hRes hBig hWin hIf hIfi hIfp M'
  have hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hMB
  have hB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hMB
  have hV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hMB
  have hI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hMB
  have hN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hMB hFN
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hMB hFN
  have hp₂ : Hp.F.p = p := htors.2.2.2.2.1.trans hp
  have hprem : StandardUntiltHypotheses Λ p κ red s t φ Hp.F Vp := ⟨hMB, hp₂, Hp.boundaryContainsParameters, hBoundedSeminormsPullback, hCy, hRes, hBig⟩
  have hr0 : 0 < r₀ := radiusExponent_pos_of_trdeg_le hr₀
  have hR0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.RadiusExponentLargeEnough p Hp.F r₀ := radiusExponentLargeEnough_of_trdeg_le hMB Hp.F Hp.boundaryContainsParameters hr₀
  have hDom : IsSncDomain H.F (fun _ => True) H.F.X :=
    ⟨⟨H.F.X, (hM.self H.F).1, ⟨subset_rfl, fun R hR => hV.pt H.F.var hR⟩⟩, ⟨⊤, hV.top H.F.var⟩, hsnc, H.F.inv,
      trivial⟩
  obtain ⟨V₀, mm, hmI, hmInv, hmMono, hV0, hV0dom, hw0, -⟩ :=
    hT0 hMB H.K Hp.K j H.F Hp.F O Vp H.boundaryContainsParameters hprem.2 hAC H.F.X r₀ Tp hDom hQP hprin hr0 htors hR0
  have htv : radiusTorsor H.F H.F.X r₀ Tp = Hp.F.X := radiusTorsor_eq_space hI H.F Hp.F r₀ Tp htors
  have hmI' : IsCoherentIdeal Hp.F.X mm := htv ▸ hmI
  have hmInv' : Hp.F.G.IsHomogeneousIdeal Hp.F.X mm := htv ▸ hmInv
  have hmMono' : ∀ R ∈ Hp.F.X, IsMonomialIdealAt (frameBoundaryIdeal Hp.F) mm R := htv ▸ hmMono
  have hV0' : V₀ = normalizedBlowup Hp.F.X mm := htv ▸ hV0
  have hmQ : Hp.F.IsAdmissibleIdeal Hp.F.X mm := ⟨hmI', hmInv', isCosupportedIn_of_isMonomialIdealAt hV Hp.F.var hmI' hmMono'⟩
  have hV0m : Hp.F.IsBlowupModel V₀ := ⟨mm, hmQ, hV0'⟩
  have hπ₂ : ∀ R ∈ Hp.F.X, IsPrincipalAt Hp.F.π R :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_of_isRadiusTorsorFrame hB hV H.F.var
      (fun R hR => by unfold IsPrincipalAt; rw [hI.pull_self H.F.var H.F.idl hR]; exact hprin R hR) htors
  have hWindowProps := hWin hMB Hp.K (j + 1) ⟨Hp.F, hp₂, Hp.boundaryContainsParameters, hπ₂⟩ O Vp hBoundedSeminormsPullback hCy hRes hBig
  obtain ⟨hI2, hI2i, hI2p, hI2pull⟩ := hPU H.K Hp.K j H.F Hp.F Tp r₀ If htors hprin hr0 hIf hIfi hIfp
  have hIMq : Hp.F.IsAdmissibleIdeal Hp.F.X (idealAdd (pullToExtension H.F.X If) (idealPow Hp.F.π (2 * M' + 2))) :=
    isAdmissibleIdeal_idealAdd_idealPow hV hI Hp.F hI2 hI2i (2 * M' + 2)
  have hV0ne : V₀.Nonempty := hV0dom.2.1
  have hV0var : IsNormalVariety V₀ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerInvariants.isNormalVariety_of_windowHypotheses Hp.F (fun _ => True) hV hM hw0 hV0ne
  have hV0o : IsOpenSubspace V₀ V₀ := ⟨subset_rfl, fun R hR => hV.pt hV0var hR⟩
  have hV0over : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V₀ Hp.F.X := fun R hR => by
    rw [hV0'] at hR
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TowerBlowupStep.exists_dominates_of_mem_normalizedBlowup hR
  have hq0 : Hp.F.IsAdmissibleIdeal V₀ (pullback Hp.F.X (idealAdd (pullToExtension H.F.X If) (idealPow Hp.F.π (2 * M' + 2)))) :=
    isAdmissibleIdeal_pullback hB hI Hp.F hV0o hV0over hw0.2.2.1 hIMq
  have hδ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.dimAddPDegreeDescendsAllFrames_of_finiteNormalization Λ p κ red s t φ hFN hMB Hp.K _ Hp.F Hp.boundaryContainsParameters
  obtain ⟨Vs, Is, Js, Ds, hVs0, hwL, htow⟩ :=
    existsBlowupTower_of_chartAxioms_of_dimAddPDegreeDescends Hp.F (fun _ _ : UntiltPoint Vp Λ Hp.K t => False)
      (fun V J => IsCoherentIdeal V J ∧ Hp.F.G.IsHomogeneousIdeal V J ∧ IsCosupportedIn V J (pullback Hp.F.X Hp.F.π)) (fun _ => True)
      hB hV hI hN hM hδ hAC hWindowProps (equivarianceIsPreserved_true Hp.F _) (hSK Hp.K (j + 1) Hp.F O Vp hprem) (stableOfEqOn_isCosupportedIn_boundary Hp.F)
      V₀ (principalIdeal Tp) (pullback Hp.F.X (idealAdd (pullToExtension H.F.X If) (idealPow Hp.F.π (2 * M' + 2)))) r₀ (r₀ * M' + 1) hw0 hq0 hq0
  have hchain : ∀ i < r₀ * M' + 1, Vs (i + 1) = normalizedBlowup (Vs i) (Is i) := fun i hi => (htow i hi).2.1
  have hmod : ∀ i, i ≤ r₀ * M' + 1 → Hp.F.IsBlowupModel (Vs i) := by
    intro i
    induction i with
    | zero => intro _; rw [hVs0]; exact hV0m
    | succ i ih =>
      intro hi
      rw [hchain i (by omega)]
      have ts := (htow i (by omega)).1.1
      exact hM.isModel_blowup (ih (by omega)) ⟨ts.1, ts.2.1, ts.2.2.1⟩
  obtain ⟨JJ, hJJq, hJJe⟩ := hmod (r₀ * M' + 1) le_rfl
  refine ⟨JJ, hJJq, fun x hx => (hwL _ le_rfl).2.1 x (hJJe ▸ hx), ?_⟩
  intro P hP hg P' hres hP'Z hT
  rw [← hJJe]
  intro x hx hxc
  have hP'L : P' ∈ boundaryPoints Hp.F (Vs (r₀ * M' + 1)) := mem_boundaryPoints_of_isCenter hP'Z hx hxc
  obtain ⟨R0, hR0, hd0⟩ := exists_dominates_of_normalizedBlowup_chain hchain (r₀ * M' + 1) 0 (by omega) x (by rw [Nat.zero_add]; exact hx)
  have hP'0 : P' ∈ boundaryPoints Hp.F V₀ := by
    rw [← hVs0]
    exact mem_boundaryPoints_of_isCenter hP'Z hR0 (isCenter_of_dominates hxc hd0)
  have hg0 : IdealNormGrowsLinearlyOnBalls (frameBoundaryIdeal H.F) H.F.X (pullback H.F.X If) P (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm H.F.X H.F.π P ^ M') :=
    idealNormGrowsLinearlyOnBalls_congr (fun R hR => (hI.pull_self H.F.var hIf hR).symm) hg
  have hsnc0 : ∀ R ∈ normalizedBlowup (radiusTorsor H.F H.F.X r₀ Tp) mm, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal Hp.F) R := by
    rw [← hV0]; exact hw0.2.1
  have hgV := hO1a H.K Hp.K j H.F Hp.F O Vp hprem hAC H.F.X Tp r₀ If mm P P' _ hDom hprin hr0 htors hmI hmInv
    hmMono hsnc0 hIf hP hres (hV0 ▸ hP'0) hT hg0
  rw [← hV0] at hgV
  have hPRe : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Hp.F.X Hp.F.π P' = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm H.F.X H.F.π P :=
    hPR H.K Hp.K j H.F Hp.F Tp r₀ O Vp P P' hprem htors hprin hr0 hres hP hP'Z
  have hgV' : IdealNormGrowsLinearlyOnBalls (frameBoundaryIdeal Hp.F) (Vs 0) (pullback Hp.F.X (pullToExtension H.F.X If)) P' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Hp.F.X Hp.F.π P' ^ M') := by
    rw [hVs0, hPRe]
    refine idealNormGrowsLinearlyOnBalls_congr (fun R hR => ?_) hgV
    obtain ⟨A, -, hRA, -⟩ := hV0o.2 R hR
    exact (hI2pull R (hB.spec_iff.1 hRA).1 (hV0over R hR)).symm
  have htow' : ∀ i < r₀ * M' + 1, IsTowerLevel (Vp := Vp) (t := t) Hp.F (fun _ _ => False) (Vs i) (Vs (i + 1))
      (pullback (Vs 0) (principalIdeal Tp)) (pullback Hp.F.X (idealAdd (pullToExtension H.F.X If) (idealPow Hp.F.π (2 * M' + 2)))) (Is i) (Js i)
      (Ds i) := by
    intro i hi
    have hs := (htow i hi).1
    rw [hVs0]
    refine isTowerLevel_congr Hp.F _ (fun R hR => ?_) hs
    obtain ⟨R', hR', hd⟩ := exists_dominates_of_normalizedBlowup_chain hchain i 0 (by omega) R (by rw [Nat.zero_add]; exact hR)
    rw [hVs0] at hR'
    obtain ⟨W, -, hWo⟩ := (hwL i (by omega)).1
    obtain ⟨A, -, hRA, -⟩ := hWo.2 R hR
    exact hI.pull_pull Hp.F.var hV0var hV0over (hB.spec_iff.1 hRA).1 ⟨R', hR', hd⟩
  have hML : r₀ * M' + (r₀ * M' + 1) < r₀ * (2 * M' + 2) := by
    have e' : r₀ * (2 * M' + 2) = 2 * (r₀ * M') + 2 * r₀ := by ring
    omega
  have hO := hO1 Hp.K j Hp.F O Vp hprem hAC hBoundedSeminormsPullback hCy (equivarianceIsPreserved_true Hp.F _) Vs Is Js Ds (principalIdeal Tp)
    (pullToExtension H.F.X If) r₀ (2 * M' + 2) M' (r₀ * M' + 1) (by rw [hVs0]; exact hw0) hI2 hI2i hI2p le_rfl hML htow'
    P' hP'L (fun i hi R hR _ => (htow i hi).2.2.1 R hR) hgV'
  exact hO x hx hxc

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
