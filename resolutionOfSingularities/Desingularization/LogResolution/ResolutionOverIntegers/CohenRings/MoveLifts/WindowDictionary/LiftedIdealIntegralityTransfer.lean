import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CenterAndTransferConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CenterOfLyingOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ShadowPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.NormalizedBlowupIdealPow
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryTube
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Dominates R₁ R₂) (h₂ : Dominates R₂ R₃) : Dominates R₁ R₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem spanIn_mono {R R' : Subalgebra k K} (hle : R ≤ R') {S S' : Set K} (hS : S ⊆ S') :
    spanIn R S ⊆ spanIn R' S' := by
  intro x hx
  simp only [spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (hS hy)
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    have : a • y = (⟨(a : K), hle a.2⟩ : R') • y := rfl
    rw [this]; exact Submodule.smul_mem _ _ hy

theorem mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (h : x ∈ S) : x ∈ spanIn R S :=
  Submodule.subset_span h

theorem spanIn_subset_of_submodule {R : Subalgebra k K} {S T : Set K} (hT : ∃ N : Submodule R K, (N : Set K) = T)
    (h : S ⊆ T) : spanIn R S ⊆ T := by
  obtain ⟨N, rfl⟩ := hT
  exact Submodule.span_le.2 h

theorem pullback_eq_spanIn_of_dominates {W : PointSpace k K} {π : IdealSheaf k K} {m : K} (hpi : ∀ R ∈ W, pullback W π R = spanIn R {m})
    {R : Subalgebra k K} {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ W) (hd : Dominates R R₁) :
    pullback W π R = spanIn R {m} := by
  apply Set.Subset.antisymm
  · refine spanIn_subset_of_submodule ⟨Submodule.span R {m}, rfl⟩ ?_
    rintro f ⟨R₂, hR₂, hd₂, hf⟩
    have : f ∈ pullback W π R₂ := mem_spanIn_of_mem ⟨R₂, hR₂, dominates_refl R₂, hf⟩
    rw [hpi R₂ hR₂] at this
    exact spanIn_mono hd₂.1 subset_rfl this
  · refine spanIn_subset_of_submodule ⟨Submodule.span R {f | ∃ R₂ ∈ W, Dominates R R₂ ∧ f ∈ π R₂}, rfl⟩ ?_
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    have hm : m ∈ pullback W π R₁ := by rw [hpi R₁ hR₁]; exact mem_spanIn_of_mem rfl
    refine spanIn_mono (S := {f | ∃ R₂ ∈ W, Dominates R₁ R₂ ∧ f ∈ π R₂})
      (S' := {f | ∃ R₂ ∈ W, Dominates R R₂ ∧ f ∈ π R₂}) hd.1 ?_ hm
    rintro f ⟨R₂, hR₂, hd₂, hf⟩
    exact ⟨R₂, hR₂, dominates_trans hd hd₂, hf⟩

theorem exists_dominates_of_mem_normalizedBlowup {W : PointSpace k K} {L : IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ normalizedBlowup W L) :
    ∃ R₁ ∈ W, Dominates R R₁ := by
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R₁, hR₁, hd⟩
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

theorem isCenteredAt_of_isCenter {k K : Type u} [CommRing k] [Field K] [Algebra k K] {m : ℕ} {t : Fin m → k}
    {P : UntiltPoint Vp k K t} {w : LocalSeminorm k K} {R : Subalgebra k K} (hw : P.LiesOver w) (hc : IsCenter P R) : w.IsCentredAt R := by
  refine ⟨?_, fun f hf => ?_⟩
  · rw [hw.1]; exact hc.1
  · rw [hw.2 f]; exact hc.2 f hf

theorem isCenteredAt_of_hasCenter {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb]
    {τ : TiltPoint Vp kb Kb} {w : LocalSeminorm kb Kb} {R : Subalgebra kb Kb} (hw : τ.LiesOver w) (hc : TiltSncPrincipalIffOfMoveRefinement.IsTiltCenter τ R) :
    w.IsCentredAt R := by
  refine ⟨?_, fun f hf => ?_⟩
  · rw [hw.1]; exact hc.1
  · rw [hw.2 f]; exact hc.2 f hf

theorem isCoherentTiltPair_tiltPair {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {K : Type u} [Field K] [Algebra Λ K]
    {m : ℕ} {t : Fin m → Λ} {jj : ℕ} {F : EquivariantBoundaryVariety Λ K jj} (TD : TiltProductData Vp Λ kb red K t jj F) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.IsCoherentTiltPair TD.T := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2⟩ :=
    TD.clauses
  exact ⟨h1, h2⟩

theorem pullback_boundaryIdeal_eq_spanIn_prod_pow {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {K : Type u} [Field K] [Algebra Λ K]
    {m : ℕ} {t : Fin m → Λ} {jj : ℕ} {F : EquivariantBoundaryVariety Λ K jj} (TD : TiltProductData Vp Λ kb red K t jj F) :
    ∀ R ∈ TD.T.F.X, pullback TD.T.F.X TD.T.F.π R = spanIn R {∏ i, ((TD.XA i : TD.AA) : TD.Kh) ^ TD.α i} :=
  TD.clauses.2.2.2.2.2.2.1
end

theorem liftSncPrincipalIffTiltSncPrincipal_of_existsCenters (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
    (hTR : TransferEveryBase p Λ kb) (hPr : HasPrincipalIffAtCorrespondingCentersForAllBases p Λ kb) (hCen : HasCentersOfLiftedAndTiltIdeals p Λ kb) : TiltIdealCorrespondence.LiftSncPrincipalIffTiltSncPrincipal p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I J hI hJ D₁ D₂ Ib Jb hD₁ hD₂ hM₁ hP₁ hInv₁
    hM₂ hP₂ hInv₂ P P₀ τ hPz h1 h3 hk hpts
  obtain ⟨⟨R₀, hR₀n, hR₀c⟩, hCall, ⟨Rb₀, hRb₀n, hRb₀c⟩, ⟨w, hw⟩⟩ :=
    hCen O Vp red t KV F eqv V Tv r₀ om hstd yy I J hI hJ D₁ D₂ Ib Jb hD₁ hD₂ hM₁ hP₁ hInv₁
      hM₂ hP₂ hInv₂ P P₀ τ hPz h1 h3 hk hpts
  obtain ⟨⟨e, s, φ, hB⟩, -, -, -, hSF, -, hAC, -⟩ := hstd
  have : FaithfulSMul kb yy.tiltData.Kb :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap kb yy.tiltData.Kb).injective
  obtain ⟨wb, hwb⟩ := hk
  have hcoh := isCoherentTiltPair_tiltPair yy.tiltData
  have hpi := pullback_boundaryIdeal_eq_spanIn_prod_pow yy.tiltData
  have key : ∀ R ∈ normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I), IsCenter P₀ R → ∀ Rb ∈ normalizedBlowup yy.tiltData.T.Fb.X Ib,
      TiltSncPrincipalIffOfMoveRefinement.IsTiltCenter τ Rb →
      (IsSncAt (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) R ↔ IsSncAt (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) Rb) ∧
      (IsSncAt (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) R → IsSncAt (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) Rb →
        (IsPrincipalAt (pullback yy.tiltData.T.F.X (liftIdeal yy J)) R ↔ IsPrincipalAt (pullback yy.tiltData.T.Fb.X Jb) Rb)) := by
    intro R hR hc Rb hRb hcb
    obtain ⟨hRD, hZ⟩ := hCall R hR hc
    have hUC : IsCenterOfUntiltPointIn (normalizedBlowup yy.tiltData.T.F.X (idealPow (liftIdeal yy I) D₁)) P₀ R := ⟨hRD, w, hw, isCenteredAt_of_isCenter hw hc⟩
    have hTC : IsCenterOfTiltPointIn (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ Rb := ⟨hRb, wb, hwb, isCenteredAt_of_hasCenter hwb hcb⟩
    refine ⟨hTR O Vp red s t φ hB hAC hSF yy.tiltData.Kh yy.tiltData.Kb (j + yy.tiltData.r) yy.tiltData.T yy.tiltData.T.F.X yy.tiltData.T.Fb.X
      (idealPow (liftIdeal yy I) D₁) Ib hcoh hM₁ hP₁ P₀ τ R Rb h3 hUC hTC hZ, fun hs hsb => ?_⟩
    exact hPr O Vp red s t φ hB hAC hSF yy.tiltData.Kh yy.tiltData.Kb (j + yy.tiltData.r) yy.tiltData.T yy.tiltData.T.F.X yy.tiltData.T.Fb.X
      (idealPow (liftIdeal yy I) D₁) Ib (liftIdeal yy J) Jb D₂ hcoh hM₁ hP₁ hD₂ hM₂ hP₂ hInv₂ P₀ τ R Rb h3 hUC hTC hZ hs hsb
  have hπ : ∀ R ∈ normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I), ∃ g, pullback yy.tiltData.T.F.X yy.tiltData.T.F.π R = spanIn R {g} := by
    intro R hR
    obtain ⟨R₁, hR₁, hd⟩ := exists_dominates_of_mem_normalizedBlowup hR
    exact ⟨_, pullback_eq_spanIn_of_dominates hpi hR₁ hd⟩
  constructor
  · intro H
    obtain ⟨⟨hs, -⟩, hpr⟩ := H R₀ hR₀n hR₀c
    obtain ⟨hTRk, hPrk⟩ := key R₀ hR₀n hR₀c Rb₀ hRb₀n hRb₀c
    have hsb := hTRk.1 hs
    exact ⟨Rb₀, hRb₀n, hRb₀c, hsb, (hPrk hs hsb).1 hpr⟩
  · rintro ⟨Rb, hRb, hcb, hsb, hprb⟩ R hR hc
    obtain ⟨hTRk, hPrk⟩ := key R hR hc Rb hRb hcb
    have hs := hTRk.2 hsb
    exact ⟨⟨hs, hπ R hR⟩, (hPrk hs hsb).2 hprb⟩

theorem liftConstOnDiscIffTiltNormConst_of_liftedIdealIsIntegral (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
    (hT5 : UnitBallTransferEveryBase p Λ kb) (hTR : TransferEveryBase p Λ kb) (hCen : HasCentersOfLiftedAndTiltIdeals p Λ kb) (hCentersInNormBlowups : HasCentersInNormalizedBlowups p Λ kb)
    (hNL : HasSncPrincipalIffAtLiftCenters p Λ kb) (hLiftedIdealIsIntegral : LiftedIdealIsIntegral p Λ kb) : TiltIdealCorrespondence.LiftConstOnDiscIffTiltNormConst p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I J hI hJ D₁ D₂ Ib Jb hD₁ hD₂ hM₁ hP₁ hInv₁
    hM₂ hP₂ hInv₂ P P₀ τ hPz h1 h3 hk hpts hsnc
  obtain ⟨⟨R₀, hR₀n, hR₀c⟩, hCall, ⟨Rb₀, hRb₀n, hRb₀c⟩, ⟨w₀, hw₀⟩⟩ :=
    hCen O Vp red t KV F eqv V Tv r₀ om hstd yy I J hI hJ D₁ D₂ Ib Jb hD₁ hD₂ hM₁ hP₁ hInv₁
      hM₂ hP₂ hInv₂ P P₀ τ hPz h1 h3 hk hpts
  have hstd' := hstd
  obtain ⟨⟨e, s, φ, hB⟩, -, -, -, hSF, -, hAC, -⟩ := hstd'
  have : FaithfulSMul kb yy.tiltData.Kb :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap kb yy.tiltData.Kb).injective
  obtain ⟨wb, hwb⟩ := hk
  have hcoh := isCoherentTiltPair_tiltPair yy.tiltData
  obtain ⟨⟨R, hRn, hRc⟩, -⟩ := hCentersInNormBlowups O Vp red t KV F eqv V Tv r₀ om hstd yy I hI P P₀ hPz h1 ⟨τ, h3⟩ hpts
  have hSncP := ((hNL O Vp red t KV F eqv V Tv r₀ om hstd yy I J hI hJ P P₀ hPz h1 ⟨τ, h3⟩ hpts
    R hRn hRc R₀ hR₀n hR₀c).1).1 (hsnc R hRn hRc)
  obtain ⟨hR₀D, hZ⟩ := hCall R₀ hR₀n hR₀c
  have hUC : IsCenterOfUntiltPointIn (normalizedBlowup yy.tiltData.T.F.X (idealPow (liftIdeal yy I) D₁)) P₀ R₀ :=
    ⟨hR₀D, w₀, hw₀, isCenteredAt_of_isCenter hw₀ hR₀c⟩
  have hTC : IsCenterOfTiltPointIn (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ Rb₀ := ⟨hRb₀n, wb, hwb, isCenteredAt_of_hasCenter hwb hRb₀c⟩
  refine ⟨⟨Rb₀, hTC, (hTR O Vp red s t φ hB hAC hSF yy.tiltData.Kh yy.tiltData.Kb (j + yy.tiltData.r) yy.tiltData.T yy.tiltData.T.F.X
      yy.tiltData.T.Fb.X (idealPow (liftIdeal yy I) D₁) Ib hcoh hM₁ hP₁ P₀ τ R₀ Rb₀ h3 hUC hTC hZ).1 hSncP.1⟩, ?_⟩
  have hset := hT5 O Vp red s t φ hB hAC hSF yy.tiltData.Kh yy.tiltData.Kb (j + yy.tiltData.r) yy.tiltData.T yy.tiltData.T.F.X yy.tiltData.T.Fb.X
      (idealPow (liftIdeal yy I) D₁) (idealPow (liftIdeal yy J) D₂) Ib Jb hcoh hM₁ hP₁ hM₂ P₀ τ R₀ h3 hUC hZ hSncP.1
  have hnbl : normalizedBlowup yy.tiltData.T.F.X (idealPow (liftIdeal yy I) D₁) = normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I) :=
    Set.Subset.antisymm (normalizedBlowup_pow_subset _ _ _ _ _ hD₁) (normalizedBlowup_subset_normalizedBlowup_idealPow _ _ _ _ _ hD₁)
  rw [hnbl] at hset
  have hpow : ∀ (Q : UntiltPoint Vp Λ yy.tiltData.Kh t) (w : LocalSeminorm Λ yy.tiltData.Kh), Q.LiesOver w →
      idealNorm yy.tiltData.T.F.X (idealPow (liftIdeal yy J) D₂) w = untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy J) Q ^ D₂ := by
    intro Q w hw
    rw [idealNorm_idealPow _ _ _ _ _ _ hD₂ (fun R hR _ => hLiftedIdealIsIntegral O Vp red t KV F eqv V Tv r₀ om hstd yy J hJ R hR),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.untiltIdealNorm_eq_idealNorm_of_liesOver hw]
  have hnn : ∀ Q : UntiltPoint Vp Λ yy.tiltData.Kh t, 0 ≤ untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy J) Q := by
    intro Q
    obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.exists_localSeminorm_eq Q
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.untiltIdealNorm_eq_idealNorm_of_liesOver hw]
    exact Real.sSup_nonneg (by rintro r ⟨R, -, -, f, -, rfl⟩; exact w.nonneg f)
  have htz : w₀ ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.F yy.tiltData.T.F.X := by
    obtain ⟨⟨hX, hπ1, ⟨Rc, hRc, hcc⟩, -⟩, hlt⟩ := hpts
    refine Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.mem_boundaryTube_of_mem_space _ ⟨⟨?_, ?_, Rc, hRc, isCenteredAt_of_isCenter hw₀ hcc⟩, ?_⟩
    · rw [hw₀.1]; exact hX
    · rw [hw₀.1]; exact hπ1
    · rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.untiltIdealNorm_eq_idealNorm_of_liesOver hw₀]; exact hlt
  have hval : ∀ w, τ.LiesOver w → idealNorm yy.tiltData.T.Fb.X Jb w = untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy J) P₀ ^ D₂ := by
    intro w hw
    rw [← hpow P₀ w₀ hw₀]
    exact (hM₂.2.2.2.2.2 P₀ τ w₀ w h3 hw₀ hw htz).symm
  constructor
  · intro hC τ' w wb' hU hw hwb'
    obtain ⟨Q, wQ, hQ, hwQ, he⟩ := (Set.ext_iff.1 hset (idealNorm yy.tiltData.T.Fb.X Jb wb')).2 ⟨τ', wb', hU, hwb', rfl⟩
    rw [he, hpow Q wQ hwQ, hC Q hQ, hval w hw]
  · intro hR Q hQ
    obtain ⟨wQ, hwQ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.exists_localSeminorm_eq Q
    obtain ⟨τ', wb', hU, hwb', he⟩ :=
      (Set.ext_iff.1 hset (idealNorm yy.tiltData.T.F.X (idealPow (liftIdeal yy J) D₂) wQ)).1 ⟨Q, wQ, hQ, hwQ, rfl⟩
    rw [hpow Q wQ hwQ, hR τ' wb wb' hU hwb hwb', hval wb hwb] at he
    exact (pow_left_inj₀ (hnn Q) (hnn P₀) (by omega)).1 he

namespace CoherentIdealSpan
theorem spanIn_subset_of_subset {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K}
    (h : S ⊆ (R : Set K)) : spanIn R S ⊆ (R : Set K) := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul r a _ ha =>
    rw [Subalgebra.smul_def]
    exact R.mul_mem r.2 ha

theorem subset_of_isCoherentIdeal {k K : Type u} [CommRing k] [Field K] [Algebra k K] {V W : PointSpace k K} {J : IdealSheaf k K}
    (hO : IsOpenSubspace V W) (hI : IsCoherentIdeal V J) : ∀ R ∈ V, J R ⊆ (R : Set K) := by
  intro R hR
  obtain ⟨A, hA, hRA, hAV⟩ := hO.2 R hR
  obtain ⟨S, _, hSA, _, hJ⟩ := hI A hA hAV
  obtain ⟨q, hq, rfl⟩ := hRA
  rw [hJ _ ⟨q, hq, rfl⟩]
  exact spanIn_subset_of_subset (fun x hx => Algebra.subset_adjoin (Or.inl (hSA hx)))
end CoherentIdealSpan

theorem liftedIdealIsIntegral (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] :
    LiftedIdealIsIntegral p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hY yy J hJ R _
  obtain ⟨W, _, hO⟩ := hY.2.2.2.2.2.2.2.1.1
  have hsub := CoherentIdealSpan.subset_of_isCoherentIdeal hO hJ.1
  apply CoherentIdealSpan.spanIn_subset_of_subset
  rintro _ ⟨g, hg, rfl⟩
  have hpull : pullback V J (R.comap yy.tiltData.ι) ⊆ ((R.comap yy.tiltData.ι : Subalgebra Λ KV) : Set KV) := by
    apply CoherentIdealSpan.spanIn_subset_of_subset
    rintro f ⟨R₂, hR₂, d, hf⟩
    exact d.1 (hsub R₂ hR₂ hf)
  exact hpull hg

theorem liftConstOnDiscIffTiltNormConst_of_existsCenters (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
    (hT5 : UnitBallTransferEveryBase p Λ kb) (hTR : TransferEveryBase p Λ kb) (hCen : HasCentersOfLiftedAndTiltIdeals p Λ kb) (hCentersInNormBlowups : HasCentersInNormalizedBlowups p Λ kb)
    (hNL : HasSncPrincipalIffAtLiftCenters p Λ kb) : TiltIdealCorrespondence.LiftConstOnDiscIffTiltNormConst p Λ kb :=
  liftConstOnDiscIffTiltNormConst_of_liftedIdealIsIntegral p Λ kb hT5 hTR hCen hCentersInNormBlowups hNL (liftedIdealIsIntegral p Λ kb)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters
