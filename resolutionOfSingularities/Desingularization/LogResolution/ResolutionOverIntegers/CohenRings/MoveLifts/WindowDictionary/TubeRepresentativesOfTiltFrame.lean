import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryPointsOverTube
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsZariskiLocallyProduct HasGenericFibers HomogeneousClosureOfNormBounds boundaryTube IsSurjectiveOnLocalRings)

universe u

namespace ExistsDescentOfBallConstTiltIdeal

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
  {Λ : Type u} [CommRing Λ] {m : ℕ} {t : Fin m → Λ} {K K' : Type u} [Field K] [Algebra Λ K] [Field K']
  [Algebra Λ K']

theorem seminorm_eq_of_isRestriction {ι : K →ₐ[Λ] K'} {P' : UntiltPoint V Λ K' t} {P : UntiltPoint V Λ K t} (h : UntiltPointRestriction.IsRestriction ι P' P) (x : K) :
    P.seminorm x = P'.seminorm (ι x) := by
  obtain ⟨h, hR, hη⟩ := h
  unfold UntiltPoint.seminorm
  by_cases hx : x ∈ P.R
  · have hx' : ι x ∈ P'.R := by rw [hR] at hx; exact (Subalgebra.mem_comap _ _ _).1 hx
    rw [dif_pos hx, dif_pos hx', hη x hx hx', NormDescentAlongLocallyProductMap.untiltFieldNorm_cast h.symm]
  · have hx' : ι x ∉ P'.R := fun h' => hx (by rw [hR]; exact (Subalgebra.mem_comap _ _ _).2 h')
    rw [dif_neg hx, dif_neg hx']

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ}
  {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
  {jj : ℕ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K kb Kb t jj)

theorem exists_isChartLift_liesOver_boundaryTube_seminorm_eq (hB : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hPt : ValuativePointProperties Λ) {D : DoubleChart p Λ K kb Kb}
    (hD : D ∈ T.ch) {P : UntiltPoint V Λ K t} {jl : D.S →+* WittVector p O} (h : D.IsChartLift V P jl) :
    ∃ (P' : UntiltPoint V Λ K t) (w : LocalSeminorm Λ K) (R : Subalgebra Λ K), D.IsChartLift V P' jl ∧ P'.LiesOver w ∧
      w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F T.F.X ∧ w.IsCentredAt R ∧ R ∈ T.F.X ∧ R ≤ P.R ∧ ∀ f ∈ R, P.seminorm f = P'.seminorm f := by
  obtain ⟨P', w, h', hPw, hwt⟩ := NormFunctionTransfer.exists_mem_boundaryTube_of_isChartLift V T hB hVa hI hPt hD h
  obtain ⟨-, hDX, -⟩ := T.chR D hD
  obtain ⟨hwX, hπ, R, ⟨hRD, hb⟩, hcR⟩ := hwt
  have hc' : IsCenter P' R := (isCenter_iff_center_of_liesOver hPw R).2 hcR
  obtain ⟨wP, hwP⟩ := untiltPointHasSeminorm Λ t K p O V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P
  have hDv : ∀ x : D.R, P.seminorm (x : K) = P'.seminorm (x : K) := by
    intro x
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι x)
    rw [NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift V D P jl h x s hs, NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift V D P' jl h' x s hs]
  obtain ⟨hsubP, -⟩ := h
  obtain ⟨q, hq, rfl⟩ := hRD
  have hunit : ∀ b : D.R, b ∉ q → (b : K) ∈ P.R ∧ (b : K) ≠ 0 ∧ (b : K)⁻¹ ∈ P.R ∧ wP.v (b : K) = 1 ∧
      w.v (b : K) = 1 := by
    intro b hbq
    have hw1 : w.v (b : K) = 1 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct.toFun_eq_one_of_isUnitIn hcR (NormalizedBlowupLocalization.isUnitIn_localizationAt hbq)
    have hP1 : wP.v (b : K) = 1 := by rw [hwP.2, hDv b, ← hPw.2, hw1]
    have hbP : (b : K) ∈ P.R := hsubP b
    have hU : IsUnitIn P.R (b : K) := by
      by_contra hU
      have h0 := (P.ker ⟨b, hbP⟩).2 hU
      have : wP.v (b : K) = 0 := by
        rw [hwP.2]; unfold UntiltPoint.seminorm; rw [dif_pos hbP, h0]
        exact_mod_cast ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P.ξ P.dist).2.2.2.2.1 0).2 rfl
      rw [hP1] at this; exact one_ne_zero this
    exact ⟨hbP, hU.2.1, hU.2.2, hP1, hw1⟩
  have hle : localizationAt D.R q ≤ P.R := by
    intro x hx
    obtain ⟨a, b, hbq, rfl⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff hq).1 hx
    obtain ⟨-, -, hbi, -, -⟩ := hunit b hbq
    rw [div_eq_mul_inv]
    exact P.R.mul_mem (hsubP a) hbi
  refine ⟨P', w, localizationAt D.R q, h', hPw, ⟨hwX, hπ, localizationAt D.R q, ⟨hDX ⟨q, hq, rfl⟩, hb⟩, hcR⟩, hcR,
    hDX ⟨q, hq, rfl⟩, hle, fun f hf => ?_⟩
  obtain ⟨a, b, hbq, rfl⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff hq).1 hf
  obtain ⟨hbP, hb0, -, hP1, hw1⟩ := hunit b hbq
  have hfP : (a : K) / b ∈ P.R := hle hf
  have hfw : (a : K) / b ∈ w.R := hcR.1 hf
  have e1 : wP.v (a : K) = wP.v ((a : K) / b) := by
    have := wP.mul _ (hwP.1 ▸ hfP) _ (hwP.1 ▸ hbP)
    rw [div_mul_cancel₀ _ hb0, hP1, mul_one] at this
    exact this
  have e2 : w.v (a : K) = w.v ((a : K) / b) := by
    have := w.mul _ hfw _ (hcR.1 (le_localizationAt _ _ b.2))
    rw [div_mul_cancel₀ _ hb0, hw1, mul_one] at this
    exact this
  rw [← hwP.2, ← hPw.2, ← e1, ← e2, hwP.2, hPw.2, hDv a]

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ} {red : Λ →+* kb}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}

theorem exists_boundaryTube_untiltIdealNorm_eq {F FV : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV} (TD : TiltProductData Vp Λ kb red KV t j FV)
    (hX : FV.X = V) (hπ : FV.π = pullback F.X F.π) (hmod : ∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W)
    (hB : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hPt : ValuativePointProperties Λ) :
    ∀ (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ TD.Kh t) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb TD.Kb) (J₀ : IdealSheaf Λ KV) (J' : IdealSheaf Λ TD.Kh),
      IsCoherentIdeal V J₀ → IsCoherentIdeal TD.T.F.X J' → UntiltPointRestriction.IsRestriction TD.ι P' P → TD.T.Corresponds P' τ →
      ∃ (P₀ : UntiltPoint Vp Λ KV t) (P₀' : UntiltPoint Vp Λ TD.Kh t) (w : LocalSeminorm Λ KV) (w' : LocalSeminorm Λ TD.Kh), IsImageUntiltPoint P₀ P₀' ∧
        P₀.LiesOver w ∧ P₀'.LiesOver w' ∧ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube FV V ∧ w' ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube TD.T.F TD.T.F.X ∧
        untiltIdealNorm V J₀ P₀ = untiltIdealNorm V J₀ P ∧ untiltIdealNorm TD.T.F.X J' P₀' = untiltIdealNorm TD.T.F.X J' P' := by
  intro P P' τ J₀ J' hJ₀ hJ' hR hC
  have : FaithfulSMul kb TD.Kb :=
    (faithfulSMul_iff_algebraMap_injective kb TD.Kb).2 (algebraMap kb TD.Kb).injective
  obtain ⟨c1, -⟩ := TD.clauses
  obtain ⟨D, hD, jl, -, hjl, -, -⟩ := hC
  obtain ⟨P₀', w', R'', -, hPw', hwt', hcR'', hR''X, hle'', hv''⟩ :=
    exists_isChartLift_liesOver_boundaryTube_seminorm_eq TD.T.toSelf hB hVa hI hPt hD hjl
  set P₀ : UntiltPoint Vp Λ KV t := NormDescentAlongLocallyProductMap.restrictToBase (K := KV) P₀' with hP₀
  have hq : IsImageUntiltPoint P₀ P₀' := NormDescentAlongLocallyProductMap.isImageUntiltPoint_restrictToBase P₀'
  obtain ⟨w, hw⟩ := untiltPointHasSeminorm Λ t KV p O Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P₀
  obtain ⟨hpts, hPV, R', R₀, hcR', hR'X, hR₀V, hR₀Z, hcU, hιR₀⟩ :=
    mem_boundaryPoints_and_isCenter_of_liesOver_boundaryTube TD hX hπ hmod hB hVa hI hPt P₀ P₀' w' hq hPw' hwt'
  have e : R' = R'' := hPt.cen_uniq TD.T.F.var hR'X hR''X hcR' hcR''
  subst e
  obtain ⟨⟨hPX, h1P, -, -⟩, -⟩ := hpts
  have hwt : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube FV V := by
    refine ⟨by rw [hw.1, hX]; exact hPV, ?_, R₀, ⟨hR₀V, hR₀Z⟩, (isCenter_iff_center_of_liesOver hw R₀).1 hcU⟩
    rw [hπ, hw.1]
    exact Submodule.subset_span ⟨P₀.R, hPX, ⟨le_rfl, le_rfl⟩, h1P⟩
  have hvals : ∀ f ∈ R₀, P.seminorm f = P₀.seminorm f := by
    intro f hf
    rw [seminorm_eq_of_isRestriction hR f, ← NormDescentAlongLocallyProductMap.seminorm_algebraMap_of_isImageUntiltPoint hq f, c1]
    exact hv'' _ (hιR₀ f hf)
  have hle0 : R₀ ≤ P.R := by
    intro f hf
    obtain ⟨-, hRc, -⟩ := hR
    rw [hRc]
    exact (Subalgebra.mem_comap _ _ _).2 (hle'' (hιR₀ f hf))
  have hVvar : IsNormalVariety V := by rw [← hX]; exact FV.var
  have eV : untiltIdealNorm V J₀ P = untiltIdealNorm V J₀ P₀ := untiltIdealNorm_eq_of_isCenter_of_seminorm_eq hPt hVvar hJ₀ hR₀V hcU hle0 hvals
  have hcU'' : IsCenter P₀' R' := (isCenter_iff_center_of_liesOver hPw' R').2 hcR'
  have eX : untiltIdealNorm TD.T.F.X J' P' = untiltIdealNorm TD.T.F.X J' P₀' :=
    untiltIdealNorm_eq_of_isCenter_of_seminorm_eq hPt TD.T.F.var hJ' hR''X hcU'' hle'' hv''
  exact ⟨P₀, P₀', w, w', hq, hw, hPw', hwt, hwt', eV.symm, eX.symm⟩

variable {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem restrictTubePointMemBoundaryPoints_tiltFrame (eqv : PointSpace Λ KV → Prop) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) : RestrictTubePointMemBoundaryPoints eqv yy := by
  intro hstd
  obtain ⟨⟨e₀, s₀, φ₀, hW⟩, hsc, -, hFp, hF1, -, hAC, ⟨hmod, -⟩, -⟩ := id hstd
  have hB := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hW
  have hVa := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hW
  have hI := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hW
  have hPt := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hW
  exact mem_boundaryPoints_of_liesOver_boundaryTube yy.tiltData yy.FV_X yy.FV_π hmod hB hVa hI hPt

theorem existsTubeRepresentatives_tiltFrame (eqv : PointSpace Λ KV → Prop) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) : ExistsTubeRepresentatives eqv yy := by
  intro hstd P P' τ J₀ J' hJ₀ hJ' _ hR hC
  obtain ⟨⟨e₀, s₀, φ₀, hW⟩, hsc, -, hFp, hF1, -, hAC, ⟨hmod, -⟩, -⟩ := id hstd
  have hB := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hW
  have hVa := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hW
  have hI := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hW
  have hPt := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hW
  exact exists_boundaryTube_untiltIdealNorm_eq yy.tiltData yy.FV_X yy.FV_π hmod hB hVa hI hPt P P' τ J₀ J' hJ₀ hJ' hR hC

end

end ExistsDescentOfBallConstTiltIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
