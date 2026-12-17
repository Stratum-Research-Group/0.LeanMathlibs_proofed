import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltPartnersOfGeometricCenters
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AwayUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsZariskiLocallyProduct HasGenericFibers HomogeneousClosureOfNormBounds boundaryTube IsSurjectiveOnLocalRings)

universe u

namespace ExistsDescentOfBallConstTiltIdeal

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ : Type u} [CommRing Λ] {m : ℕ} {t : Fin m → Λ} {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem untiltIdealNorm_eq_of_isCenter_of_seminorm_eq (hPt : ValuativePointProperties Λ) {W : PointSpace Λ K} (hW : IsNormalVariety W) {J : IdealSheaf Λ K} (hJ : IsCoherentIdeal W J)
    {P P' : UntiltPoint Vp Λ K t} {R : Subalgebra Λ K} (hR : R ∈ W) (hc' : IsCenter P' R) (hle : R ≤ P.R)
    (hv : ∀ f ∈ R, P.seminorm f = P'.seminorm f) : untiltIdealNorm W J P = untiltIdealNorm W J P' := by
  have hc : IsCenter P R := ⟨hle, fun f hf => by rw [hv f hf]; exact hc'.2 f hf⟩
  obtain ⟨wP, hwP⟩ := untiltPointHasSeminorm Λ t K p O Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P
  obtain ⟨wP', hwP'⟩ := untiltPointHasSeminorm Λ t K p O Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P'
  have u1 : ∀ R₂ ∈ W, IsCenter P R₂ → R₂ = R := fun R₂ h2 hc2 =>
    hPt.cen_uniq hW h2 hR ((isCenter_iff_center_of_liesOver hwP R₂).1 hc2) ((isCenter_iff_center_of_liesOver hwP R).1 hc)
  have u2 : ∀ R₂ ∈ W, IsCenter P' R₂ → R₂ = R := fun R₂ h2 hc2 =>
    hPt.cen_uniq hW h2 hR ((isCenter_iff_center_of_liesOver hwP' R₂).1 hc2) ((isCenter_iff_center_of_liesOver hwP' R).1 hc')
  unfold untiltIdealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R₂, h2, hc2, f, hf, rfl⟩
    obtain rfl := u1 R₂ h2 hc2
    exact ⟨R₂, h2, hc', f, hf, hv f (apply_subset_of_isCoherentIdeal hW hJ h2 hf)⟩
  · rintro ⟨R₂, h2, hc2, f, hf, rfl⟩
    obtain rfl := u2 R₂ h2 hc2
    exact ⟨R₂, h2, hc, f, hf, (hv f (apply_subset_of_isCoherentIdeal hW hJ h2 hf)).symm⟩

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ}
  {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
  {jj : ℕ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K kb Kb t jj)

theorem exists_liesOver_mem_boundaryTube_idealNorm_eq (hB : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hPt : ValuativePointProperties Λ) {D : DoubleChart p Λ K kb Kb}
    (hD : D ∈ T.ch) {P : UntiltPoint V Λ K t} {jl : D.S →+* WittVector p O} (h : D.IsChartLift V P jl) {J : IdealSheaf Λ K}
    (hJ : IsCoherentIdeal T.F.X J) :
    ∃ (P' : UntiltPoint V Λ K t) (w : LocalSeminorm Λ K), D.IsChartLift V P' jl ∧ P'.LiesOver w ∧ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F T.F.X ∧
      untiltIdealNorm T.F.X J P = idealNorm T.F.X J w := by
  obtain ⟨P', w, h', hPw, hwt⟩ := NormFunctionTransfer.exists_mem_boundaryTube_of_isChartLift V T hB hVa hI hPt hD h
  obtain ⟨-, hDX, -⟩ := T.chR D hD
  obtain ⟨hwX, hπ, R, ⟨hRD, hb⟩, hcR⟩ := hwt
  refine ⟨P', w, h', hPw, ⟨hwX, hπ, R, ⟨hDX hRD, hb⟩, hcR⟩, ?_⟩
  rw [← untiltIdealNorm_eq_idealNorm_of_liesOver hPw]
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
  refine untiltIdealNorm_eq_of_isCenter_of_seminorm_eq hPt T.F.var hJ (hDX ⟨q, hq, rfl⟩) hc' hle (fun f hf => ?_)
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
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

def HomogeneousComponentNormLe (eqv : PointSpace Λ KV → Prop) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) : Prop :=
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om →
  ∀ Ib : IdealSheaf kb yy.tiltData.Kb, IsCoherentIdeal yy.tiltData.T.Fb.X Ib → yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Ib →
    IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
  ∀ (J : IdealSheaf Λ yy.tiltData.Kh) (d : ℕ), 0 < d → IsCoherentIdeal yy.tiltData.T.F.X J → IsCosupportedIn yy.tiltData.T.F.X J (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) →
    (∀ (P : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (w : LocalSeminorm Λ yy.tiltData.Kh) (wb : LocalSeminorm kb yy.tiltData.Kb),
      yy.tiltData.T.Corresponds P τ → P.LiesOver w → τ.LiesOver wb → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.F yy.tiltData.T.F.X →
      idealNorm yy.tiltData.T.F.X J w = idealNorm yy.tiltData.T.Fb.X Ib wb ^ d) →
    ∀ (Ach : Subalgebra Λ yy.tiltData.Kh) (L : Finset (Fin (j + yy.tiltData.r) → ℤ)) (fl : (Fin (j + yy.tiltData.r) → ℤ) → yy.tiltData.Kh)
      (w : LocalSeminorm Λ yy.tiltData.Kh), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach → yy.tiltData.T.F.G.IsHomogeneous Ach → spec Ach ⊆ yy.tiltData.T.F.X →
      (∀ l ∈ L, fl l ∈ Ach ∧ fl l ∈ yy.tiltData.T.F.G.pc l) → (∀ R ∈ spec Ach, ∑ l ∈ L, fl l ∈ J R) →
      w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.F (spec Ach) → ∀ l ∈ L, w.v (fl l) ≤ idealNorm yy.tiltData.T.F.X J w

theorem existsHomogeneousIdealOfNormEqPow_of_homogeneousComponentNormLe {eqv : PointSpace Λ KV → Prop} (hIN : HomogeneousClosureOfNormBounds Λ) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    (hHom : HomogeneousComponentNormLe eqv yy) : ExistsHomogeneousIdealOfNormEqPow eqv yy := by
  intro hstd Ib hIi hIinv hIc J d hd hJi hJc hJ
  obtain ⟨⟨e₀, s₀, φ₀, hW⟩, hsc, -, hFp, hF1, -, hAC, ⟨hmod, -⟩, -⟩ := id hstd
  have : FaithfulSMul kb yy.tiltData.Kb :=
    (faithfulSMul_iff_algebraMap_injective kb yy.tiltData.Kb).2 (algebraMap kb yy.tiltData.Kb).injective
  have hB := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hW
  have hVa := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hW
  have hI := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hW
  have hPt := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hW
  have hIcl := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureProperties Λ hW
  have hinv := hIN yy.tiltData.Kh (j + yy.tiltData.r) yy.tiltData.T.F yy.tiltData.T.F.X J (isOpenSubspace_self yy.tiltData.T.F.var) yy.tiltData.T.F.inv hJi hJc
    (hHom hstd Ib hIi hIinv hIc J d hd hJi hJc hJ)
  have hJ'i : IsCoherentIdeal yy.tiltData.T.F.X (integralClosureIdeal J) := hIcl.idl hJi
  refine ⟨integralClosureIdeal J, hJ'i, hinv, ?_, ?_⟩
  · intro R hR f hf
    obtain ⟨hfR, n, hn⟩ := hJc R hR hf
    refine ⟨hfR, n, Submodule.span_mono ?_ hn⟩
    intro g hg
    exact (hIcl.span (R := R) (I := J R)).2.2.1 (Submodule.subset_span hg)
  · intro P τ wb hC hwb
    obtain ⟨D, hD, jl, τc, hjl, hτc, hcorr⟩ := hC
    obtain ⟨P', w, hjl', hPw, hwt, he⟩ := exists_liesOver_mem_boundaryTube_idealNorm_eq yy.tiltData.T.toSelf hB hVa hI hPt hD hjl hJ'i
    have hC' : yy.tiltData.T.Corresponds P' τ := ⟨D, hD, jl, τc, hjl', hτc, hcorr⟩
    obtain ⟨-, -, R, ⟨hR, -⟩, hcR⟩ := id hwt
    rw [he, (hPt.norm_ops yy.tiltData.T.F.var hJi hJi ⟨R, hR, hcR⟩).2.2.2.1]
    exact hJ P' τ w wb hC' hPw hwb hwt

end

end ExistsDescentOfBallConstTiltIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
