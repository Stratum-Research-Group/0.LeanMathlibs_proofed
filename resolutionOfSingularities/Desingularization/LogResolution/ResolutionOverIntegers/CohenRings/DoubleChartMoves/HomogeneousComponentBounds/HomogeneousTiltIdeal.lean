import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.TwistedLiftIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TeichmullerLiftOfUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPointOfTubePoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.SupOverOneUnitsOfValued
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.HomogeneousClosureOfNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LiftedIdealNormBallConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm
namespace IntegralClosureIdealNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ} {red : Λ →+* kb}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {eqv : PointSpace Λ KV → Prop}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om omD : UntiltPointRel Vp Λ KV t}

theorem exists_isCenter_of_isChartLift (hC : UntiltFieldIsValued Vp) {K Kb : Type u} [Field K] [Algebra Λ K] [Field Kb] [Algebra kb Kb]
    {D : DoubleChart p Λ K kb Kb} {Q : UntiltPoint Vp Λ K t} {jq : D.S →+* WittVector p O} (hlift : D.IsChartLift Vp Q jq) :
    ∃ R' ∈ spec D.R, IsCenter Q R' := by
  obtain ⟨hmem, -, -, -, hη⟩ := hlift
  have hbound : ∀ a ∈ D.R, a ∈ Q.R ∧ Q.seminorm a ≤ 1 := by
    intro a ha
    refine ⟨hmem ⟨a, ha⟩, ?_⟩
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨a, ha⟩)
    have e := hη ⟨a, ha⟩ s hs
    rw [HomogeneousIdealNorm.seminorm_eq_untiltFieldNorm_eval (hmem ⟨a, ha⟩), e]
    exact_mod_cast ((hC Q.ξ Q.dist).2.2.2.2.2.2 _).2 ⟨_, rfl⟩
  obtain ⟨R', hR', hc', -⟩ := LiftedIdealNormBounds.exists_mem_spec_isCenter_inv_mem hC Q D.R hbound
  exact ⟨R', hR', hc'⟩

set_option maxHeartbeats 800000 in
theorem exists_homogeneous_tilt_ideal_with_same_norm (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] : LiftedIdealNormBounds.ExistsHomogeneousTiltIdealWithSameNorm p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy J hI hJinv hJC d Jb hJb hJbC hmatch
  classical
  obtain ⟨⟨e₀, s₀, φ₀, hW⟩, -, ⟨hC, -⟩, -, hF1, -, hAC, -⟩ := id hstd
  have : FaithfulSMul kb yy.tiltData.Kb :=
    (faithfulSMul_iff_algebraMap_injective kb yy.tiltData.Kb).2 (algebraMap kb yy.tiltData.Kb).injective
  have : IsDomain O := ExistsTiltPointOfTubePoint.isDomain Vp
  have hXb : IsNormalVariety yy.tiltData.T.Fb.X := yy.tiltData.T.Fb.var
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureIdeal Jb, (FrobeniusLiftBase.BlowupFoundations.integralClosureProperties kb).idl hJb, ?_, isCosupportedIn_integralClosureIdeal hJbC, fun wb => idealNorm_integralClosureIdeal hXb hJb wb⟩
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.homogeneousClosureOfNormBounds_of_valuativeCriterion kb (FrobeniusLiftBase.BlowupFoundations.chartAxioms kb) (FrobeniusLiftBase.BlowupFoundations.varietyProperties kb) (FrobeniusLiftBase.BlowupFoundations.gradingProperties kb) (FrobeniusLiftBase.BlowupFoundations.idealSheafProperties kb) (FrobeniusLiftBase.BlowupFoundations.integralClosureProperties kb)
    (FrobeniusLiftBase.BlowupFoundations.integralClosureInvariant kb (FrobeniusLiftBase.BlowupFoundations.isFrobeniusFinite_of_frobeniusLiftBase hW)) (FrobeniusLiftBase.BlowupFoundations.valuativeCriterion kb) yy.tiltData.Kb (j + yy.tiltData.r) yy.tiltData.T.Fb
    yy.tiltData.T.Fb.X Jb (ExistsDescentOfBallConstTiltIdeal.isOpenSubspace_self hXb) yy.tiltData.T.Fb.inv hJb hJbC ?_
  intro Ach L fl w _ hinv hAX hfl hsum hw l hl
  obtain ⟨hwX, hπ1, R, ⟨hRA, hb⟩, hcR⟩ := id hw
  have hRX : R ∈ yy.tiltData.T.Fb.X := hAX hRA
  obtain ⟨τ, hτw⟩ := existsTiltPointOfTubePoint Vp kb hAC hF1 yy.tiltData.Kb (j + yy.tiltData.r) yy.tiltData.T.Fb w ⟨hwX, hπ1, R, hRX, hcR⟩ (fun a ha => by
    have h1 := w.mul _ (w.R.algebraMap_mem a) _ (w.R.algebraMap_mem a⁻¹)
    rw [← map_mul, mul_inv_cancel₀ ha, map_one, w.one] at h1
    refine le_antisymm (w.triv a) ?_
    exact h1.le.trans (mul_le_of_le_one_right (w.nonneg _) (w.triv _)))
  obtain ⟨D, hD, hRSubset, -, -, -, ⟨hinvR, hinvRb, 𝒢, hG1, hG2⟩, -⟩ :=
    yy.tiltData.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hRX hb _ (ExistsDescentOfBallConstTiltIdeal.isOpenSubspace_self hXb) yy.tiltData.T.Fb.inv hRX
  obtain ⟨τc, hτc⟩ := NormFunctionTransfer.exists_isChartForm_of_mem_boundaryTube Vp yy.tiltData.T.toSelf (FrobeniusLiftBase.BlowupFoundations.chartAxioms kb) (FrobeniusLiftBase.BlowupFoundations.varietyProperties kb) (FrobeniusLiftBase.BlowupFoundations.idealSheafProperties kb)
    (existsChartFormOfTiltPoint Vp Λ yy.tiltData.Kh kb yy.tiltData.Kb) hD ⟨hwX, hπ1, R, ⟨hRSubset, hb⟩, hcR⟩ hτw
  obtain ⟨P, jl, hjl, hcorr, -⟩ := JacobianPolydiscComparison.TiltPolydiscConstOfUntiltPolydiscConst.exists_untiltPoint_isTeichmullerLift (t := t) Vp hW D τ τc hτc
  have hAR : Ach ≤ R := by
    obtain ⟨q, -, rfl⟩ := hRA
    exact HomogeneousIdealNorm.le_localizationAt Ach q
  have hRτ : R ≤ τ.R := hτw.1 ▸ hcR.1
  by_contra hlt
  push Not at hlt
  have h0 : 0 ≤ idealNorm yy.tiltData.T.Fb.X Jb w := Real.sSup_nonneg (by rintro _ ⟨R, -, -, f, -, rfl⟩; exact w.nonneg f)
  let c : (Fin (j + yy.tiltData.r) → ℤ) → FractionRing O := fun l' => if h' : fl l' ∈ τ.R then τ.η ⟨fl l', h'⟩ else 0
  have hc : ∀ l' (h' : fl l' ∈ τ.R), c l' = τ.η ⟨fl l', h'⟩ := fun l' h' => by simp only [c, dif_pos h']
  have hr : (idealNorm yy.tiltData.T.Fb.X Jb w).toNNReal < fractionNorm Vp (c l) := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h0, hc l (hRτ (hAR (hfl l hl).1))]
    rwa [hτw.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm, dif_pos (hRτ (hAR (hfl l hl).1))] at hlt
  obtain ⟨θ, hθ, hgt⟩ := supOverOneUnitsGeCoeffFraction Vp (j + yy.tiltData.r) L c l hl _ hr
  choose gg hgg using fun k => exists_unit_algebraMap_eq_of_fractionNorm_sub_one_lt_one Vp (θ k) (hθ k)
  obtain ⟨τ₀, hL⟩ := hjl.2.1
  obtain ⟨jc, hjc⟩ := GradedTwistRingHom.exists_twist_of_isLift 𝒢 Vp hL (fun k => Units.map (WittVector.teichmuller p : O →* WittVector p O) (gg k))
  obtain ⟨τc', τ', hτ', hcorr', htw⟩ := exists_twisted_tiltPoint_residueMap_eq_mul Vp yy.tiltData.T.Fb.G D 𝒢 hG2.1 gg hτc hcorr hjc
  obtain ⟨P'', h'', heig⟩ := HomogeneousIdealNorm.exists_twisted_untiltPoint Vp yy.tiltData.T.F.G P gg
  have hjl'' : D.IsChartLift Vp P'' jc := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.twistedPointIsChartLift Vp Λ yy.tiltData.Kh kb yy.tiltData.Kb t (j + yy.tiltData.r)
    yy.tiltData.T.F.G D 𝒢 hinvR hG1 P P'' jl jc gg hjl hjc ⟨h'', heig⟩
  have hC' : yy.tiltData.T.Corresponds P'' τ' := ⟨D, hD, jc, τc', hjl'', hτ', hcorr'⟩
  obtain ⟨w', hw'⟩ := ExistsDescentOfBallConstTiltIdeal.exists_liesOver_of_corresponds yy.tiltData.T hC'
  have cen : ∀ {Q : UntiltPoint Vp Λ yy.tiltData.Kh t} {jq}, D.IsChartLift Vp Q jq → ∃ R' ∈ yy.tiltData.T.F.X, IsCenter Q R' := fun h =>
    (exists_isCenter_of_isChartLift hC h).imp fun R' h' => ⟨(yy.tiltData.T.chR D hD).2.1 h'.1, h'.2⟩
  have hnorm : idealNorm yy.tiltData.T.Fb.X Jb w' = idealNorm yy.tiltData.T.Fb.X Jb w := by
    rw [← hmatch P'' τ' w' hC' hw', ← hmatch P τ w ⟨D, hD, jl, τc, hjl, hτc, hcorr⟩ hτw,
      untiltIdealNorm_liftIdeal_twist_eq hstd yy J hI hJinv P P'' h'' gg heig (cen hjl) (cen hjl'')]
  obtain ⟨q, hq, rfl⟩ := hRSubset
  have hloc := exists_residueMap_eq_mul_of_mem_localizationAt yy.tiltData.T.Fb.G hinvRb hq τ τ' hRτ (fun x hx => hτ'.1 ⟨x, hx⟩)
    (fun u => algebraMap O (FractionRing O) ((∏ k, gg k ^ u k : Oˣ) : O))
    (fun a b => by rw [GradedTwistRingHom.coe_prod_zpow_add, map_mul])
    (fun a => by rw [algebraMap_prod_zpow_eq θ gg hgg]; exact Units.ne_zero _) (fun u x hx hxu => htw u x hx _ _ hxu)
  have h1' : ∀ a ∈ Ach, a ∈ w'.R ∧ w'.v a ≤ 1 := by
    refine Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.homogeneous_induction yy.tiltData.T.Fb.G hinv (fun b => b ∈ w'.R ∧ w'.v b ≤ 1) ?_ ?_ ?_
    · intro u b hb' hbu
      obtain ⟨hx', e⟩ := hloc u b (hAR hb') hbu
      refine ⟨hw'.1 ▸ hx', ?_⟩
      have h2 := (hcR.2 b (hAR hb')).1
      rw [hτw.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm, dif_pos (hRτ (hAR hb'))] at h2
      rwa [hw'.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm, dif_pos hx', e, NormFunctionTransfer.fractionNorm_mul, NormFunctionTransfer.fractionNorm_algebraMap,
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TeichmullerTorusLift.v_units_eq_one, one_mul]
    · exact ⟨w'.R.zero_mem, by rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.localSeminorm_apply_zero]; exact zero_le_one⟩
    · intro x y hx hy
      exact ⟨w'.R.add_mem hx.1 hy.1, (w'.add x hx.1 y hy.1).trans (max_le hx.2 hy.2)⟩
  have hR'A : localizationAt Ach (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.centerIdeal w' Ach h1') ∈ spec Ach := ⟨_, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.centerIdeal_isPrime w' Ach h1', rfl⟩
  have hle : w'.v (∑ l' ∈ L, fl l') ≤ idealNorm yy.tiltData.T.Fb.X Jb w' :=
    le_csSup ⟨1, by rintro _ ⟨R', hR', hc', f, hf, rfl⟩; exact (hc'.2 f (ExistsDescentOfBallConstTiltIdeal.apply_subset_of_isCoherentIdeal hXb hJb hR' hf)).1⟩
      ⟨_, hAX hR'A, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.isCentredAt_localizationAt_centerIdeal w' Ach h1', _, hsum _ hR'A, rfl⟩
  choose hmem heq using fun x : L => hloc x.1 (fl x.1) (hAR (hfl x.1 x.2).1) (hfl x.1 x.2).2
  have hfR : ∑ l' ∈ L, fl l' ∈ τ'.R := by
    rw [← Finset.sum_attach]; exact Subalgebra.sum_mem _ fun x _ => hmem x
  have e1 : (⟨∑ l' ∈ L, fl l', hfR⟩ : τ'.R) = ∑ x ∈ L.attach, (⟨fl x.1, hmem x⟩ : τ'.R) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_attach L (fun l => fl l)]
  have hval : τ'.η ⟨∑ l' ∈ L, fl l', hfR⟩ =
      ∑ l' ∈ L, ((∏ k, θ k ^ l' k : (FractionRing O)ˣ) : FractionRing O) * c l' := by
    rw [e1, map_sum, ← Finset.sum_attach L]
    exact Finset.sum_congr rfl fun x _ => by rw [heq x, algebraMap_prod_zpow_eq θ gg hgg, hc x.1 (hRτ (hAR (hfl x.1 x.2).1))]
  rw [hnorm, hw'.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm, dif_pos hfR, hval] at hle
  have := (Real.toNNReal_lt_iff_lt_coe h0).1 hgt
  linarith
end IntegralClosureIdealNorm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm
