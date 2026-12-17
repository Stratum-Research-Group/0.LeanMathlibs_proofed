import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.TwistedUntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ} {red : Λ →+* kb}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem twistedSumNormLeIdealNorm_of_tiltFrame (eqv : PointSpace Λ KV → Prop) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) : TwistedSumNormLeIdealNorm eqv yy := by
  intro hstd Ib hIi hIinv hIc J d hd hJi hJc hJ Ach L fl w P hA hAinv hAX hfl hsum hwR hPw hwt θ hθ hR
  obtain ⟨⟨e₀, s₀, φ₀, hW⟩, -, -, -, -, -, hAC, -⟩ := id hstd
  have : FaithfulSMul kb yy.tiltData.Kb :=
    (faithfulSMul_iff_algebraMap_injective kb yy.tiltData.Kb).2 (algebraMap kb yy.tiltData.Kb).injective
  have hB := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hW
  have hVa := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hW
  have hI := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hW
  have hPt := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hW
  have hPtb := FrobeniusLiftBase.BlowupFoundations.valuativePointProperties kb
  obtain ⟨hwX, hπ1, R, ⟨hRA, hb⟩, hcR⟩ := id hwt
  have hRX : R ∈ yy.tiltData.T.F.X := hAX hRA
  have hcov := yy.tiltData.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨D, hD, hRSubset, -, -, -, ⟨hinvR, hinvRb, 𝒢, hG1, hG2⟩, -⟩ :=
    hcov R hRX hb _ (ExistsDescentOfBallConstTiltIdeal.isOpenSubspace_self yy.tiltData.T.F.var) yy.tiltData.T.F.inv hRX
  have hwD : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.F (spec D.R) := ⟨hwX, hπ1, R, ⟨hRSubset, hb⟩, hcR⟩
  obtain ⟨jl, hjl⟩ := NormFunctionTransfer.exists_isChartLift_of_mem_boundaryTube Vp yy.tiltData.T.toSelf hW hAC (existsChartLiftOfUntiltPoint_of_frobeniusLiftBase Vp Λ _ kb _ hW) hB hVa hI
    hD hwD hPw
  obtain ⟨τP, τ, hτ, hcorr⟩ := NormFunctionTransfer.exists_isChartForm_corresponds_of_isChartLift Vp hAC (fun n S _ => TiltCorrespondence.TiltCorrespondence.everyPointCorrespondsToTilt Vp n S)
    (existsTiltPointOfChartPoint Vp Λ _ kb _) D P jl hjl
  obtain ⟨τ₀, hL⟩ := hjl.2.1
  obtain ⟨jc, hjc⟩ := GradedTwistRingHom.exists_twist_of_isLift 𝒢 Vp hL (fun k => Units.map (WittVector.teichmuller p : O →* WittVector p O) (θ k))
  obtain ⟨τc, τP'', hτ'', hcorr'', hτv⟩ := HomogeneousIdealNorm.exists_twisted_tiltPoint_seminorm_eq Vp yy.tiltData.T.Fb.G D 𝒢 hG2.1 θ hτ hcorr hjc
  obtain ⟨P'', h'', heig⟩ := HomogeneousIdealNorm.exists_twisted_untiltPoint Vp yy.tiltData.T.F.G P θ
  have hjl'' : D.IsChartLift Vp P'' jc := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.twistedPointIsChartLift Vp Λ yy.tiltData.Kh kb yy.tiltData.Kb t (j + yy.tiltData.r)
    yy.tiltData.T.F.G D 𝒢 hinvR hG1 P P'' jl jc θ hjl hjc ⟨h'', heig⟩
  have hPR : P.R = ⊤ := hPw.1.symm.trans hwR
  have hhom : ∀ u (x : yy.tiltData.Kh), x ∈ yy.tiltData.T.F.G.pc u → ∃ _ : x ∈ P''.R, P''.seminorm x = P.seminorm x := by
    intro u x hxu
    have hx : x ∈ P.R := by rw [hPR]; exact Algebra.mem_top
    obtain ⟨hx'', e⟩ := heig u x hx hxu
    exact ⟨hx'', HomogeneousIdealNorm.seminorm_eq_of_eval_eq_teichmullerCharValue_mul h'' hx hx'' e⟩
  obtain ⟨w'', hw''⟩ := untiltPointHasSeminorm Λ t yy.tiltData.Kh p O Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P''
  have hAle : Ach ≤ R := by
    obtain ⟨q, -, rfl⟩ := hRA
    exact HomogeneousIdealNorm.le_localizationAt Ach q
  have h1'' : ∀ a ∈ Ach, a ∈ w''.R ∧ w''.v a ≤ 1 := by
    refine Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.homogeneous_induction yy.tiltData.T.F.G hAinv (fun b => b ∈ w''.R ∧ w''.v b ≤ 1) ?_ ?_ ?_
    · intro e b hb hbe
      obtain ⟨hx'', hv⟩ := hhom e b hbe
      refine ⟨by rw [hw''.1]; exact hx'', ?_⟩
      rw [hw''.2, hv, ← hPw.2]
      exact (hcR.2 b (hAle hb)).1
    · exact ⟨w''.R.zero_mem, by rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.localSeminorm_apply_zero]; exact zero_le_one⟩
    · intro x y hx hy
      exact ⟨w''.R.add_mem hx.1 hy.1, (w''.add x hx.1 y hy.1).trans (max_le hx.2 hy.2)⟩
  have hq := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.centerIdeal_isPrime w'' Ach h1''
  have hc'' := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.isCentredAt_localizationAt_centerIdeal w'' Ach h1''
  have hR''A : localizationAt Ach (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.centerIdeal w'' Ach h1'') ∈ spec Ach := ⟨_, hq, rfl⟩
  have huc'' : IsCenter P'' (localizationAt Ach (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.centerIdeal w'' Ach h1'')) := (ExistsDescentOfBallConstTiltIdeal.isCenter_iff_center_of_liesOver hw'' _).2 hc''
  have hJsub : ∀ R' ∈ yy.tiltData.T.F.X, J R' ⊆ R' := fun R' hR' => ExistsDescentOfBallConstTiltIdeal.apply_subset_of_isCoherentIdeal yy.tiltData.T.F.var hJi hR'
  have hle1 : P''.seminorm (∑ l ∈ L, fl l) ≤ untiltIdealNorm yy.tiltData.T.F.X J P'' := by
    refine le_csSup ⟨1, ?_⟩ ⟨_, hAX hR''A, huc'', _, hsum _ hR''A, rfl⟩
    rintro t ⟨R', hR', hc', f, hf, rfl⟩
    exact (hc'.2 f (hJsub R' hR' hf)).1
  have hx'' : ∀ l : L, fl l.1 ∈ P''.R := fun l => (heig l.1 (fl l.1) (hR l.1 l.2) (hfl l.1 l.2).2).1
  have e1 : ∀ l : L, cast (congrArg (UntiltField Vp) h'') (P''.η ⟨fl l.1, hx'' l⟩) =
      teichmullerCharValue Vp P.ξ θ l.1 * P.η ⟨fl l.1, hR l.1 l.2⟩ := fun l =>
    (heig l.1 (fl l.1) (hR l.1 l.2) (hfl l.1 l.2).2).2
  have hsum'' : (∑ l ∈ L, fl l) ∈ P''.R := by
    rw [← Finset.sum_attach]; exact Subalgebra.sum_mem _ (fun l _ => hx'' l)
  have e2 : (⟨∑ l ∈ L, fl l, hsum''⟩ : P''.R) = ∑ l ∈ L.attach, (⟨fl l.1, hx'' l⟩ : P''.R) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_attach L (fun l => fl l)]
  have hval : (untiltFieldNorm Vp P.ξ (∑ l ∈ L.attach, teichmullerCharValue Vp P.ξ θ l.1 * P.η ⟨fl l.1, hR l.1 l.2⟩) : ℝ) =
      P''.seminorm (∑ l ∈ L, fl l) := by
    rw [HomogeneousIdealNorm.seminorm_eq_untiltFieldNorm_eval hsum'', e2, map_sum, ← HomogeneousIdealNorm.untiltFieldNorm_cast h'', HomogeneousIdealNorm.cast_untiltField_sum h'']
    congr 2
    exact Finset.sum_congr rfl fun l _ => (e1 l).symm
  obtain ⟨P3, w3, hjl3, hP3w, hw3t, he3⟩ := ExistsDescentOfBallConstTiltIdeal.exists_liesOver_mem_boundaryTube_idealNorm_eq yy.tiltData.T.toSelf hB hVa hI hPt hD hjl'' hJi
  have hC3 : yy.tiltData.T.Corresponds P3 τP'' := ⟨D, hD, jc, τc, hjl3, hτ'', hcorr''⟩
  obtain ⟨wb'', hwb''⟩ := ExistsDescentOfBallConstTiltIdeal.exists_liesOver_of_corresponds yy.tiltData.T hC3
  obtain ⟨wb, hwb⟩ := NormFunctionTransfer.exists_liesOver_of_seminorm_le_one Vp τP (NormFunctionTransfer.seminorm_algebraMap_le_one_of_isChartForm Vp D τP τ hτ)
  have hC : yy.tiltData.T.Corresponds P τP := ⟨D, hD, jl, τ, hjl, hτ, hcorr⟩
  have hwtX : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.F yy.tiltData.T.F.X := ⟨hwX, hπ1, R, ⟨hRX, hb⟩, hcR⟩
  have m1 := hJ P3 τP'' w3 wb'' hC3 hP3w hwb'' hw3t
  have m0 := hJ P τP w wb hC hPw hwb hwtX
  obtain ⟨hRbC, hRbX, -⟩ := yy.tiltData.T.chRb D hD
  have hnh : idealNorm yy.tiltData.T.Fb.X Ib wb'' = idealNorm yy.tiltData.T.Fb.X Ib wb :=
    HomogeneousIdealNorm.idealNorm_eq_of_seminorm_eq_on_homogeneous hPtb yy.tiltData.T.Fb hRbC hinvRb hRbX hIinv
      (HomogeneousIdealNorm.le_one_on_tiltAffineRing_of_liesOver Vp hτ hwb) (HomogeneousIdealNorm.le_one_on_tiltAffineRing_of_liesOver Vp hτ'' hwb'') (fun u a ha hau => by
        rw [hwb''.2, hwb.2]; exact hτv u ⟨a, ha⟩ hau)
  calc (untiltFieldNorm Vp P.ξ (∑ l ∈ L.attach, teichmullerCharValue Vp P.ξ θ l.1 * P.η ⟨fl l.1, hR l.1 l.2⟩) : ℝ)
      = P''.seminorm (∑ l ∈ L, fl l) := hval
    _ ≤ untiltIdealNorm yy.tiltData.T.F.X J P'' := hle1
    _ = idealNorm yy.tiltData.T.F.X J w3 := he3
    _ = idealNorm yy.tiltData.T.Fb.X Ib wb'' ^ d := m1
    _ = idealNorm yy.tiltData.T.Fb.X Ib wb ^ d := by rw [hnh]
    _ = idealNorm yy.tiltData.T.F.X J w := m0.symm

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm
