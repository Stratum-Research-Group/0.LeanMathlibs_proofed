import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LiftedIdealIntegralityTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CoherentLiftIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionNormOnTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CosupportedIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.NormalizedBlowupCenter
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CenteredSeminormOnNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCalculus
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

theorem isCenter_of_isCenteredAt {k K : Type u} [CommRing k] [Field K] [Algebra k K] {m : ℕ} {t : Fin m → k}
    {P : UntiltPoint Vp k K t} {w : LocalSeminorm k K} {R : Subalgebra k K} (hw : P.LiesOver w) (hc : w.IsCentredAt R) : IsCenter P R := by
  refine ⟨?_, fun f hf => ?_⟩
  · rw [← hw.1]; exact hc.1
  · rw [← hw.2 f]; exact hc.2 f hf

theorem hasCenter_of_isCenteredAt {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb]
    {τ : TiltPoint Vp kb Kb} {w : LocalSeminorm kb Kb} {R : Subalgebra kb Kb} (hw : τ.LiesOver w) (hc : w.IsCentredAt R) :
    TiltSncPrincipalIffOfMoveRefinement.IsTiltCenter τ R := by
  refine ⟨?_, fun f hf => ?_⟩
  · rw [← hw.1]; exact hc.1
  · rw [← hw.2 f]; exact hc.2 f hf

theorem exists_mem_spec_isCentredAt_of_isTiltOf {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
    [FaithfulSMul kb Kb] (hP : ValuativePointProperties kb) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} {τP : TiltPoint Vp kb Kb} {τ : D.S →+* O}
    (h : D.IsChartForm Vp τP τ) {w : LocalSeminorm kb Kb} (hw : τP.LiesOver w) : ∃ R₀ ∈ spec D.Rb, w.IsCentredAt R₀ := by
  have ⟨hR, _⟩ := h
  have hsub : D.Rb ≤ w.R := fun x hx => by rw [hw.1]; exact hR ⟨x, hx⟩
  refine hP.cen_ex hsub (fun f hf => ?_)
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨f, hf⟩)
  rw [hw.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm Vp D τP τ h ⟨f, hf⟩ s hs]
  exact_mod_cast Vp.le_one _
end

namespace DominationPullback
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem spanIn_radicalIn_subset (R : Subalgebra k K) (I : Set K) : spanIn R (radicalIn R I) ⊆ radicalIn R I := by
  let N : Submodule R K := Submodule.span R I
  let I' : Ideal R := N.comap (Algebra.linearMap R K)
  have key : ∀ x : R, (x : K) ∈ radicalIn R I ↔ x ∈ I'.radical := by
    intro x
    constructor
    · rintro ⟨-, n, hn⟩
      exact ⟨n, by change ((x ^ n : R) : K) ∈ N; push_cast; exact hn⟩
    · rintro ⟨n, hn⟩
      refine ⟨x.2, n, ?_⟩
      have : ((x ^ n : R) : K) ∈ N := hn
      push_cast at this; exact this
  intro y hy
  change y ∈ Submodule.span R (radicalIn R I) at hy
  let M' : Submodule R K := Submodule.map (Algebra.linearMap R K) (I'.radical : Submodule R R)
  have hsub : radicalIn R I ⊆ (M' : Set K) := by
    intro z hz
    exact ⟨⟨z, hz.1⟩, (key ⟨z, hz.1⟩).1 hz, rfl⟩
  have hy' : y ∈ M' := (Submodule.span_le.2 hsub) hy
  obtain ⟨x, hx, rfl⟩ := hy'
  exact (key x).2 hx

theorem dominates_comap (ι : K →ₐ[k] K') {R₀ : Subalgebra k K} {R : Subalgebra k K'} (hsub : ∀ x ∈ R₀, ι x ∈ R)
    (hnon : ∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R) : Dominates (R.comap ι) R₀ := by
  refine ⟨fun x hx => hsub x hx, ?_⟩
  intro x hx
  obtain ⟨h1, h2⟩ := hnon x hx
  refine ⟨h1, fun hU => h2 ⟨h1, fun h0 => hU.2.1 ?_, ?_⟩⟩
  · exact (map_eq_zero_iff ι ι.toRingHom.injective).1 h0
  · have := hU.2.2
    change ι x⁻¹ ∈ R at this
    rwa [map_inv₀] at this

theorem subset_pullback_of_dominates {W : PointSpace k K} {J : IdealSheaf k K} {S R : Subalgebra k K} (hR : R ∈ W) (hd : Dominates S R) :
    J R ⊆ pullback W J S :=
  fun f hf => Submodule.subset_span ⟨R, hR, hd, hf⟩
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem isCosupportedIn_liftIdeal (hIΛ : IdealSheafProperties Λ) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    (J : IdealSheaf Λ KV) (hJC : IsCosupportedIn V J (pullback F.X F.π)) :
    IsCosupportedIn yy.tiltData.T.F.X (liftIdeal yy J) (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) := by
  classical
  obtain ⟨-, -, -, hdom, -, -, -, -, hπc, -⟩ := yy.tiltData.clauses
  have hVvar : IsNormalVariety V := yy.FV_X ▸ yy.FV.var
  have hπV : IsCoherentIdeal V (pullback F.X F.π) := by
    have := yy.FV.idl; rw [yy.FV_X, yy.FV_π] at this; exact this
  intro R hR
  obtain ⟨R₀, hR₀, hsub, hnon⟩ := hdom R hR
  rw [hπc R hR R₀ hR₀ hsub hnon]
  rw [yy.FV_X] at hR₀
  rw [yy.FV_X, yy.FV_π, hIΛ.pull_self hVvar hπV hR₀]
  have hd := dominates_comap yy.tiltData.ι hsub hnon
  refine subset_trans ?_ (spanIn_radicalIn_subset R _)
  change Submodule.span R _ ≤ Submodule.span R _
  apply Submodule.span_mono
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨hyR, n, hn⟩ := hJC R₀ hR₀ hy
  refine ⟨hsub y hyR, n, ?_⟩
  rw [← map_pow]
  have h1 := LiftedIdealNormBounds.image_spanIn_subset_spanIn_image yy.tiltData.ι hsub (J R₀) ⟨_, hn, rfl⟩
  have h2 : spanIn R (yy.tiltData.ι '' J R₀) ⊆ spanIn R (liftIdeal yy J R) := by
    change Submodule.span R _ ≤ Submodule.span R _
    apply Submodule.span_mono
    intro z hz
    apply Submodule.subset_span
    exact Set.image_mono (subset_pullback_of_dominates hR₀ hd) hz
  exact h2 h1

end
end DominationPullback

theorem pos_of_one_mem_spanIn {k K : Type u} [CommRing k] [Field K] [Algebra k K] {w : LocalSeminorm k K} {m : K}
    (hm : m ∈ w.R) (h1 : (1 : K) ∈ spanIn w.R {m}) : 0 < w.v m := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
  have e : (r : K) * m = 1 := hr
  have h := w.mul (r : K) r.2 m hm
  rw [e, w.one] at h
  rcases (w.nonneg m).lt_or_eq with h' | h'
  · exact h'
  · rw [← h', mul_zero] at h; exact absurd h one_ne_zero

theorem existsCentersOfLiftedAndTiltIdeals_of_normalizedBlowupProperties (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] (hN : NormalizedBlowupProperties Λ) : HasCentersOfLiftedAndTiltIdeals p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I J hI hJ D₁ D₂ Ib Jb hD₁ hD₂ hM₁ hP₁ hInv₁
    hM₂ hP₂ hInv₂ P P₀ τ hPz h1 h3 hk hpts
  obtain ⟨⟨e, s, φ, hB⟩, -⟩ := hstd
  have hBΛ : ChartAxioms Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB
  have hVΛ : VarietyProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB
  have hIΛ : IdealSheafProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB
  have hCΛ : IntegralClosureProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureProperties Λ hB
  have hPΛ : ValuativePointProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB
  have hN2 : NormalizedBlowupCalculus Λ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupCalculus_of_normalizedBlowupProperties (k := Λ) hBΛ hVΛ hIΛ hCΛ hN hPΛ
  have hFF : IsFrobeniusFinite p kb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.isFrobeniusFinite_of_frobeniusLiftBase hB
  obtain ⟨hIi, -, hIC, -⟩ := hI
  have hIX : IsCoherentIdeal yy.tiltData.T.F.X (liftIdeal yy I) := LiftedIdealNormBounds.isCoherentIdeal_liftIdeal hBΛ hVΛ hIΛ yy I hIi
  have hCX : IsCosupportedIn yy.tiltData.T.F.X (liftIdeal yy I) (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) := DominationPullback.isCosupportedIn_liftIdeal hIΛ yy I hIC
  obtain ⟨-, -, -, -, -, -, hpi, -, -, -, -, hAA, -, hXA, -⟩ := yy.tiltData.clauses
  have hXo : IsOpenSubspace yy.tiltData.T.F.X yy.tiltData.T.F.X := by
    rw [hXA]; exact ⟨subset_rfl, fun R hR => ⟨_, hAA, hR, subset_rfl⟩⟩
  have hvar := yy.tiltData.T.F.var
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.exists_localSeminorm_eq P₀
  obtain ⟨⟨hPX, hP1, ⟨R₁, hR₁, hc₁u⟩, -⟩, hlt⟩ := hpts
  have hc₁ : w.IsCentredAt R₁ := isCenteredAt_of_isCenter hw hc₁u
  have hwX : w.R ∈ yy.tiltData.T.F.X := hw.1 ▸ hPX
  have hw1 : (1 : yy.tiltData.Kh) ∈ yy.tiltData.T.F.π w.R := hw.1 ▸ hP1
  have hπle : ∀ f ∈ yy.tiltData.T.F.π R₁, f ∈ R₁ ∧ w.v f ≤ idealNorm yy.tiltData.T.F.X yy.tiltData.T.F.π w := by
    obtain ⟨hJR, -, T, hT, ⟨g, hg, -⟩, hJT⟩ := hIΛ.at_pt hXo yy.tiltData.T.F.idl hR₁
    have hTR : T ⊆ R₁ := fun x hx => hJR (by rw [hJT]; exact Submodule.subset_span hx)
    exact fun f hf => ⟨hJR hf, (hPΛ.norm hvar hR₁ hc₁ hT ⟨g, hg⟩ hTR hJT).2 f hf⟩
  have ht0 : 0 ≤ idealNorm yy.tiltData.T.F.X yy.tiltData.T.F.π w :=
    (hPΛ.norm_ops hvar yy.tiltData.T.F.idl yy.tiltData.T.F.idl ⟨R₁, hR₁, hc₁⟩).2.2.2.2.1
  have ht1 : idealNorm yy.tiltData.T.F.X yy.tiltData.T.F.π w < 1 := by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.untiltIdealNorm_eq_idealNorm_of_liesOver hw]; exact hlt
  have hZ : ∀ R, w.IsCentredAt R → (∃ R₂ ∈ yy.tiltData.T.F.X, Dominates R R₂) →
      (1 : yy.tiltData.Kh) ∉ pullback yy.tiltData.T.F.X yy.tiltData.T.F.π R := by
    rintro R hc ⟨R₂, hR₂, hd⟩
    have e : R₂ = R₁ := hPΛ.cen_uniq hvar hR₂ hR₁ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hc hd) hc₁
    subst e
    exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.one_not_mem_pullback_of_toFun_le hPΛ hvar yy.tiltData.T.F.π hc hR₂ hc₁ ht0 ht1
      (fun f hf => ⟨hd.1 (hπle f hf).1, (hπle f hf).2⟩)
  have hZ₁ : (1 : yy.tiltData.Kh) ∉ pullback yy.tiltData.T.F.X yy.tiltData.T.F.π R₁ := hZ R₁ hc₁ ⟨R₁, hR₁, dominates_refl R₁⟩
  have hmA : (∏ i, ((yy.tiltData.XA i : yy.tiltData.AA) : yy.tiltData.Kh) ^ yy.tiltData.α i) ∈ yy.tiltData.AA :=
    Subalgebra.prod_mem _ (fun i _ => Subalgebra.pow_mem _ (yy.tiltData.XA i).2 _)
  have hle : ∀ R ∈ yy.tiltData.T.F.X, yy.tiltData.AA ≤ R := fun R hR => ((hBΛ.spec_iff).1 (hXA ▸ hR)).2.1
  have hmpos : 0 < w.v (∏ i, ((yy.tiltData.XA i : yy.tiltData.AA) : yy.tiltData.Kh) ^ yy.tiltData.α i) := by
    refine pos_of_one_mem_spanIn (hle _ hwX hmA) ?_
    rw [← hpi _ hwX]
    exact mem_spanIn_of_mem ⟨w.R, hwX, dominates_refl _, hw1⟩
  have hpos : 0 < idealNorm yy.tiltData.T.F.X (liftIdeal yy I) w := by
    obtain ⟨n, hn⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_pow_mem_of_isCosupportedIn hIΛ hXo hIX hCX hR₁
      (g := ∏ i, ((yy.tiltData.XA i : yy.tiltData.AA) : yy.tiltData.Kh) ^ yy.tiltData.α i)
      (by rw [hpi R₁ hR₁]; exact mem_spanIn_of_mem rfl)
    refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.idealNorm_pos_of_mem hPΛ hIΛ hvar hXo hIX hR₁ hc₁ hn ?_
    rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.toFun_pow_of_mem w (hle _ hwX hmA) n]; exact pow_pos hmpos n
  obtain ⟨R', hR'n, hc'⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.normalizedBlowupValuativeCriterion_of_properties Λ hBΛ hVΛ hN hPΛ yy.tiltData.Kh yy.tiltData.T.F.X (liftIdeal yy I) w hvar hIX
    ⟨R₁, hR₁, hc₁⟩ hpos
  have hpow : normalizedBlowup yy.tiltData.T.F.X (idealPow (liftIdeal yy I) D₁) = normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I) :=
    hN2.pow hvar hIX (by omega)
  have : FaithfulSMul kb yy.tiltData.Kb :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap kb yy.tiltData.Kb).injective
  obtain ⟨wb, hwb⟩ := hk
  have h3' := h3
  obtain ⟨D, hD, jl, τ', -, htilt, -⟩ := h3'
  obtain ⟨Rb₀, hRb₀s, hcb₀⟩ := exists_mem_spec_isCentredAt_of_isTiltOf (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativePointProperties kb) htilt hwb
  have hRb₀X : Rb₀ ∈ yy.tiltData.T.Fb.X := (yy.tiltData.T.chRb D hD).2.1 hRb₀s
  have htube : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.F yy.tiltData.T.F.X := ⟨hwX, hw1, R₁, ⟨hR₁, hZ₁⟩, hc₁⟩
  have hposb : 0 < idealNorm yy.tiltData.T.Fb.X Ib wb := by
    rw [← hM₁.2.2.2.2.2 P₀ τ w wb h3 hw hwb htube, (hPΛ.norm_ops hvar hIX hIX ⟨R₁, hR₁, hc₁⟩).2.2.1 D₁]
    exact pow_pos hpos D₁
  obtain ⟨Rb, hRbn, hcb⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.normalizedBlowupValuativeCriterion_of_properties kb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.chartAxioms kb) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.varietyProperties kb)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.normalizedBlowupProperties kb hFF) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativePointProperties kb) yy.tiltData.Kb yy.tiltData.T.Fb.X Ib wb yy.tiltData.T.Fb.var hM₁.2.2.2.1
    ⟨Rb₀, hRb₀X, hcb₀⟩ hposb
  refine ⟨⟨R', hR'n, isCenter_of_isCenteredAt hw hc'⟩, fun R hR hc => ⟨?_, hZ R (isCenteredAt_of_isCenter hw hc)
    (exists_dominates_of_mem_normalizedBlowup hR)⟩, ⟨Rb, hRbn, hasCenter_of_isCenteredAt hwb hcb⟩, ⟨w, hw⟩⟩
  rw [hpow]; exact hR

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters
