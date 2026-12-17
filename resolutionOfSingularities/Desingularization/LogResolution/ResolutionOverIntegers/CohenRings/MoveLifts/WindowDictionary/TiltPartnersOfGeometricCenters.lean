import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TubeRepresentatives
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeminormOnPrincipalSpans
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DominatingCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsZariskiLocallyProduct HasGenericFibers HomogeneousClosureOfNormBounds boundaryTube IsSurjectiveOnLocalRings)

universe u

namespace ExistsDescentOfBallConstTiltIdeal

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ : Type u} [CommRing Λ] {m : ℕ} {t : Fin m → Λ} {K : Type u} [Field K] [Algebra Λ K]

theorem isCenter_iff_center_of_liesOver {P : UntiltPoint Vp Λ K t} {w : LocalSeminorm Λ K} (h : P.LiesOver w) (R : Subalgebra Λ K) :
    IsCenter P R ↔ w.IsCentredAt R := by
  unfold IsCenter LocalSeminorm.IsCentredAt
  rw [h.1]
  simp only [h.2]

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ} {red : Λ →+* kb}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem hasTiltPartnerOfSameGeometricCenter (eqv : PointSpace Λ KV → Prop) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) :
    HasTiltPartnerOfSameGeometricCenter eqv yy := by
  intro hstd P Ph Ph' R' w hq hq' hR' hS hw hwt
  obtain ⟨⟨e₀, s₀, φ₀, hW⟩, hsc, -, hFp, hF1, -, hAC, ⟨hmod, -⟩, -⟩ := id hstd
  have hB := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hW
  have hVa := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hW
  have hI := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hW
  have hPt := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hW
  obtain ⟨c1, -, -, c3, -, -, -, -, c8, -⟩ := yy.tiltData.clauses
  obtain ⟨hcP, hcP', -⟩ := hS
  obtain ⟨hwX, hπ1, R'', ⟨hR''X, hb''⟩, hc''⟩ := hwt
  have wC : w.IsCentredAt R' := (isCenter_iff_center_of_liesOver hw R').1 hcP
  have e : R' = R'' := hPt.cen_uniq yy.tiltData.T.F.var hR' hR''X wC hc''
  subst e
  obtain ⟨D, hD, hRD⟩ := yy.tiltData.T.cov R' hR' hb''
  obtain ⟨-, hDX, hgen⟩ := yy.tiltData.T.chR D hD
  have hDR : D.R ≤ R' := le_of_mem_spec hRD
  have hgR : ((D.πR : D.R) : yy.tiltData.Kh) ∈ R' := hDR D.πR.2
  have hnu : ¬ IsUnitIn R' ((D.πR : D.R) : yy.tiltData.Kh) := by
    intro hU
    apply hb''
    rw [hgen R' hRD]
    exact Submodule.mem_span_singleton.2 ⟨⟨_, hU.2.2⟩, by
      rw [Subalgebra.smul_def, smul_eq_mul]; exact inv_mul_cancel₀ hU.2.1⟩
  have hwD : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.F (spec D.R) := ⟨hwX, hπ1, R', ⟨hRD, hb''⟩, wC⟩
  have hpos : 0 < w.v ((D.πR : D.R) : yy.tiltData.Kh) :=
    (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.mem_spec_and_v_lt_one_of_mem_boundaryTube hB hVa hI yy.tiltData.T.F D.R _ hDX hgen D.πR.2 w hwD).2.2.2.1
  obtain ⟨w', hw'⟩ := untiltPointHasSeminorm Λ t yy.tiltData.Kh p O Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) Ph'
  have hc' : w'.IsCentredAt R' := (isCenter_iff_center_of_liesOver hw' R').1 hcP'
  have hpos' : 0 < w'.v ((D.πR : D.R) : yy.tiltData.Kh) := by
    rcases (w'.nonneg ((D.πR : D.R) : yy.tiltData.Kh)).lt_or_eq with h | h
    · exact h
    exfalso
    obtain ⟨R₀, h0, ha, hb0⟩ := c3 R' hR'
    have e8 := c8 R' hR' R₀ h0 ha hb0
    have hz : ∀ f ∈ pullback yy.FV.X yy.FV.π R₀, yy.tiltData.ι f ∈ R' ∧ w.v (yy.tiltData.ι f) = 0 := by
      intro f hf
      have hm : yy.tiltData.ι f ∈ spanIn R' {((D.πR : D.R) : yy.tiltData.Kh)} := by
        rw [← hgen R' hRD, e8]; exact Submodule.subset_span ⟨f, hf, rfl⟩
      refine ⟨mem_of_mem_spanIn_singleton hgR hm, ?_⟩
      obtain ⟨a, ha'⟩ := Submodule.mem_span_singleton.1 hm
      have h1 : w'.v (yy.tiltData.ι f) = 0 := by
        rw [← ha', Subalgebra.smul_def, smul_eq_mul, w'.mul _ (hc'.1 a.2) _ (hc'.1 hgR), ← h, mul_zero]
      have h2 : w'.v (yy.tiltData.ι f) = P.seminorm f := by rw [hw'.2, ← c1, NormDescentAlongLocallyProductMap.seminorm_algebraMap_of_isImageUntiltPoint hq']
      have h3 : w.v (yy.tiltData.ι f) = P.seminorm f := by rw [hw.2, ← c1, NormDescentAlongLocallyProductMap.seminorm_algebraMap_of_isImageUntiltPoint hq]
      rw [h3, ← h2, h1]
    have key : ∀ y ∈ Submodule.span R' (yy.tiltData.ι '' pullback yy.FV.X yy.FV.π R₀), y ∈ R' ∧ w.v y = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨f, hf, rfl⟩ := hy; exact hz f hf
      | zero => exact ⟨R'.zero_mem, (w.supp 0 (wC.1 R'.zero_mem)).2 (fun hU => hU.2.1 rfl)⟩
      | add x y _ _ hx hy =>
          refine ⟨R'.add_mem hx.1 hy.1, le_antisymm ?_ (w.nonneg _)⟩
          have := w.add x (wC.1 hx.1) y (wC.1 hy.1)
          rw [hx.2, hy.2, max_self] at this
          exact this
      | smul a y _ hy =>
          refine ⟨by rw [Subalgebra.smul_def, smul_eq_mul]; exact R'.mul_mem a.2 hy.1, ?_⟩
          rw [Subalgebra.smul_def, smul_eq_mul, w.mul _ (wC.1 a.2) _ (wC.1 hy.1), hy.2, mul_zero]
    have hgm : ((D.πR : D.R) : yy.tiltData.Kh) ∈ Submodule.span R' (yy.tiltData.ι '' pullback yy.FV.X yy.FV.π R₀) := by
      show _ ∈ spanIn R' _
      rw [← e8, hgen R' hRD]; exact Submodule.subset_span rfl
    exact hpos.ne' (key _ hgm).2
  have hsub : ∀ x : D.R, (x : yy.tiltData.Kh) ∈ Ph'.R := fun x => hcP'.1 (hDR x.2)
  obtain ⟨jl, hjl⟩ := existsChartLiftOfUntiltPoint_of_frobeniusLiftBase Vp Λ yy.tiltData.Kh kb yy.tiltData.Kb hW hAC yy.tiltData.T.red D Ph' (yy.tiltData.T.compat D hD) hsub
    (fun x => (hcP'.2 _ (hDR x.2)).1) (by rw [← hw'.2]; exact hpos') ((hcP'.2 _ hgR).2.2 hnu)
  exact exists_corresponds_of_isChartLift yy.tiltData.T.toSelf hAC hD hjl

end

end ExistsDescentOfBallConstTiltIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
