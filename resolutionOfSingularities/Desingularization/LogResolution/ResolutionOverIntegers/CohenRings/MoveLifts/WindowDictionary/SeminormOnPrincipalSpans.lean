import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.HomogeneousIdealDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UniformPowersInSpans
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartFormOfSamePoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltNormSpanCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsZariskiLocallyProduct HasGenericFibers HomogeneousClosureOfNormBounds boundaryTube IsSurjectiveOnLocalRings)

universe u

namespace ExistsDescentOfBallConstTiltIdeal

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem seminorm_pow_of_mem (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, ih, pow_succ]

theorem mem_of_mem_spanIn_singleton {R : Subalgebra k K} {g x : K} (hg : g ∈ R) (hx : x ∈ spanIn R {g}) : x ∈ R := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [Subalgebra.smul_def]
  exact R.mul_mem a.2 hg

theorem seminorm_le_of_mem_spanIn_singleton {w : LocalSeminorm k K} {R : Subalgebra k K} (hc : w.IsCentredAt R) {g x : K} (hg : g ∈ R)
    (hx : x ∈ spanIn R {g}) : w.v x ≤ w.v g := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [Subalgebra.smul_def, smul_eq_mul, w.mul _ (hc.1 a.2) _ (hc.1 hg)]
  exact mul_le_of_le_one_left (w.nonneg _) (hc.2 _ a.2).1

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ} {red : Λ →+* kb}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem uniformizerNormPowLeIdealNorm_of_tiltFrame (eqv : PointSpace Λ KV → Prop) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) : UniformizerNormPowLeIdealNorm eqv yy := by
  intro _hstd Ib hIi hIc
  have : FaithfulSMul kb yy.tiltData.Kb :=
    (faithfulSMul_iff_algebraMap_injective kb yy.tiltData.Kb).2 (algebraMap kb yy.tiltData.Kb).injective
  have hPt : ValuativePointProperties kb := FrobeniusLiftBase.BlowupFoundations.valuativePointProperties kb
  obtain ⟨-, -, -, -, -, -, -, hπb, -, -, -, -, -, -, hAAb, -, hXb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcoh, -⟩ := yy.tiltData.clauses
  set x : yy.tiltData.Kb := ∏ i, yy.tiltData.tiltCoord i ^ yy.tiltData.α i with hxdef
  have hxA : x ∈ yy.tiltData.AAb := prod_mem fun i _ => pow_mem (yy.tiltData.XbA i).2 _
  obtain ⟨S, -, hSA, -, hIS⟩ := hIi yy.tiltData.AAb hAAb (by rw [hXb])
  have hpt : ∀ R ∈ spec yy.tiltData.AAb, ∃ n : ℕ, x ^ n ∈ spanIn R S := by
    intro R hR
    have hRX : R ∈ yy.tiltData.T.Fb.X := by rw [hXb]; exact hR
    have hx : x ∈ pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π R := by
      rw [hπb R hRX]; exact Submodule.subset_span rfl
    obtain ⟨-, n, hn⟩ := hIc R hRX hx
    refine ⟨n, ?_⟩
    rw [hIS R hR] at hn
    have e : spanIn R (spanIn R S) = spanIn R S := by
      unfold spanIn; rw [Submodule.span_eq]
    rwa [e] at hn
  obtain ⟨M, hM⟩ := exists_uniform_pow_mem_spanIn S hSA hxA hpt
  refine ⟨M, fun P r τ wb hPi hC hwb => ?_⟩
  obtain ⟨D, hD, jl, hjl, rfl⟩ := hPi
  obtain ⟨D', hD', hc'⟩ := hC
  obtain ⟨τc, hτc⟩ := (hcoh D hD D' hD' P τ hc').1 ⟨jl, hjl⟩
  obtain ⟨j1, τ1, hj1, hτ1, hcorr⟩ := yy.tiltData.T.indep D' hD' D hD P τ hc' ⟨jl, hjl⟩ ⟨τc, hτc⟩
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  have hr1 := (NormFunctionTransfer.seminorm_uniformizer_of_isChartLift Vp D P jl hjl).1
  have hr2 := (NormFunctionTransfer.seminorm_uniformizer_of_isChartLift Vp D P j1 hj1).1
  obtain ⟨-, ⟨τ₀, hL⟩, hd, -, -⟩ := hj1
  have hr3 := RationalIdealNormTransferInChart.untiltNorm_prod_pow_exponent_of_isLift Vp hN D.C j1 τ₀ hL hd
  have hr4 := PolynomialCorrespondence.valuation_prod_pow_eq_boundaryMonomialAt Vp hN hL hd hcorr
  have hr5 := NormFunctionTransfer.seminorm_tiltUniformizer_of_isChartForm Vp D τ τ1 hτ1
  have hrw : (untiltNorm Vp (jl (D.C.definingEquation p)) (jl (∏ i, D.C.coord i ^ D.C.α i)) : ℝ) = wb.v ((D.πRb : D.Rb) : yy.tiltData.Kb) := by
    rw [← hr1, hr2, hr3, hr4, hwb.2, hr5]
  rw [hrw]
  obtain ⟨hsub, -⟩ := id hτ1
  have hle : D.Rb ≤ wb.R := fun f hf => by rw [hwb.1]; exact hsub ⟨f, hf⟩
  have h1 : ∀ f ∈ D.Rb, wb.v f ≤ 1 := by
    intro f hf
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨f, hf⟩)
    rw [hwb.2]
    exact (NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm Vp D τ τ1 hτ1 ⟨f, hf⟩ s hs).le.trans (by exact_mod_cast Vp.le_one _)
  obtain ⟨R, hRD, hcen⟩ := hPt.cen_ex hle h1
  obtain ⟨-, hDX, hgen⟩ := yy.tiltData.T.chRb D hD
  have hRX : R ∈ yy.tiltData.T.Fb.X := hDX hRD
  have hgR : ((D.πRb : D.Rb) : yy.tiltData.Kb) ∈ R := le_of_mem_spec hRD (D.πRb).2
  have hx1 : x ∈ spanIn R {((D.πRb : D.Rb) : yy.tiltData.Kb)} := by
    rw [← hgen R hRD, hπb R hRX]; exact Submodule.subset_span rfl
  have hxR : x ∈ R := mem_of_mem_spanIn_singleton hgR hx1
  have hg1 : ((D.πRb : D.Rb) : yy.tiltData.Kb) ∈ spanIn R {x} := by
    rw [← hπb R hRX, hgen R hRD]; exact Submodule.subset_span rfl
  have heq : wb.v x = wb.v ((D.πRb : D.Rb) : yy.tiltData.Kb) :=
    le_antisymm (seminorm_le_of_mem_spanIn_singleton hcen hgR hx1) (seminorm_le_of_mem_spanIn_singleton hcen hxR hg1)
  have hRA : R ∈ spec yy.tiltData.AAb := by rw [← hXb]; exact hRX
  have hmem : x ^ M ∈ Ib R := by rw [hIS R hRA]; exact hM R hRA
  rw [← heq, ← seminorm_pow_of_mem wb (hcen.1 hxR)]
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro t ⟨R', hR', hc', f, hf, rfl⟩
    exact (hc'.2 f (apply_subset_of_isCoherentIdeal yy.tiltData.T.Fb.var hIi hR' hf)).1
  · exact ⟨R, hRX, hcen, x ^ M, hmem, rfl⟩

end

end ExistsDescentOfBallConstTiltIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
