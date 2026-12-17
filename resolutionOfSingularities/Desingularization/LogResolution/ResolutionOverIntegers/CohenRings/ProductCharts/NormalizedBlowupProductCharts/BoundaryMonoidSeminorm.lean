import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.IdealNormPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ResidueExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SncOfProductChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

namespace IdealNormComparison

theorem spanIn_singleton_subset {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {R : Subalgebra kb K} {x : K} (hx : x ∈ R) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {x} ⊆ R := by
  intro f hf
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
  exact R.mul_mem r.2 hx

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
variable {kb : Type u} [Field kb]

theorem le_support_and_seminorm_le_one_of_hasCenter {K : Type u} [Field K] [Algebra kb K] {z : TiltPoint Vp kb K} {ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K}
    (hzw : LiesOverSeminormPoint z ζ) {R : Subalgebra kb K} (hc : ζ.HasCenterOn R) :
    R ≤ z.R ∧ ∀ f ∈ R, z.seminorm f ≤ 1 ∧ (z.seminorm f < 1 ↔ ¬ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R f) := by
  refine ⟨hzw.1 ▸ hc.1, fun f hf => ?_⟩
  rw [← hzw.2 f]
  exact hc.2 f hf

theorem toFun_pow {K : Type u} [Field K] [Algebra kb K] (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K) {x : K} (hx : x ∈ w.R) (n : ℕ) :
    w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, ih, pow_succ]

theorem isPoint_of_mem_spec_productChart {Kb K : Type u} [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] {N : ℕ} (ib : Kb →ₐ[kb] K)
    (β : Fin N → K) (hind : AlgebraicIndependent ib.fieldRange β)
    (hgen : IntermediateField.adjoin kb (Set.range ib ∪ Set.range β) = ⊤) {Ab : Subalgebra kb Kb}
    (hAb : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart Ab) {h : K} (hh : h ∈ Algebra.adjoin kb ((ib '' (Ab : Set Kb)) ∪ Set.range β))
    (h0 : h ≠ 0) {R' : Subalgebra kb K} (hR' : R' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (productChart ib β Ab h)) : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsPoint R' :=
  ⟨_, (WeightedProductChart.isAffineChart_productChart_and_spec_eq ib β hind hgen Ab hAb h hh h0).1, hR'⟩

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
variable {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem seminorm_ne_zero_of_mem_boundaryMonoid (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A)
    (hζ : ζ ∈ yy.A.F.tube yy.A.space) (hzw : LiesOverSeminormPoint z.1 ζ) {R' : Subalgebra kb yy.A.K} (hc : ζ.HasCenterOn R')
    (hπ : yy.A.boundaryIdeal R' = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' {yy.ib (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a)}) :
    ∀ m ∈ boundaryMonoid yy.A.boundaryIdeal R', z.1.seminorm m ≠ 0 := by
  set g := yy.ib (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a)
  rintro m ⟨hmR, -, hrad⟩ hv0
  have hgm : g ∈ yy.A.boundaryIdeal R' := by
    rw [hπ]
    exact Submodule.subset_span rfl
  obtain ⟨-, n, hn⟩ := hrad hgm
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
  have hvm : ζ.v m = 0 := by
    rw [hzw.2 m]
    exact hv0
  obtain ⟨hXR, h1π, -⟩ := hζ
  obtain ⟨-, -, -, -, -, -, -, hgR, -⟩ := TiltSeminormPointsCoverOfMoveRefinement.exists_productChart_boundaryIdeal_eq_span_monomial yy hXR
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (TiltSeminormPointsCoverOfMoveRefinement.mem_span_monomial_of_mem_boundaryIdeal yy hXR 1 h1π)
  have hs' : (s : yy.A.K) * g = 1 := hs
  have hg0 : g ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hs'
    exact zero_ne_one hs'
  have hU : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn ζ.R g :=
    ⟨hgR, hg0, by rw [← eq_inv_of_mul_eq_one_left hs']; exact s.2⟩
  have hvg : ζ.v g ≠ 0 := fun h0 => ((ζ.supp g hgR).1 h0) hU
  have hr' : (r : yy.A.K) * m = g ^ n := hr
  have hzero : ζ.v (g ^ n) = 0 := by
    rw [← hr', ζ.mul _ (hc.1 r.2) _ (hc.1 hmR), hvm, mul_zero]
  rw [toFun_pow ζ hgR n] at hzero
  exact hvg (pow_eq_zero_iff'.1 hzero).1

theorem exists_lt_one_seminorm_le_of_mem_boundaryIdeal (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (z : TubeTiltPoint Vp yy.A) {R' : Subalgebra kb yy.A.K}
    (hgR : yy.ib (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a) ∈ R')
    (hπ : yy.A.boundaryIdeal R' = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' {yy.ib (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a)})
    (hz : R' ≤ z.1.R ∧ ∀ f ∈ R', z.1.seminorm f ≤ 1 ∧ (z.1.seminorm f < 1 ↔ ¬ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R' f)) :
    ∃ ϖ : O, Vp.v ϖ < 1 ∧ ∀ f ∈ yy.A.boundaryIdeal R', z.1.seminorm f ≤ (Vp.v ϖ : ℝ) := by
  set g := yy.ib (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a) with hg
  obtain ⟨w, ⟨-, -, R0, ⟨hR0, h1⟩, hc0⟩, hw⟩ := z.2
  obtain ⟨-, -, -, -, -, -, -, hg0, hπ0⟩ := TiltSeminormPointsCoverOfMoveRefinement.exists_productChart_boundaryIdeal_eq_span_monomial yy hR0
  have hlt : z.1.seminorm g < 1 := by
    rw [← hw.2 g]
    refine (hc0.2 g hg0).2.2 fun hU => h1 ?_
    have hgp : g ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.F.X yy.A.F.π R0 :=
      Submodule.subset_span ⟨R0, hR0, ⟨le_rfl, subset_rfl⟩, by
        rw [hπ0]; exact Submodule.subset_span ⟨_, Submodule.subset_span rfl, rfl⟩⟩
    have hmem := Submodule.smul_mem (Submodule.span R0 _) (⟨g⁻¹, hU.2.2⟩ : R0) hgp
    rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hU.2.1] at hmem
  rw [seminorm_eq_fractionNorm_residueMap z.1 (hz.1 hgR)] at hlt
  obtain ⟨c, hc⟩ := ExistsChartFormOfTiltPoint.exists_algebraMap_eq_of_norm_le_one Vp (z.1.η ⟨g, hz.1 hgR⟩) (by exact_mod_cast hlt.le)
  have hcv : Vp.v c = fractionNorm Vp (z.1.η ⟨g, hz.1 hgR⟩) := by
    rw [← hc, ExistsChartFormOfTiltPoint.norm_algebraMap]
  refine ⟨c, by rw [hcv]; exact_mod_cast hlt, fun f hf => ?_⟩
  rw [hπ] at hf
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
  have hm : r • g ∈ z.1.R := hz.1 (R'.mul_mem r.2 hgR)
  have e : (⟨r • g, hm⟩ : z.1.R) = ⟨r, hz.1 r.2⟩ * ⟨g, hz.1 hgR⟩ := rfl
  have hr := (hz.2 r r.2).1
  rw [seminorm_eq_fractionNorm_residueMap z.1 (hz.1 r.2)] at hr
  rw [seminorm_eq_fractionNorm_residueMap z.1 hm, e, map_mul, NormFunctionTransfer.fractionNorm_mul, hcv]
  exact_mod_cast mul_le_of_le_one_left bot_le (by exact_mod_cast hr : _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fractionNorm Vp (z.1.η ⟨r, hz.1 r.2⟩) ≤ 1)

end

end IdealNormComparison

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
