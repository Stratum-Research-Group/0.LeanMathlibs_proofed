import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LinearTermOnLiftsClosure
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LinearPartNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter MvPowerSeries
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra (openUnitBallIdeal valuation_nonneg valuation_mul valuation_add_le_max)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → Λ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}

noncomputable def boundaryNormAt (π : IdealSheaf Λ K) (x : Subalgebra Λ K) (P : UntiltPoint Vp Λ K t) : ℝ := sSup {y | ∃ g ∈ π x, y = P.seminorm g}

theorem boundaryNormAt_eq_and_eq_spanIn_monomial (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {j : c.S →+* (WittVector p O)} {τ : Fin c.n → O}
    {J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)} (hL : IsChartLift c (AlgHom.id Λ K) P j τ) (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C j J)
    (hd : IsDistinguished Vp (j (c.C.definingEquation p))) {x : Subalgebra Λ K} (hx : localizationAt c.A (openUnitBallIdeal hCy hd c.A (residueOfChart Vp c j)) = x)
    (hcx : IsCenter P x) :
    (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) = boundaryNormAt π x P ∧ π x = spanIn x {((∏ i, c.xA i ^ c.C.α i : c.A) : K)} ∧
      ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ∈ x := by
  have hRA : localizationAt c.A (openUnitBallIdeal hCy hd c.A (residueOfChart Vp c j)) ∈ spec c.A := ⟨_, inferInstance, rfl⟩
  set gen := ((∏ i, c.xA i ^ c.C.α i : c.A) : K) with hgen
  have hπx : π x = spanIn x {gen} := by rw [← hx]; exact c.pi _ hRA
  have hgx : gen ∈ x := by rw [← hx]; exact Algebra.subset_adjoin (Or.inl (∏ i, c.xA i ^ c.C.α i : c.A).2)
  have hval : P.seminorm gen = Vp.v (∏ i, τ i ^ c.C.α i) := by
    rw [hgen, seminorm_eq_of_isChartLift hCy hL _ c.C.monomial (toQuotient_prod_pow_eq_mk c).symm]
    obtain ⟨W, hW⟩ := exists_unit_formalExpansion_monomial_eq_teichmuller_mul hL.2.1 hGG
    have e := congrArg MvPowerSeries.constantCoeff hW
    rw [hGG.1, map_mul, SchwarzLemmaLinearPart.constantCoeff_algebraMap] at e
    have hu : IsUnit (MvPowerSeries.constantCoeff (W : MvPowerSeries (Fin c.n) (WittVector p O))) := W.isUnit.map _
    have hN := ChartDistanceProperties.untiltNormIsValuation Vp _ hd
    rw [e, hN.2.1, hN.1, hN.2.2.2.2.2.2.2.2.2.1 _ hu, mul_one]
  have hle : ∀ g ∈ π x, P.seminorm g ≤ P.seminorm gen := by
    intro g hg
    rw [hπx] at hg
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hg
    rw [← hr, Subalgebra.smul_def, smul_eq_mul, valuation_mul hCy P (hcx.1 r.2) (hcx.1 hgx)]
    exact mul_le_of_le_one_left (valuation_nonneg P _) (hcx.2 r r.2).1
  have hmem : gen ∈ π x := by rw [hπx]; exact Submodule.subset_span rfl
  refine ⟨le_antisymm ?_ ?_, hπx, hgx⟩
  · rw [← hval]
    exact le_csSup ⟨P.seminorm gen, by rintro y ⟨g, hg, rfl⟩; exact hle g hg⟩ ⟨gen, hmem, rfl⟩
  · rw [← hval]
    exact Real.sSup_le (by rintro y ⟨g, hg, rfl⟩; exact hle g hg) (valuation_nonneg P _)

theorem linearTermLeOnLifts_of_mem_boundaryMonoid (hCy : UntiltFieldIsValued Vp) {x : Subalgebra Λ K} {P : UntiltPoint Vp Λ K t} (hcx : IsCenter P x) {m : K}
    (hm : m ∈ boundaryMonoid π x) : LinearTermLeOnLifts π U hCy x P (max (P.seminorm m) (boundaryNormAt π x P)) m := by
  refine ⟨hm.1, le_max_left _ _, fun c j τ J hL hGG hd hx => ?_⟩
  obtain ⟨a, b, a', b', ra, rb, hb, e⟩ := exists_isChartRepresentative_mul_eq_of_mem hCy hd hx hm.1
  have hm' : m ∈ boundaryMonoid π (localizationAt c.A (openUnitBallIdeal hCy hd c.A (residueOfChart Vp c j))) := by rw [hx]; exact hm
  have h := linearPartNorm_le_max_of_mem_boundaryMonoid hCy hL hGG hd hm' ra rb e hb
  have hb1 := untiltNorm_eq_one_of_not_mem_openUnitBallIdeal hCy hd rb hb
  have h' : (linearPartNorm Vp (j (c.C.definingEquation p)) (J a) : ℝ) ≤
      max (untiltNorm Vp (j (c.C.definingEquation p)) (j a) : ℝ) (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := by exact_mod_cast h
  rw [untiltNorm_eq_seminorm_of_mul_eq hCy hL hcx hm.1 ra rb hb1 e, (boundaryNormAt_eq_and_eq_spanIn_monomial hCy hL hGG hd hx hcx).1] at h'
  exact ⟨a, b, a', b', ra, rb, hb1, e, h'⟩

theorem linearTermLeOnLifts_mul_of_mem_nonUnitsIn (hCy : UntiltFieldIsValued Vp) {x : Subalgebra Λ K} {P : UntiltPoint Vp Λ K t} (hcx : IsCenter P x) {h h' : K}
    (hh : h ∈ nonUnitsIn x) (hh' : h' ∈ nonUnitsIn x) : LinearTermLeOnLifts π U hCy x P (max (P.seminorm h) (P.seminorm h')) (h * h') := by
  have h1' := (hcx.2 h' hh'.1).1
  refine linearTermLeOnLifts_mul hCy hcx (linearTermLeOnLifts_one_of_mem hCy hcx hh.1) (linearTermLeOnLifts_one_of_mem hCy hcx hh'.1) ?_ ?_ ?_
  · rw [valuation_mul hCy P (hcx.1 hh.1) (hcx.1 hh'.1)]
    exact (mul_le_of_le_one_right (valuation_nonneg P h) h1').trans (le_max_left _ _)
  · rw [mul_one]; exact le_max_left _ _
  · rw [one_mul]; exact le_max_right _ _

theorem seminorm_lt_one_of_mem_nonUnitsIn {x : Subalgebra Λ K} {P : UntiltPoint Vp Λ K t} (hcx : IsCenter P x) {h : K} (hh : h ∈ nonUnitsIn x) : P.seminorm h < 1 :=
  ((hcx.2 h hh.1).2).2 hh.2

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LinearPartNorm
