import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.AffineRingAdjoinInverse
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondingLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}

theorem exists_isChartLift_of_corresponds (TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV) (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ TD.Kh kb TD.Kb)
    (hD : D ∈ TD.T.ch) (hD' : D' ∈ TD.T.ch) {g : TD.Kh} (g' : TD.AA) (hb' : TD.AAb) {hb : TD.Kb}
    (hb'ne : (hb' : TD.Kb) ≠ 0)
    (hR : D.R = adjoinInverse TD.AA g) (hR' : D'.R = adjoinInverse TD.AA (g' : TD.Kh))
    (hRb : D.Rb = adjoinInverse TD.AAb hb) (hRb' : D'.Rb = adjoinInverse TD.AAb (hb' : TD.Kb))
    (hκ' : TD.residueEquiv (Ideal.Quotient.mk _ g') = Ideal.Quotient.mk _ hb')
    (φ : D.Rb →+* O) (φ' : D'.Rb →+* O) (hag : ∀ (x : D.Rb) (x' : D'.Rb), (x : TD.Kb) = (x' : TD.Kb) → φ x = φ' x')
    (hφ1 : Vp.v (φ D.πRb) < 1)
    (τ : D.S →+* O) (P : UntiltPoint Vp Λ TD.Kh t) (j : D.S →+* WittVector p O) (hτ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.AgreesModP D φ τ) (hL : D.IsChartLift Vp P j)
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D.C j τ) (hAC : MonicPolynomialsHaveRoots Vp) (hB : ExistsWittBase p red t) :
    ∃ j0 : D'.S →+* WittVector p O, D'.IsChartLift Vp P j0 := by
  have hκc := fun (D : DoubleChart p Λ TD.Kh kb TD.Kb) (hD : D ∈ TD.T.ch) => ReductionModUniformizer.sub_mem_span_prime_prod_of_reduction_eq (TD := TD) hD
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨g', mem_affineRing_of_eq_adjoinInverse hR g'⟩)
  obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨hb', mem_tiltAffineRing_of_eq_adjoinInverse hRb hb'⟩)
  have hss := hκc D hD g' hb' ⟨g', mem_affineRing_of_eq_adjoinInverse hR g'⟩ ⟨hb', mem_tiltAffineRing_of_eq_adjoinInverse hRb hb'⟩ s s' hκ' rfl rfl hs.symm hs'.symm
  have hu : IsUnit (φ ⟨hb', mem_tiltAffineRing_of_eq_adjoinInverse hRb hb'⟩) := by
    rw [hag _ ⟨hb', mem_tiltAffineRing_of_eq_adjoinInverse hRb' hb'⟩ rfl]; exact isUnit_map_of_tiltAffineRing_eq_adjoinInverse hb' hb'ne hRb' φ'
  have hg1 := untiltFieldNorm_eq_one_of_isUnit Vp D P j τ φ hL hC hτ hφ1 ⟨g', mem_affineRing_of_eq_adjoinInverse hR g'⟩ ⟨hb', mem_tiltAffineRing_of_eq_adjoinInverse hRb hb'⟩ s s' hs.symm hs'.symm
    hss hu
  have hsub' := untiltFieldNorm_le_one_on_adjoinInverse Vp P TD.AA (g' : TD.Kh) (fun a ha => untiltFieldNorm_le_one_of_isChartLift Vp D P j hL ⟨a, mem_affineRing_of_eq_adjoinInverse hR ⟨a, ha⟩⟩) hg1
  have hin : ∀ y : D'.R, (y : TD.Kh) ∈ adjoinInverse TD.AA (g' : TD.Kh) := fun y => by rw [← hR']; exact y.2
  have hπeq : ((D'.πR : D'.R) : TD.Kh) = ((D.πR : D.R) : TD.Kh) := by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.uniformizer_eq_prod_coord_pow hD', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.uniformizer_eq_prod_coord_pow hD]
  obtain ⟨hπR, h0, h1⟩ := untiltFieldNorm_uniformizer_pos_lt_one Vp D P j hL
  obtain ⟨_, _, e, s₀, φ₀, hW⟩ := hB
  refine existsChartLiftOfUntiltPoint_of_frobeniusLiftBase Vp Λ TD.Kh kb TD.Kb hW hAC red D' P (ReductionModUniformizer.compatibleReduction_of_mem hD')
    (fun y => (hsub' _ (hin y)).1) (fun y => ?_) ?_ ?_
  · obtain ⟨h, h'⟩ := hsub' _ (hin y)
    rw [UntiltPoint.seminorm, dif_pos h]; exact_mod_cast h'
  · rw [hπeq, UntiltPoint.seminorm, dif_pos hπR]; exact_mod_cast h0
  · rw [hπeq, UntiltPoint.seminorm, dif_pos hπR]; exact_mod_cast h1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondingLift
