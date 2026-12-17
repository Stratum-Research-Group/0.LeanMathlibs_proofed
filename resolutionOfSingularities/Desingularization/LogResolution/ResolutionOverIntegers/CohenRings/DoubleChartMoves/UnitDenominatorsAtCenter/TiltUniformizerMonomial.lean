import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TeichmullerModIdeal
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondingLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem map_prod_coord_pow_eq_tiltUniformizer (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (φ : D.Rb →+* O) (τ : D.S →+* O)
    (hτ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.AgreesModP D φ τ) :
    τ (∏ i, D.C.coord i ^ D.C.α i) = φ D.πRb :=
  hτ D.πRb _ D.hπb.symm

theorem boundaryMonomialAt_eq_tiltUniformizer (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (φ : D.Rb →+* O) (τ : D.S →+* O)
    (hτ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.AgreesModP D φ τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D.C τ = φ D.πRb := by
  rw [← map_prod_coord_pow_eq_tiltUniformizer D φ τ hτ, map_prod]; simp only [map_pow]; rfl

variable {mt : ℕ} {t : Fin mt → Λ}

theorem span_eq_and_sub_teichmuller_mem_and_p_mem (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (P : UntiltPoint V Λ K t)
    (j : D.S →+* WittVector p O)
    (τ : D.S →+* O) (φ : D.Rb →+* O) (hL : D.IsChartLift V P j) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds V D.C j τ)
    (hτ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.AgreesModP D φ τ) :
    Ideal.span ({WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D.C τ), j (D.C.definingEquation p)} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O)) ∧
    (∀ s, j s - WittVector.teichmuller p (τ s) ∈
      Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O))) ∧
    (p : WittVector p O) ∈
      Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O)) := by
  obtain ⟨-, -, -, hsp, -⟩ := hL
  have hc : Ideal.span ({WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D.C τ), j (D.C.definingEquation p)} :
      Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O)) := by
    rw [boundaryMonomialAt_eq_tiltUniformizer D φ τ hτ]; exact span_pair_eq_of_span_singleton_eq hsp
  have hb : ∀ s, j s - WittVector.teichmuller p (τ s) ∈
      Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O)) :=
    fun s => hc ▸ hC.2.2 s
  refine ⟨hc, hb, ?_⟩
  have h1 : j (D.C.definingEquation p) ∈
      Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O)) :=
    hc ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have h2 : j (∏ i, D.C.coord i ^ D.C.α i) ∈
      Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O)) := by
    have h3 := hb (∏ i, D.C.coord i ^ D.C.α i)
    rw [map_prod_coord_pow_eq_tiltUniformizer D φ τ hτ] at h3
    have h4 : WittVector.teichmuller p (φ D.πRb) ∈
        Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O)) :=
      Ideal.subset_span (Set.mem_insert _ _)
    simpa using Ideal.add_mem _ h3 h4
  have e : (p : WittVector p O) = j (D.C.definingEquation p) + j (∏ i, D.C.coord i ^ D.C.α i) * j D.C.g := by
    rw [StrictLogChart.definingEquation, StrictLogChart.monomial, map_sub, map_mul, map_natCast]; ring
  rw [e]
  exact Ideal.add_mem _ h1 (Ideal.mul_mem_right _ _ h2)

theorem teichmullerModIdeal_eq_of_sub_mem_span (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (φ : D.Rb →+* O) (τ : D.S →+* O)
    (hτ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.AgreesModP D φ τ)
    (I : Ideal (WittVector p O)) (hp : (p : WittVector p O) ∈ I)
    (hϖ : WittVector.teichmuller p (φ D.πRb) ∈ I) (b : D.Rb) (s s' : D.S)
    (hs' : D.ιb b = Ideal.Quotient.mk _ s')
    (hss : s - s' ∈ Ideal.span ({(p : D.S), ∏ i, D.C.coord i ^ D.C.α i} : Set D.S)) :
    teichmullerModIdeal I hp (τ s) = teichmullerModIdeal I hp (φ b) := by
  obtain ⟨c, hc⟩ := exists_map_eq_add_mul_of_sub_mem_span τ hss
  rw [hc, map_add, map_mul, hτ b s' hs'.symm, map_prod_coord_pow_eq_tiltUniformizer D φ τ hτ, teichmullerModIdeal_apply I hp (φ D.πRb),
    Ideal.Quotient.eq_zero_iff_mem.2 hϖ, zero_mul, add_zero]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondingLift
