import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.UntiltFieldNorm
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondingLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}

theorem mem_affineRing_of_eq_adjoinInverse {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ TD.Kh kb TD.Kb} {g : TD.Kh}
    (hR : D.R = adjoinInverse TD.AA g) (a : TD.AA) : (a : TD.Kh) ∈ D.R := by
  rw [hR]; exact mem_adjoinInverse_of_mem a.2

theorem mem_tiltAffineRing_of_eq_adjoinInverse {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ TD.Kh kb TD.Kb} {g : TD.Kb}
    (hR : D.Rb = adjoinInverse TD.AAb g) (a : TD.AAb) : (a : TD.Kb) ∈ D.Rb := by
  rw [hR]; exact mem_adjoinInverse_of_mem a.2

theorem isUnit_map_of_tiltAffineRing_eq_adjoinInverse {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ TD.Kh kb TD.Kb}
    (hb' : TD.AAb) (hne : (hb' : TD.Kb) ≠ 0) (hRb' : D'.Rb = adjoinInverse TD.AAb (hb' : TD.Kb)) (φ' : D'.Rb →+* O) :
    IsUnit (φ' ⟨hb', mem_tiltAffineRing_of_eq_adjoinInverse hRb' hb'⟩) := by
  have hinv : (hb' : TD.Kb)⁻¹ ∈ D'.Rb := by rw [hRb']; exact inv_mem_adjoinInverse _ _
  refine isUnit_iff_exists_inv.2 ⟨φ' ⟨_, hinv⟩, ?_⟩
  rw [← map_mul, ← map_one φ']
  congr 1
  exact Subtype.ext (by simp [hne])

theorem mk_lift_eq_teichmullerModIdeal (TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV) (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ TD.Kh kb TD.Kb)
    (hD : D ∈ TD.T.ch) (hD' : D' ∈ TD.T.ch) {g g' : TD.Kh} {hb hb' : TD.Kb}
    (hR : D.R = adjoinInverse TD.AA g) (hR' : D'.R = adjoinInverse TD.AA g')
    (hRb : D.Rb = adjoinInverse TD.AAb hb) (hRb' : D'.Rb = adjoinInverse TD.AAb hb')
    (φ : D.Rb →+* O) (φ' : D'.Rb →+* O) (hag : ∀ (x : D.Rb) (x' : D'.Rb), (x : TD.Kb) = (x' : TD.Kb) → φ x = φ' x')
    (τ : D.S →+* O) (P : UntiltPoint Vp Λ TD.Kh t) (j : D.S →+* WittVector p O) (hτ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.AgreesModP D φ τ) (hL : D.IsChartLift Vp P j)
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D.C j τ) (τ' : D'.S →+* O) (hτ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.AgreesModP D' φ' τ') (hϖ' : φ' D'.πRb = φ D.πRb)
    (j0 : D'.S →+* WittVector p O) (hj0 : D'.IsChartLift Vp P j0)
    (hp : (p : WittVector p O) ∈ Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O))) (a : TD.AA) (sa : D'.S)
    (hsa : D'.ι ⟨a, mem_affineRing_of_eq_adjoinInverse hR' a⟩ = Ideal.Quotient.mk _ sa) :
    Ideal.Quotient.mk (Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O))) (j0 sa) =
      teichmullerModIdeal (Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O))) hp (τ' sa) := by
  have hκc := fun (D : DoubleChart p Λ TD.Kh kb TD.Kb) (hD : D ∈ TD.T.ch) => ReductionModUniformizer.sub_mem_span_prime_prod_of_reduction_eq (TD := TD) hD
  obtain ⟨b, hbq⟩ := Ideal.Quotient.mk_surjective (TD.residueEquiv (Ideal.Quotient.mk _ a))
  obtain ⟨sD, hsD⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨a, mem_affineRing_of_eq_adjoinInverse hR a⟩)
  obtain ⟨sD', hsD'⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨b, mem_tiltAffineRing_of_eq_adjoinInverse hRb b⟩)
  obtain ⟨sb', hsb'⟩ := Ideal.Quotient.mk_surjective (D'.ιb ⟨b, mem_tiltAffineRing_of_eq_adjoinInverse hRb' b⟩)
  have h1 := hκc D hD a b ⟨a, mem_affineRing_of_eq_adjoinInverse hR a⟩ ⟨b, mem_tiltAffineRing_of_eq_adjoinInverse hRb b⟩ sD sD' hbq.symm rfl rfl hsD.symm hsD'.symm
  have h2 := hκc D' hD' a b ⟨a, mem_affineRing_of_eq_adjoinInverse hR' a⟩ ⟨b, mem_tiltAffineRing_of_eq_adjoinInverse hRb' b⟩ sa sb' hbq.symm rfl rfl hsa hsb'.symm
  obtain ⟨-, hbj, -⟩ := span_eq_and_sub_teichmuller_mem_and_p_mem Vp D P j τ φ hL hC hτ
  have hϖI : WittVector.teichmuller p (φ D.πRb) ∈
      Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O)) :=
    Ideal.subset_span (Set.mem_insert _ _)
  have q1 := teichmullerModIdeal_eq_of_sub_mem_span D φ τ hτ _ hp hϖI ⟨b, mem_tiltAffineRing_of_eq_adjoinInverse hRb b⟩ sD sD' hsD'.symm h1
  have q2 := teichmullerModIdeal_eq_of_sub_mem_span D' φ' τ' hτ' _ hp (by rw [hϖ']; exact hϖI) ⟨b, mem_tiltAffineRing_of_eq_adjoinInverse hRb' b⟩ sa sb' hsb'.symm h2
  have q3 : φ ⟨b, mem_tiltAffineRing_of_eq_adjoinInverse hRb b⟩ = φ' ⟨b, mem_tiltAffineRing_of_eq_adjoinInverse hRb' b⟩ := hag _ _ rfl
  obtain ⟨hsub, -, -, -, hη⟩ := hL
  obtain ⟨hsub0, -, -, -, hη0⟩ := hj0
  have e1 := hη ⟨a, mem_affineRing_of_eq_adjoinInverse hR a⟩ sD hsD
  have e2 := hη0 ⟨a, mem_affineRing_of_eq_adjoinInverse hR' a⟩ sa hsa.symm
  have e3 : Ideal.Quotient.mk (Ideal.span {P.ξ}) (j0 sa) = Ideal.Quotient.mk (Ideal.span {P.ξ}) (j sD) :=
    IsFractionRing.injective (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (e2.symm.trans e1)
  have hξI : Ideal.span {P.ξ} ≤
      Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O)) :=
    Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have e4 : j0 sa - j sD ∈
      Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O)) :=
    hξI (Ideal.Quotient.eq.1 e3)
  have c1 : Ideal.Quotient.mk (Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O))) (j0 sa) =
      Ideal.Quotient.mk (Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O))) (j sD) :=
    Ideal.Quotient.eq.2 e4
  have c2 : Ideal.Quotient.mk (Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O))) (j sD) =
      teichmullerModIdeal _ hp (τ sD) := by
    rw [teichmullerModIdeal_apply]; exact Ideal.Quotient.eq.2 (hbj sD)
  rw [c1, c2, q1, q3, q2]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondingLift
