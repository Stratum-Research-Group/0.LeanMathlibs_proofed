import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedExpansionOfKernel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.NaturalLiftPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.KernelOfBoundaryReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u

theorem monomial_not_mem_span_definingEquation {p n : ℕ} [Fact p.Prime] {S : Type u} [CommRing S] (C : StrictLogChart p n S)
    (hd : IsDomain (S ⧸ Ideal.span {(p : S)})) : C.monomial ∉ Ideal.span {C.definingEquation p} := fun h => by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  rw [StrictLogChart.definingEquation] at hc
  have hx : Ideal.Quotient.mk (Ideal.span {(p : S)}) C.monomial ≠ 0 := by
    rw [StrictLogChart.monomial, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by
      rw [map_pow]; exact pow_ne_zero _ (UniversalQuotientRing.mk_coord_ne_zero C i)
  have h1 : C.monomial * (1 + c * C.g) ∈ Ideal.span {(p : S)} :=
    Ideal.mem_span_singleton'.2 ⟨c, by linear_combination hc⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, mul_eq_zero, or_iff_right hx,
    Ideal.Quotient.eq_zero_iff_mem] at h1
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 h1
  have h2 : C.monomial * e = c := C.fpair.1 (by
    show (p : S) * (C.monomial * e) = p * c
    linear_combination C.monomial * he - hc)
  have h3 : (1 : S) ∈ Ideal.span {(p : S), C.monomial} :=
    Ideal.mem_span_pair.2 ⟨e, -(e * C.g), by linear_combination he - C.g * h2⟩
  haveI : IsAdicComplete (Ideal.span {(p : S), C.monomial}) S := C.complete
  have h4 := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ h3) (-1)
  rw [one_mul, neg_add_cancel, isUnit_zero_iff] at h4
  exact hx (by rw [← mul_one C.monomial, ← h4, mul_zero, map_zero])

theorem kerLeKerReduction_of_isDomain_quotient {Λ K K' κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
    [Algebra K K'] [IsScalarTower Λ K K'] [FaithfulSMul Λ K] [FaithfulSMul Λ K'] {p : ℕ} [Fact p.Prime] [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ}
    {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s t φ) (F₀ : InvertibleBoundaryVariety Λ K 0 p t) {l : ℕ}
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') {V : PointSpace Λ K'} (c : ZariskiChart p (pullback X'.F.X X'.F.π) V)
    (hd : IsDomain (c.S ⧸ Ideal.span {(p : c.S)})) : KerLeKerReduction red c := by
  have hsc := PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase (FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hB) F₀.algebraMap_mem_boundaryIdeal X'
  refine kerLeKerReductionOfBoundary (p := p) Λ κ red t K' (pullback X'.F.X X'.F.π) (spec c.A) { c with sub := subset_rfl }
    ⟨hB.red_surj, hB.red_ker.trans hB.maxl⟩ fun R hR i => ?_
  by_cases h : ∃ R₀ ∈ X'.F.X, Dominates R R₀
  · obtain ⟨R₀, h0, hd0⟩ := h
    exact Submodule.subset_span ⟨R₀, h0, hd0, hsc R₀ h0 i⟩
  · exfalso
    have h1 : ((∏ i, c.xA i ^ c.C.α i : c.A) : K') ∈ pullback X'.F.X X'.F.π R := by
      rw [c.pi R hR]; exact Submodule.subset_span rfl
    have h2 : ((∏ i, c.xA i ^ c.C.α i : c.A) : K') = 0 :=
      (Submodule.span_le.2 (by rintro f ⟨R₀, h0, hd0, -⟩; exact absurd ⟨R₀, h0, hd0⟩ h) :
        _ ≤ (⊥ : Submodule R K')) h1
    have h3 := congrArg c.fch.ι (Subtype.ext h2 : (∏ i, c.xA i ^ c.C.α i : c.A) = 0)
    simp only [map_prod, map_pow, c.hx, map_zero] at h3
    refine monomial_not_mem_span_definingEquation c.C hd (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    simpa only [StrictLogChart.monomial, map_prod, map_pow] using h3

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
