import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.DefiningQuotientInjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CompletionIdealRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData

open AddMonoidAlgebra

universe u

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S}
  {R : Type u} [CommRing R] {πI : Ideal R} {E : ChartOfAffine C R πI}
  {G : Type} [AddCommGroup G] [DecidableEq G]
  {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] {𝒜 : G → σ} [GradedRing 𝒜]

variable (E G 𝒜) in
structure HomogeneousChartDataWithCofactor extends HomogeneousChartData E G 𝒜 where
  gR : R
  gw : G
  hgR : gR ∈ 𝒜 gw
  hgw : gw + ∑ i, C.α i • wt i = 0
  hg : E.ι gR = Ideal.Quotient.mk _ C.g

variable (H : HomogeneousChartDataWithCofactor E G 𝒜)

theorem exists_homogeneous_lift_cofactor : ∃ s ∈ homogeneousPiece H.toHomogeneousChartData H.gw, Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) s =
    Ideal.Quotient.mk _ C.g := by
  obtain ⟨s, hs, h⟩ := exists_homogeneousPiece_lift H.toHomogeneousChartData H.hgR
  exact ⟨s, hs, h.trans H.hg⟩

def homogeneousCofactor : S := Classical.choose (exists_homogeneous_lift_cofactor H)

theorem homogeneousCofactor_mem : homogeneousCofactor H ∈ homogeneousPiece H.toHomogeneousChartData H.gw := (Classical.choose_spec (exists_homogeneous_lift_cofactor H)).1

theorem mk_homogeneousCofactor : Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) (homogeneousCofactor H) = Ideal.Quotient.mk _ C.g :=
  (Classical.choose_spec (exists_homogeneous_lift_cofactor H)).2

def homogeneousCofactorChart : StrictLogChart p n S := { C with g := homogeneousCofactor H }

theorem span_homogeneousCofactorChart_definingEquation : Ideal.span {(homogeneousCofactorChart H).definingEquation p} = Ideal.span {C.definingEquation p} := by
  have h1 : homogeneousCofactor H - C.g ∈ Ideal.span {C.definingEquation p} := Ideal.Quotient.eq.1 (mk_homogeneousCofactor H)
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 h1
  have h2 : (homogeneousCofactorChart H).definingEquation p = C.definingEquation p * (1 + C.monomial * (-e)) := by
    show (p : S) - C.monomial * homogeneousCofactor H = _
    have : homogeneousCofactor H = C.g + e * C.definingEquation p := by rw [he]; ring
    rw [this]; unfold StrictLogChart.definingEquation; ring
  have := isAdicComplete_completionIdeal (C := C)
  have hu : IsUnit (C.monomial * (-e) + 1) :=
    Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot C.completionIdeal (monomial_mem_completionIdeal C)) _
  rw [h2, add_comm, Ideal.span_singleton_mul_right_unit hu]

theorem homogeneousCofactorChart_definingEquation_mem : (homogeneousCofactorChart H).definingEquation p ∈ homogeneousPiece H.toHomogeneousChartData 0 := by
  rw [mem_homogeneousPiece_iff_forall_mk_mem_weightPiece]
  intro N
  haveI : SetLike.GradedMonoid (fun l => weightPiece (quotientCoaction H.toHomogeneousChartData N) l) :=
    { one_mem := one_mem_weightPiece _, mul_mem := fun _ _ _ _ ha hb => mul_mem_weightPiece _ ha hb }
  have hx : Ideal.Quotient.mk (C.completionIdeal ^ N) C.monomial ∈ weightPiece (quotientCoaction H.toHomogeneousChartData N) (∑ i, C.α i • H.wt i) := by
    simp only [StrictLogChart.monomial, map_prod, map_pow]
    exact SetLike.prod_pow_mem_graded _ _ _ _ (fun i _ => (mem_homogeneousPiece_iff_forall_mk_mem_weightPiece H.toHomogeneousChartData).1 (coord_mem_homogeneousPiece H.toHomogeneousChartData i) N)
  have hp0 : (Ideal.Quotient.mk (C.completionIdeal ^ N) (p : S)) ∈ weightPiece (quotientCoaction H.toHomogeneousChartData N) 0 := by
    rw [mem_weightPiece_iff, map_natCast, map_natCast]; rfl
  have hg := (mem_homogeneousPiece_iff_forall_mk_mem_weightPiece H.toHomogeneousChartData).1 (homogeneousCofactor_mem H) N
  have hm := mul_mem_weightPiece _ hx hg
  rw [add_comm, H.hgw] at hm
  show Ideal.Quotient.mk (C.completionIdeal ^ N) ((p : S) - C.monomial * homogeneousCofactor H) ∈ _
  rw [map_sub, map_mul]
  exact sub_mem hp0 hm

def homogeneousCofactorChartOfAffine : ChartOfAffine (homogeneousCofactorChart H) R πI where
  ι := (Ideal.Quotient.factor (le_of_eq (span_homogeneousCofactorChart_definingEquation H).symm)).comp E.ι
  hπ := by
    rw [← Ideal.map_map, E.hπ, Ideal.map_span, Set.image_singleton]
    rfl
  modπ := fun m => by
    refine ⟨fun s => ?_, fun r ⟨y, hy⟩ => ?_⟩
    · obtain ⟨r, y, h⟩ := (E.modπ m).1 s
      refine ⟨r, y, ?_⟩
      have := congrArg (Ideal.Quotient.factor (le_of_eq (span_homogeneousCofactorChart_definingEquation H).symm)) h
      rw [map_sub] at this
      exact this
    · refine (E.modπ m).2 r ⟨y, ?_⟩
      have := congrArg (Ideal.Quotient.factor (le_of_eq (span_homogeneousCofactorChart_definingEquation H))) hy
      obtain ⟨s0, hs0⟩ := Ideal.Quotient.mk_surjective (E.ι r)
      simp only [RingHom.comp_apply, ← hs0] at this
      rw [← hs0]
      exact this

theorem homogeneousCofactorChartOfAffine_toQuotient (r : R) (s : S) (h : E.ι r = Ideal.Quotient.mk _ s) :
    (homogeneousCofactorChartOfAffine H).ι r = Ideal.Quotient.mk _ s := by
  show Ideal.Quotient.factor (le_of_eq (span_homogeneousCofactorChart_definingEquation H).symm) (E.ι r) = _
  rw [h]; rfl

end

end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
