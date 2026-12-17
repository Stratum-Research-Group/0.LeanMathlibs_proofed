import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RegularQuotientToricModel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AssociatedGradedDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ExposedFaces
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace FlatToricModelOfRegularQuotient
open IsLocalRing

section
variable {O : Type u} [CommRing O] {M : Type v} [AddCommMonoid M]

theorem degreeGeIdeal_eq_weightIdeal (χ : Multiplicative M →* O) (lam : M →+ ℕ) (s : ℕ) :
    degreeGeIdeal χ lam s = LogRegularToricCharts.WeightFiltrationGraded.weightIdeal χ lam s := rfl

theorem nonzeroMonomialIdeal_eq (χ : Multiplicative M →* O) : nonzeroMonomialIdeal χ = LogRegularToricCharts.WeightFiltrationGraded.nonzeroMonomialIdeal χ := rfl

theorem isGradedInjectiveOn_univ_of_injective (χ : Multiplicative M →* O) (lam : M →+ ℕ) (hlam : ∀ q, lam q = 0 → q = 0)
    (hinj : Function.Injective (LogRegularToricCharts.WeightFiltrationGraded.monoidAlgebraToAssociatedGraded χ lam)) : IsGradedInjectiveOn χ lam Set.univ := by
  classical
  intro s c hc hmem q
  have hF : monomialSum χ c ∈ (LogRegularToricCharts.WeightFiltrationGraded.weightFiltration χ lam).F s := monomialSum_mem_degreeGeIdeal χ lam c (fun q hq => (hc q hq).1.ge)
  have h0 := (LogRegularToricCharts.WeightFiltrationGraded.reesToAssociatedGraded_reesMonomial_eq_zero_iff χ lam s _ hF).2 hmem
  set x : AddMonoidAlgebra (O ⧸ (LogRegularToricCharts.WeightFiltrationGraded.weightFiltration χ lam).F 1) M :=
    ∑ q ∈ c.support, AddMonoidAlgebra.single q (Ideal.Quotient.mk _ (c q)) with hx
  have key : LogRegularToricCharts.WeightFiltrationGraded.monoidAlgebraToAssociatedGraded χ lam x = LogRegularToricCharts.WeightFiltrationGraded.reesToAssociatedGraded χ lam (LogRegularToricCharts.WeightFiltrationGraded.reesMonomial χ lam s _ hF) := by
    rw [hx, (LogRegularToricCharts.WeightFiltrationGraded.monoidAlgebraToAssociatedGraded χ lam).map_finsetSum]
    simp only [LogRegularToricCharts.WeightFiltrationGraded.monoidAlgebraToAssociatedGraded_single]
    rw [← (LogRegularToricCharts.WeightFiltrationGraded.reesToAssociatedGraded χ lam).map_finsetSum]
    congr 1
    apply Subtype.ext
    simp only [LogRegularToricCharts.WeightFiltrationGraded.reesMonomial, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul,
      Subalgebra.coe_algebraMap, LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    unfold monomialSum Finsupp.sum
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(hc q hq).1, map_mul, mul_assoc]
  rw [h0, ← map_zero (LogRegularToricCharts.WeightFiltrationGraded.monoidAlgebraToAssociatedGraded χ lam)] at key
  have hx0 := hinj key
  have hq : (x.coeff q) = 0 := by rw [hx0]; rfl
  rw [hx, AddMonoidAlgebra.coeff_sum] at hq
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply] at hq
  rw [Finset.sum_ite_eq'] at hq
  split_ifs at hq with hqs
  · rw [Ideal.Quotient.eq_zero_iff_mem] at hq
    change c q ∈ LogRegularToricCharts.WeightFiltrationGraded.weightIdeal χ lam 1 at hq
    rwa [LogRegularToricCharts.WeightFiltrationGraded.weightIdeal_one_eq_nonzeroMonomialIdeal χ lam hlam] at hq
  · rw [Finsupp.notMem_support_iff.mp hqs]; exact Ideal.zero_mem _

end

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

theorem exists_grading_eq_zero_imp_of_isSharp {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (hQ : Q.FG) (hs : IsSharp Q) :
    ∃ lam : Q →+ ℕ, ∀ q, lam q = 0 → q = 0 := by
  obtain ⟨l, hl⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.exists_functional_exposing_face Q hQ {0} rfl (fun a ha b hb => by
    simp only [Set.mem_singleton_iff]
    constructor
    · intro h
      have hb' : b = -a := eq_neg_of_add_eq_zero_right h
      have ha0 : a = 0 := hs a ha (hb' ▸ hb)
      exact ⟨ha0, by rw [hb', ha0, neg_zero]⟩
    · rintro ⟨rfl, rfl⟩; simp)
  refine ⟨{ toFun := fun q => (l q).toNat, map_zero' := by simp, map_add' := fun a b => ?_ }, fun q hq => ?_⟩
  · have := (hl a a.2).1; have := (hl b b.2).1
    simp only [AddSubmonoid.coe_add, map_add]; omega
  · have h0 := (hl q q.2).1
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hq
    exact Subtype.ext ((hl q q.2).2.mp (by omega))

theorem spanFinrank_eq_of_isToric {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (ht : IsToric Q) : LogRegularToricCharts.MonoidAlgebraDimension.spanFinrank Q = r := by
  have h : Submodule.span ℤ (Q : Set (Fin r → ℤ)) = ⊤ := by
    apply Submodule.toAddSubgroup_injective
    rw [Submodule.span_int_eq_addSubgroupClosure, ht.2.2]; rfl
  unfold LogRegularToricCharts.MonoidAlgebraDimension.spanFinrank; rw [h, finrank_top, Module.finrank_fin_fun]

theorem exists_isGradedInjectiveOn_of_isRegularLocalRing_quotient (hbb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension.KrullDimAssociatedGradedEq.{u}) {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (χ : Multiplicative Q →* O) (ht : IsToric Q) (hs : IsSharp Q)
    (haa : nonzeroMonomialIdeal χ ≤ maximalIdeal O) (hreg : IsRegularLocalRing (O ⧸ nonzeroMonomialIdeal χ))
    (hdim : ringKrullDim O = (r : WithBot ℕ∞) + ringKrullDim (O ⧸ nonzeroMonomialIdeal χ)) :
    ∃ lam : Q →+ ℕ, (∀ q, lam q = 0 → q = 0) ∧ IsGradedInjectiveOn χ lam Set.univ := by
  obtain ⟨lam, hlam⟩ := exists_grading_eq_zero_imp_of_isSharp Q ht.1 hs
  have e : (LogRegularToricCharts.WeightFiltrationGraded.weightFiltration χ lam).F 1 = nonzeroMonomialIdeal χ := LogRegularToricCharts.WeightFiltrationGraded.weightIdeal_one_eq_nonzeroMonomialIdeal χ lam hlam
  have : IsDomain (O ⧸ (LogRegularToricCharts.WeightFiltrationGraded.weightFiltration χ lam).F 1) := by
    rw [e]; exact Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  have hχ : ∀ q : Q, q ≠ 0 → χ (Multiplicative.ofAdd q) ∈ maximalIdeal O := fun q hq =>
    haa (Ideal.subset_span ⟨q, hq, rfl⟩)
  have hdim' : ringKrullDim O = ringKrullDim (O ⧸ (LogRegularToricCharts.WeightFiltrationGraded.weightFiltration χ lam).F 1) +
      (LogRegularToricCharts.MonoidAlgebraDimension.spanFinrank Q : WithBot ℕ∞) := by
    rw [e, spanFinrank_eq_of_isToric Q ht, hdim, add_comm]
  exact ⟨lam, hlam, isGradedInjectiveOn_univ_of_injective χ lam hlam (LogRegularToricCharts.WeightFiltrationGraded.bijective_monoidAlgebraToAssociatedGraded_of_dim_eq χ lam hbb ht.1 hlam hχ hdim').1⟩

end

end FlatToricModelOfRegularQuotient
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
