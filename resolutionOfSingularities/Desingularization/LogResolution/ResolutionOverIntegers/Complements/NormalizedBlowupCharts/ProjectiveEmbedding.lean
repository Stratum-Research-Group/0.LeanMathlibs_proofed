import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.BlowupChartPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DivisibleLocusDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace HomogeneousBoundaryIdeal
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {f g : K} (hf : IsUnitIn R f) (hg : IsUnitIn R g) : IsUnitIn R (f * g) :=
  ⟨R.mul_mem hf.1 hg.1, mul_ne_zero hf.2.1 hg.2.1, by rw [mul_inv]; exact R.mul_mem hf.2.2 hg.2.2⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨P, _, hP⟩ := h
  intro x hx
  rw [hP]
  exact Algebra.subset_adjoin (Or.inl hx)

theorem mul_mem_boundaryIdeal (F : EquivariantBoundaryVariety k K 0) {R : Subalgebra k K} (hR : R ∈ F.X) {g c : K} (hg : g ∈ F.π R)
    (hc : c ∈ R) : g * c ∈ F.π R := by
  obtain ⟨S0, _, _, hch, hX⟩ := F.var.1
  have hR' := hR
  rw [hX] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.mp hR'
  have hsub : spec A ⊆ F.X := by rw [hX]; exact Set.subset_biUnion_of_mem hA
  obtain ⟨T, _, _, _, hT⟩ := F.idl A (hch A hA) hsub
  rw [hT R hRA] at hg ⊢
  have := (Submodule.span R T).smul_mem (⟨c, hc⟩ : R) hg
  rw [mul_comm]
  exact this
end

section
variable {R S σ : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem aeval_const_mul_of_isHomogeneous {φ : MvPolynomial σ R} {e : ℕ} (hφ : φ.IsHomogeneous e) (t : S) (x : σ → S) :
    MvPolynomial.aeval (fun i => t * x i) φ = t ^ e * MvPolynomial.aeval x φ := by
  classical
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, MvPolynomial.aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : (∑ i ∈ m.support, m i) = e := by
    have := hφ (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum] at this
    simpa using this
  rw [Finsupp.prod, Finsupp.prod]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hw]; ring
end
end HomogeneousBoundaryIdeal

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
