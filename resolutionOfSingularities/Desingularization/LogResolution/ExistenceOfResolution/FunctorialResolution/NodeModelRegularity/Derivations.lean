import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRings
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.QuotientRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.Derivations
open IsLocalRing

universe u

section
section

section

variable {A : Type u} [CommRing A] (Q : Ideal A) [Q.IsPrime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.exists_not_mem_mul_mem_of_mem_map {I : Ideal A} {x : A}
    (h : algebraMap A (Localization.AtPrime Q) x ∈ I.map (algebraMap A (Localization.AtPrime Q))) :
    ∃ s : A, s ∉ Q ∧ s * x ∈ I := by
  obtain ⟨s, hs, hsx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl
    (Localization.AtPrime Q) I x).mp h
  exact ⟨s, hs, hsx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.maximalIdeal_sq_sup_map_eq (J : Ideal A) :
    maximalIdeal (Localization.AtPrime Q) ^ 2 ⊔ J.map (algebraMap A (Localization.AtPrime Q)) =
      (Q ^ 2 ⊔ J).map (algebraMap A (Localization.AtPrime Q)) := by
  rw [Ideal.map_sup, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.mem_map_of_mul_mem_of_not_mem {I : Ideal A} {s x : A} (hs : s ∉ Q) (h : s * x ∈ I) :
    algebraMap A (Localization.AtPrime Q) x ∈ I.map (algebraMap A (Localization.AtPrime Q)) := by
  have hu : IsUnit (algebraMap A (Localization.AtPrime Q) s) :=
    IsLocalization.map_units (Localization.AtPrime Q) (⟨s, hs⟩ : Q.primeCompl)
  have h2 := Ideal.mem_map_of_mem (algebraMap A (Localization.AtPrime Q)) h
  rw [map_mul] at h2
  obtain ⟨v, hv⟩ := hu
  have := Ideal.mul_mem_left _ (↑v⁻¹ : Localization.AtPrime Q) h2
  rwa [← hv, ← mul_assoc, Units.inv_mul, one_mul] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.not_mem_maximalIdeal_sq_sup_of_derivation (δ : A → A ⧸ Q) (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = Ideal.Quotient.mk Q a * δ b + Ideal.Quotient.mk Q b * δ a)
    (J : Ideal A) (hJ : ∀ j ∈ J, δ j = 0) {x : A} (hxQ : x ∈ Q) (hx : δ x ≠ 0) :
    algebraMap A (Localization.AtPrime Q) x ∉
      maximalIdeal (Localization.AtPrime Q) ^ 2 ⊔ J.map (algebraMap A (Localization.AtPrime Q)) := by
  intro h
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.maximalIdeal_sq_sup_map_eq] at h
  obtain ⟨s, hs, hsx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.exists_not_mem_mul_mem_of_mem_map Q h
  have hQ2 : ∀ y ∈ Q ^ 2, δ y = 0 := by
    intro y hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      rw [hmul, Ideal.Quotient.eq_zero_iff_mem.2 ha, Ideal.Quotient.eq_zero_iff_mem.2 hb]; ring
    · intro a b ha hb; rw [hadd, ha, hb, add_zero]
  have hsup : δ (s * x) = 0 := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hsx
    rw [← hab, hadd, hQ2 a ha, hJ b hb, add_zero]
  rw [hmul, Ideal.Quotient.eq_zero_iff_mem.2 hxQ, zero_mul, add_zero] at hsup
  have hs' : Ideal.Quotient.mk Q s ≠ 0 := fun h => hs (Ideal.Quotient.eq_zero_iff_mem.1 h)
  exact hx ((mul_eq_zero.1 hsup).resolve_left hs')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.mk_pderiv_mul {R : Type u} [CommRing R] {σ : Type*} (Q : Ideal (MvPolynomial σ R)) (i : σ)
    (a b : MvPolynomial σ R) :
    Ideal.Quotient.mk Q (MvPolynomial.pderiv i (a * b)) =
      Ideal.Quotient.mk Q a * Ideal.Quotient.mk Q (MvPolynomial.pderiv i b) +
        Ideal.Quotient.mk Q b * Ideal.Quotient.mk Q (MvPolynomial.pderiv i a) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.Derivations
