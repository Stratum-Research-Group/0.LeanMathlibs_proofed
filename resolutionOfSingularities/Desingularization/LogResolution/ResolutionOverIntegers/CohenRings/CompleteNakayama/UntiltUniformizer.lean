import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ReesConditionOnPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormWithTopPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltIntegralClosureOfNormBound
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

variable {p : ℕ} [Fact p.Prime]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem exists_p_eq_uniformizer_mul (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) : ∃ z : D.R, (p : D.R) = D.πR * z := by
  obtain ⟨z, hz⟩ := (D.modπ 1).2 (p : D.R) ⟨D.C.g, by
    rw [map_natCast, pow_one, ← map_natCast (Ideal.Quotient.mk _)]
    refine Ideal.Quotient.eq.2 ?_
    have hFF : (p : D.S) - D.C.monomial * D.C.g = D.C.definingEquation p := rfl
    rw [hFF]
    exact Ideal.mem_span_singleton_self _⟩
  refine ⟨z, ?_⟩
  rw [hz, pow_one]

theorem p_ne_zero [IsLocalRing Λ] [FaithfulSMul Λ K] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ}
    {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : (p : K) ≠ 0 := by
  intro h
  apply hB.p_ne_zero
  apply FaithfulSMul.algebraMap_injective Λ K
  rw [map_natCast, map_zero]
  exact h

theorem uniformizer_ne_zero [IsLocalRing Λ] [FaithfulSMul Λ K] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ}
    {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ)
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) : ((D.πR : D.R) : K) ≠ 0 := by
  intro h
  obtain ⟨z, hz⟩ := exists_p_eq_uniformizer_mul D
  apply p_ne_zero (K := K) hB
  have hc := congrArg (fun x : D.R => (x : K)) hz
  simp only [Subalgebra.coe_mul, h, zero_mul] at hc
  simpa using hc

theorem toFun_lt_one_of_not_isUnit (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (w : LocalSeminorm Λ K) (hw : w.R = ⊤)
    (h1 : ∀ a ∈ D.R, w.v a ≤ 1) (lt : w.v ((D.πR : D.R) : K) < 1) {c : Λ} (hc : ¬ IsUnit c) :
    w.v (algebraMap Λ K c) < 1 := by
  have top : ∀ x : K, x ∈ w.R := fun x => by
    rw [hw]
    exact Algebra.mem_top
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (D.algebraMap_mem_span_uniformizer_of_not_isUnit c hc)
  have e : algebraMap Λ K c = (z : K) * ((D.πR : D.R) : K) := by
    have h2 := congrArg (fun x : D.R => (x : K)) hz
    have h3 : ((algebraMap Λ D.R c : D.R) : K) = algebraMap Λ K c := rfl
    rw [← h3, ← h2]
    rfl
  rw [e, w.mul _ (top _) _ (top _)]
  calc w.v (z : K) * w.v ((D.πR : D.R) : K) ≤ 1 * w.v ((D.πR : D.R) : K) :=
        mul_le_mul_of_nonneg_right (h1 _ z.2) (w.nonneg _)
    _ < 1 := by
        rw [one_mul]
        exact lt

theorem not_isUnit_p [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ}
    {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : ¬ IsUnit (p : Λ) := by
  have h : (p : Λ) ∈ IsLocalRing.maximalIdeal Λ := by
    rw [hB.maxl]
    exact Ideal.subset_span (Set.mem_insert _ _)
  exact (IsLocalRing.mem_maximalIdeal _).1 h

theorem not_isUnit_param [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ}
    {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (i : Fin m) :
    ¬ IsUnit (t i) := by
  have h : t i ∈ IsLocalRing.maximalIdeal Λ := by
    rw [hB.maxl]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  exact (IsLocalRing.mem_maximalIdeal _).1 h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltIntegralClosureOfNormBound
