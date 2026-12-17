import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueSeries
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

set_option synthInstance.maxHeartbeats 400000

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {z : Subalgebra k K} [IsLocalRing z] {σ : Type}

lemma pow_mul_pow_sub_eq {L : Type*} [Field L] (f g : L) (hg : g ≠ 0) (a D : ℕ) (h : a ≤ D) :
    f ^ a * g ^ (D - a) = g ^ D * (f / g) ^ a := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, div_pow, pow_add]
  field_simp

set_option maxHeartbeats 1000000 in
theorem algebraicIndependent_of_ratiosAlgIndependent {ρ : ℕ} {F G : Fin ρ → MvPowerSeries σ K} (h : RatiosAlgIndependent z F G) :
    AlgebraicIndependent (IsLocalRing.ResidueField z)
      (fun i => algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z))
          (FractionRing (MvPowerSeries σ (IsLocalRing.ResidueField z))) (residueSeries z (F i)) /
        algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z))
          (FractionRing (MvPowerSeries σ (IsLocalRing.ResidueField z))) (residueSeries z (G i))) := by
  classical
  set κ := IsLocalRing.ResidueField z
  set P := MvPowerSeries σ κ
  set L := FractionRing P
  have hFc : ∀ i, HasCoeffsIn (z : Set K) (F i) := fun i => (h.1 i).1
  have hGc : ∀ i, HasCoeffsIn (z : Set K) (G i) := fun i => (h.1 i).2.1
  have hgne : ∀ i, algebraMap P L (residueSeries z (G i)) ≠ 0 := by
    intro i hi
    rw [map_eq_zero_iff _ (IsFractionRing.injective P L)] at hi
    exact (residueSeries_ne_zero_iff (hGc i)).2 (h.1 i).2.2 hi
  set x : Fin ρ → L := fun i => algebraMap P L (residueSeries z (F i)) / algebraMap P L (residueSeries z (G i)) with hx
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hp0
  let lf : κ → z := fun c => if c = 0 then 0 else (IsLocalRing.residue_surjective c).choose
  have hlf : ∀ c, IsLocalRing.residue z (lf c) = c := by
    intro c
    by_cases hc : c = 0
    · simp [lf, hc]
    · simp only [lf, if_neg hc]; exact (IsLocalRing.residue_surjective c).choose_spec
  have hlf0 : ∀ c, ((lf c : z) : K) = 0 ↔ c = 0 := by
    intro c
    constructor
    · intro h0
      have : lf c = 0 := Subtype.ext h0
      rw [← hlf c, this, map_zero]
    · intro hc; simp [lf, hc]
  let q : MvPolynomial (Fin ρ) K := ∑ β ∈ p.support, MvPolynomial.monomial β ((lf (p.coeff β) : z) : K)
  have hqc : ∀ α, q.coeff α = ((lf (p.coeff α) : z) : K) := by
    intro α
    simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hα
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hα, (hlf0 0).2 rfl]
  have hqs : q.support = p.support := by
    ext α
    rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, hqc, Ne, hlf0]
  set D := ∑ i, p.degreeOf i
  have hdeg : ∀ i, q.degreeOf i ≤ D := by
    intro i
    rw [MvPolynomial.degreeOf_eq_sup, hqs, ← MvPolynomial.degreeOf_eq_sup]
    exact Finset.single_le_sum (f := fun i => p.degreeOf i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨α0, hα0⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hp0)
  have hU := h.2 D q (fun α => by rw [hqc]; exact (lf _).2)
    ⟨α0, by
      rw [hqc, isUnitIn_iff_isUnit, ← IsLocalRing.residue_ne_zero_iff_isUnit, hlf]
      exact MvPolynomial.mem_support_iff.1 hα0⟩ hdeg
  have hFm : ∀ i, map (valRingHom z) (liftCoeffsOrZero z (F i)) = F i := fun i => map_liftCoeffsOrZero (hFc i)
  have hGm : ∀ i, map (valRingHom z) (liftCoeffsOrZero z (G i)) = G i := fun i => map_liftCoeffsOrZero (hGc i)
  have hvz : ∀ c, valRingHom z (lf c) = ((lf c : z) : K) := fun c => rfl
  have key : homogenizedSum q D F G = map (valRingHom z) (∑ α ∈ p.support, C (lf (p.coeff α)) *
      ∏ i, liftCoeffsOrZero z (F i) ^ α i * liftCoeffsOrZero z (G i) ^ (D - α i)) := by
    simp only [homogenizedSum, hqs, map_sum, map_mul, map_prod, map_pow, map_C, hqc, hFm, hGm, hvz]
  rw [key, ← residueSeries_ne_zero_iff (hasCoeffsIn_map_valRingHom _), residueSeries_map] at hU
  apply hU
  apply IsFractionRing.injective P L
  rw [map_zero]
  simp only [map_sum, map_mul, map_prod, map_pow, map_C, hlf]
  have hred : ∀ H : MvPowerSeries σ K, map (IsLocalRing.residue z) (liftCoeffsOrZero z H) = residueSeries z H := fun _ => rfl
  simp only [hred]
  have hC : ∀ c : κ, algebraMap P L (C c) = algebraMap κ L c := by
    intro c
    rw [IsScalarTower.algebraMap_apply κ P L, MvPowerSeries.c_eq_algebraMap]
  simp only [hC]
  have hterm : ∀ α ∈ p.support, algebraMap κ L (p.coeff α) *
      ∏ i, algebraMap P L (residueSeries z (F i)) ^ α i * algebraMap P L (residueSeries z (G i)) ^ (D - α i) =
      (∏ i, algebraMap P L (residueSeries z (G i)) ^ D) * (algebraMap κ L (p.coeff α) * ∏ i, x i ^ α i) := by
    intro α hα
    have hle : ∀ i, α i ≤ D := fun i =>
      (MvPolynomial.monomial_le_degreeOf i hα).trans
        (Finset.single_le_sum (f := fun i => p.degreeOf i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    rw [Finset.prod_congr rfl (fun i _ => pow_mul_pow_sub_eq _ _ (hgne i) (α i) D (hle i)), Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hp' : ∑ α ∈ p.support, algebraMap κ L (p.coeff α) * ∏ i, x i ^ α i = 0 := by
    rw [← hp, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  rw [hp', mul_zero]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
