import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LeadingCoefficientsIndependence
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LeadingCoeffsIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_one (z : Subalgebra k K) : IsUnitIn z 1 :=
  ⟨z.one_mem, one_ne_zero, by rw [inv_one]; exact z.one_mem⟩

theorem hasUnitCoeff_of_ratiosAlgIndependent {σ : Type} {w : SeminormPoint k K} {z : Subalgebra k K} (hc : w.HasCenterOn z) {ρ : ℕ}
    {F G : Fin ρ → MvPowerSeries σ K} (h : RatiosAlgIndependent z F G) (i : Fin ρ) : HasUnitCoeff z (F i) := by
  classical
  have hF := fun j => (h.1 j).1
  have hG := fun j => (h.1 j).2.1
  let q : MvPolynomial (Fin ρ) K := MvPolynomial.monomial (Finsupp.single i 1) 1
  have hq : ∀ α, q.coeff α ∈ z := fun α => by
    simp only [q, MvPolynomial.coeff_monomial]
    split_ifs
    exacts [z.one_mem, z.zero_mem]
  have hu : ∃ α, IsUnitIn z (q.coeff α) :=
    ⟨Finsupp.single i 1, by simp only [q, MvPolynomial.coeff_monomial, if_pos rfl]; exact isUnitIn_one z⟩
  have hsupp : q.support = {Finsupp.single i 1} := by
    simp only [q, MvPolynomial.support_monomial, if_neg one_ne_zero]
  have hd : ∀ j, q.degreeOf j ≤ 1 := fun j => MvPolynomial.degreeOf_le_iff.2 fun α hα => by
    rw [hsupp, Finset.mem_singleton] at hα
    subst hα
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  have h2 := h.2 1 q hq hu hd
  have e : homogenizedSum q 1 F G = F i * ∏ j ∈ Finset.univ.erase i,
      (F j ^ (Finsupp.single i 1 : Fin ρ →₀ ℕ) j * G j ^ (1 - (Finsupp.single i 1 : Fin ρ →₀ ℕ) j)) := by
    unfold homogenizedSum
    rw [hsupp, Finset.sum_singleton]
    simp only [q, MvPolynomial.coeff_monomial, if_pos rfl, map_one, one_mul]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp
  rw [e] at h2
  refine hasUnitCoeff_of_mul hc (hF i) ?_ h2
  rw [hasCoeffsIn_iff_mem_seriesWithCoeffsIn]
  exact Subring.prod_mem _ fun j _ => Subring.mul_mem _
    (Subring.pow_mem _ ((hasCoeffsIn_iff_mem_seriesWithCoeffsIn _ _).1 (hF j)) _) (Subring.pow_mem _ ((hasCoeffsIn_iff_mem_seriesWithCoeffsIn _ _).1 (hG j)) _)

theorem gaussNorm_eq_apply {σ : Type} {w : SeminormPoint k K} {z : Subalgebra k K} (hc : w.HasCenterOn z) {n : K}
    (hn : n ∈ z) (hn0 : n ≠ 0) (P : MvPowerSeries σ K) (hP : HasCoeffsIn (z : Set K) (C n⁻¹ * P))
    (hU : HasUnitCoeff z (C n⁻¹ * P)) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w P = w.v n := by
  obtain ⟨d₀, hd₀⟩ := hU
  have e : P = C n * (C n⁻¹ * P) := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hn0, map_one, one_mul]
  rw [e]
  exact gaussNorm_C_mul (hc.1 hn) _ (fun d => ⟨hc.1 (hP d), apply_le_one_of_hasCenter hc (hP d)⟩) d₀ (apply_eq_one_of_isUnitIn hc hd₀)

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem hasCenter_of_dominates {η : SeminormPoint k K} {ξ R : Subalgebra k K} (hc : η.HasCenterOn ξ) (hd : Dominates ξ R) :
    η.HasCenterOn R := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_, ?_⟩⟩
  · intro hlt hu
    exact (hc.2 f (hd.1 hf)).2.1 hlt ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hnu
    exact (hc.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hnu⟩).2

theorem exists_leadingCoeffsAlgIndependent_monomials (hI : BirationalSubalgebras.IdealSheafProperties k) {π : IdealSheaf k K} {W'' : BirationalSpace k K} (hW'' : IsNormalSeparatedVariety W'') (hπ : IsCoherentIdeal W'' π)
    {w η : SeminormPoint k K} {z ξ : Subalgebra k K} (hz : z ∈ W'') (hξ : ξ ∈ W'') (hwR : w.R ∈ W'')
    (hw1 : (1 : K) ∈ π w.R) (hcz : w.HasCenterOn z) (hzξ : z ≤ ξ) {l : List (LocalPresentation k K)}
    (hA : ∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f)) (hB : IsGenericTranslate (wordExpansion l).τ z ξ)
    {m ρ : ℕ} {n u n' u' : Fin ρ → K} (htr : Algebra.trdeg k K ≤ (ρ + m : ℕ))
    (hmem : ∀ i, n i ∈ monomials π z ∧ n' i ∈ monomials π z ∧ u i ∈ z ∧ u' i ∈ z ∧
      HasUnitCoeff z ((wordExpansion l).τ (u i)) ∧ HasUnitCoeff z ((wordExpansion l).τ (u' i)))
    (hrk : RatiosAlgIndependent z (fun i => C (n i)⁻¹ * (wordExpansion l).τ (n i * u i))
      (fun i => C (n' i)⁻¹ * (wordExpansion l).τ (n' i * u' i))) :
    ∃ (ρ : ℕ) (n d a b : Fin ρ → K), Algebra.trdeg k K ≤ (ρ + m : ℕ) ∧
      (∀ i, n i ∈ z ∧ d i ∈ z ∧ n i ∈ monomials π ξ ∧ d i ∈ monomials π ξ ∧
        IsUnitIn w.R (a i) ∧ IsUnitIn w.R (b i) ∧ w.v (a i) = η.v (n i) ∧ w.v (b i) = η.v (d i)) ∧
      LeadingCoeffsAlgIndependent w (fun i => C (a i)⁻¹ * (wordExpansion l).τ (n i)) (fun i => C (b i)⁻¹ * (wordExpansion l).τ (d i)) := by
  have hπξ : π ξ = spanIn ξ (π z) := hI.gen hW'' hπ hz hξ hzξ
  have hπw : π w.R = spanIn w.R (π z) := hI.gen hW'' hπ hz hwR hcz.1
  refine ⟨ρ, fun i => n i * u i, fun i => n' i * u' i, n, n', htr, fun i => ?_, leadingCoeffsAlgIndependent_of_ratiosAlgIndependent hcz hrk⟩
  obtain ⟨hn, hn', hu, hu', hU, hU'⟩ := hmem i
  have huξ : IsUnitIn ξ (u i) := (hB.2 (u i) hu).2 hU
  have hu'ξ : IsUnitIn ξ (u' i) := (hB.2 (u' i) hu').2 hU'
  refine ⟨z.mul_mem hn.1 hu, z.mul_mem hn'.1 hu', mul_mem_monomials_of_isUnitIn (mem_monomials_of_le hzξ hπξ hn) huξ,
    mul_mem_monomials_of_isUnitIn (mem_monomials_of_le hzξ hπξ hn') hu'ξ, isUnitIn_of_mem_monomials hcz.1 hπw hn hw1,
    isUnitIn_of_mem_monomials hcz.1 hπw hn' hw1, ?_, ?_⟩
  · rw [hA _ (z.mul_mem hn.1 hu)]
    exact (gaussNorm_eq_apply hcz hn.1 hn.2.1 _ (hrk.1 i).1 (hasUnitCoeff_of_ratiosAlgIndependent hcz hrk i)).symm
  · rw [hA _ (z.mul_mem hn'.1 hu')]
    exact (gaussNorm_eq_apply hcz hn'.1 hn'.2.1 _ (hrk.1 i).2.1 (hrk.1 i).2.2).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LeadingCoeffsIndependence
