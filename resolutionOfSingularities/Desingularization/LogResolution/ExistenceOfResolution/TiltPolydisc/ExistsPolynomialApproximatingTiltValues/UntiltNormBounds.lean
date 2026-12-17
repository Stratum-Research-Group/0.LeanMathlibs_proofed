import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.TeichmullerApproxRoot
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.UntiltNormBounds
section
open NNReal

universe u w

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.untiltNorm_prod {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    {ι : Type*} (s : Finset ι) (f : ι → WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (∏ i ∈ s, f i) = ∏ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (f i) := by
  classical
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := hN ξ hξ
  induction s using Finset.induction_on with
  | empty => simpa using hunit 1 isUnit_one
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, hmul, ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.untiltNorm_pow {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    (x : WittVector p O) (k : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x ^ k) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ^ k := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.untiltNorm_prod hN hξ (Finset.range k) (fun _ => x)
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.untiltNorm_natCast_le {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {τ₀ : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (p : WittVector p O) ≤ V.v (∏ i, τ₀ i ^ C.α i) := by
  obtain ⟨hT, hmul, -, -, -, hle1, hcongr, -, -, hunit, -⟩ := hN _ hξ
  have he : (p : WittVector p O) - j (∏ i, C.coord i ^ C.α i) * j C.g ∈ Ideal.span {j (C.equation p)} := by
    refine Ideal.subset_span ?_
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, map_natCast]
  rw [hcongr _ _ he, hmul]
  refine (mul_le_of_le_one_right (zero_le) (hle1 _)).trans ?_
  rw [map_prod, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.untiltNorm_prod hN hξ, map_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => zero_le) fun i _ => ?_
  rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.untiltNorm_pow hN hξ, map_pow]
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, hw, hjw⟩ := hL.1 i hi
    rw [hjw, hmul, hT, hunit w hw, mul_one]
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.untiltNorm_sum_pow_sub_teichmuller_le {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j jτ : S →+* WittVector p O}
    {τ₀ : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) {τ : S →+* O} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ jτ)
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DefinesSamePoint j jτ (C.equation p)) (m : ℕ) (x : (Fin n → Fin (p ^ m)) → S) {c : S}
    (hc : c - ∑ a, x a ^ (p ^ m) * ∏ i, C.coord i ^ (a i : ℕ) ∈ Ideal.span {(p : S)})
    (ρ : Fin n → O) (hρ : ∀ i, ρ i ^ (p ^ m) = τ (C.coord i)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) ((∑ a, j (x a) * ∏ i, WittVector.teichmuller p (ρ i) ^ (a i : ℕ)) ^ (p ^ m)
      - WittVector.teichmuller p (τ c)) ≤
      V.v (∏ i, τ₀ i ^ C.α i) ^ m := by
  obtain ⟨-, hmul, -, -, -, hle1, hcongr, -, -, -, -⟩ := hN _ hξ
  set ξ := j (C.equation p)
  set Y := ∑ a, j (x a) * ∏ i, WittVector.teichmuller p (ρ i) ^ (a i : ℕ) with hY
  set Y' := ∑ a, jτ (x a) * ∏ i, WittVector.teichmuller p (ρ i) ^ (a i : ℕ) with hY'
  set r := ∑ a, τ (x a) * ∏ i, ρ i ^ (a i : ℕ) with hr
  have h1 : Y - Y' ∈ Ideal.span {ξ} := by
    rw [hY, hY', ← Finset.sum_sub_distrib]
    exact Ideal.sum_mem _ fun a _ => by rw [← sub_mul]; exact Ideal.mul_mem_right _ _ (hS.2 (x a))
  have hcc : ∀ s, WittVector.constantCoeff (jτ s) = τ s :=
    fun s => congrArg (fun f : S →+* O => f s) hT.1
  have h2 : Y'.coeff 0 = r := by
    rw [← WittVector.constantCoeff_apply, hY', map_sum, hr]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, hcc, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PthRootApproximation.exists_sub_teichmuller_coeff_zero_eq_mul Y'
  rw [h2] at he
  have h3 : r ^ (p ^ m) = τ c := by
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hc
    have hτ : τ c = τ (∑ a, x a ^ (p ^ m) * ∏ i, C.coord i ^ (a i : ℕ)) := by
      have := congrArg τ hz
      rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero, map_sub] at this
      exact (sub_eq_zero.1 this.symm)
    rw [hτ, hr, sum_pow_char_pow, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow, map_mul, map_pow, ← Finset.prod_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm, pow_mul, hρ, map_pow]
  have hdiv : ((p : WittVector p O) ^ (m + 1)) ∣
      Y' ^ (p ^ m) - (WittVector.teichmuller p r) ^ (p ^ m) :=
    dvd_sub_pow_of_dvd_sub ⟨e, he⟩ m
  obtain ⟨w, hw⟩ := hdiv
  have hTm : WittVector.teichmuller p (τ c) = (WittVector.teichmuller p r) ^ (p ^ m) := by
    rw [← h3, map_pow]
  have h4 : (Y ^ (p ^ m) - WittVector.teichmuller p (τ c)) -
      (Y' ^ (p ^ m) - (WittVector.teichmuller p r) ^ (p ^ m)) ∈ Ideal.span {ξ} := by
    rw [hTm, sub_sub_sub_cancel_right]
    obtain ⟨d, hd⟩ := sub_dvd_pow_sub_pow Y Y' (p ^ m)
    rw [hd]; exact Ideal.mul_mem_right _ _ h1
  rw [hcongr _ _ h4, hw, hmul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.untiltNorm_pow hN hξ]
  have hpl := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.untiltNorm_natCast_le hN hL hξ
  have hπ1 : V.v (∏ i, τ₀ i ^ C.α i) ≤ 1 := le_of_lt hL.2.2
  calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O) ^ (m + 1) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ w
        ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O) ^ (m + 1) :=
        mul_le_of_le_one_right zero_le (hle1 _)
    _ ≤ V.v (∏ i, τ₀ i ^ C.α i) ^ (m + 1) := pow_le_pow_left₀ zero_le hpl _
    _ ≤ V.v (∏ i, τ₀ i ^ C.α i) ^ m := pow_le_pow_of_le_one zero_le hπ1 (Nat.le_succ m)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.UntiltNormBounds
