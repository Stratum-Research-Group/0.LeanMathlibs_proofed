import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CoefficientApproximation
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LogarithmicDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [Fact p.Prime] [CharP P p]

theorem ring_localization (P₀ K' : Subfield P) (C : Subring P) {r : ℕ} (a : Fin r → P) {j : ℕ}
    (u : Fin j → K') (hsc : scalar p P₀) (hP0 : P₀ ≤ K') (hopb : IsOrthogonalBasis p u) (haff : AffineChart K' C a)
    (f : C) (hf1 : ‖(f : P)‖ = 1) {s : ℕ} (z : Fin s → P) (hzC : ∀ i, z i ∈ C)
    (hz1 : ∀ i, ‖z i‖ ≤ 1)
    (hInd : ∀ c : (Fin s → Fin p) → P, (∀ I, c I ∈ C ∧ ‖c I‖ ≤ 1) →
      ‖∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial z I * c I ^ p‖ < 1 → ∀ I, ‖c I‖ < 1)
    (hSp : ∀ y ∈ C, ‖y‖ ≤ 1 → ∃ (e : ℕ) (c : (Fin s → Fin p) → P),
      (∀ I, c I ∈ C ∧ ‖c I‖ ≤ 1) ∧ ‖(f : P) ^ (p * e) * y - ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial z I * c I ^ p‖ < 1)
    (hf : (f : P) ≠ 0) : IsRingOrthogonalBasis p (localAlgebra C f hf) z := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  set A := localAlgebra C f hf
  have hCA : ∀ x ∈ C, x ∈ A := fun x hx => C_le_localSubalgebra C f hf hx
  have hKC : ∀ x ∈ K', x ∈ C := fun x hx => haff.2.2.1 hx
  have hP0A : ∀ x ∈ P₀, x ∈ A := fun x hx => hCA x (hKC x (hP0 hx))
  have hfE : ∀ n : ℕ, ‖(f : P) ^ n‖ = 1 := fun n => by rw [norm_pow, hf1, one_pow]
  have hu1 : ∀ m, ‖(u m : P)‖ ≤ 1 := (hopb.2 0 (fun _ => ⟨0, hp⟩)).2
  have hgC : ∀ (I : Fin j → Fin p) (J : Fin r → Fin p),
      Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun m => (u m : P)) I * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial a J ∈ C ∧ ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun m => (u m : P)) I * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial a J‖ ≤ 1 :=
    fun I J => ⟨C.mul_mem (C.prod_mem fun m _ => C.pow_mem (hKC _ (u m).2) _)
      (C.prod_mem fun ν _ => C.pow_mem (haff.1 ν).1 _), by
        rw [norm_mul]
        exact mul_le_one₀ (norm_monomial_le _ hu1 I) (norm_nonneg _)
          (norm_monomial_le a (fun ν => (haff.1 ν).2) J)⟩
  have hgen1 : ∀ g : (Fin j → Fin p) × (Fin r → Fin p), ∃ ρ : ℝ, ρ < 1 ∧ ∀ ε, ρ ≤ ε →
      approximation p A z ε (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun m => (u m : P)) g.1 * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial a g.2) := by
    rintro ⟨I, J⟩
    obtain ⟨e, c, hc, hlt⟩ := hSp _ (hgC I J).1 (hgC I J).2
    refine ⟨_, hlt, fun ε hρ => ⟨fun I' => c I' * ((f : P) ^ e)⁻¹, fun I' =>
      ⟨A.mul_mem (hCA _ (hc I').1) (inv_mem_localSubalgebra C f hf e), by
        rw [norm_mul, norm_inv, hfE, inv_one, mul_one]; exact (hc I').2⟩, ?_⟩⟩
    have : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun m => (u m : P)) I * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial a J -
        ∑ I', Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial z I' * (c I' * ((f : P) ^ e)⁻¹) ^ p =
        ((f : P) ^ (p * e) * (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun m => (u m : P)) I * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial a J) - ∑ I', Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial z I' * c I' ^ p) *
          (((f : P) ^ e)⁻¹) ^ p := by
      rw [sub_mul, Finset.sum_mul]
      congr 1
      · rw [inv_pow, ← pow_mul, mul_comm p e, mul_comm ((f : P) ^ (e * p)), mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hf), mul_one]
      · refine Finset.sum_congr rfl fun I' _ => ?_; ring
    rw [this, norm_mul, norm_pow, norm_inv, hfE, inv_one, one_pow, mul_one]; exact hρ
  choose ρ hρ1 hρ using hgen1
  obtain ⟨g0, hg0⟩ := Finite.exists_max ρ
  set ε := max (1 / 2 : ℝ) (ρ g0) with hεdef
  have hε0 : 0 < ε := lt_max_of_lt_left (by norm_num)
  have hε1 : ε < 1 := max_lt (by norm_num) (hρ1 g0)
  obtain ⟨μ, hμP, hμ⟩ := hsc.2 (ε ^ ((p : ℝ)⁻¹)) (Real.rpow_nonneg hε0.le _)
  have hμp : ‖μ‖ ^ p = ε := by rw [hμ]; exact Real.rpow_inv_natCast_pow hε0.le hp.ne'
  have hμ0 : μ ≠ 0 := by
    intro h; rw [h, norm_zero, zero_pow hp.ne'] at hμp; linarith
  have hμ1 : ‖μ‖ < 1 := by
    by_contra h; push Not at h
    have := one_le_pow₀ (n := p) h; linarith
  have hgen : ∀ I J, approximation p A z ε (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun m => (u m : P)) I * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial a J) := fun I J =>
    hρ (I, J) ε ((hg0 (I, J)).trans (le_max_right _ _))
  have happC := approx_C K' C a haff u hopb A hCA z hε0 hgen
  have hstep := approx_A C f hf1 hf z hε0 hε1.le happC
  refine ⟨fun i => ⟨hCA _ (hzC i), hz1 i⟩, fun y hy => ?_, fun c hc J => ?_⟩
  · refine span_eq_top A (isClosed_localSubalgebra C f hf) z (fun i => hCA _ (hzC i)) μ hμ0 (hP0A _ hμP)
      (hP0A _ (P₀.inv_mem hμP)) hμ1 (fun y hy hy1 => by rw [hμp]; exact hstep y hy hy1) ?_ y hy
    intro ρ' hρ'
    obtain ⟨l, hlP, hl⟩ := hsc.2 ρ' hρ'.le
    exact ⟨l, hP0A _ hlP, hP0A _ (P₀.inv_mem hlP), hl⟩
  · refine orthogonal C f hf1 z hz1 hInd hf (fun ρ' hρ' => ?_) c hc J
    obtain ⟨l, hlP, hl⟩ := hsc.2 ρ' hρ'.le
    exact ⟨l, hKC _ (hP0 hlP), hl⟩
end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LogarithmicDerivation
