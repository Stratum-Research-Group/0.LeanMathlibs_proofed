import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ClosureSubfield
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem norm_eval_mul_eval_pow_eq_one_of_isHomogeneous [CompleteSpace Ω] (hG : GaussNormOfRestrictedSeries.{u}) {e : ℕ} {s' : Fin e → Ω}
    (hs' : IsGaussOver (K.toSubfield : Set Ω) s' 1) (hs1 : ∀ i, ‖s' i‖ ≤ 1)
    (H : MvPolynomial (Fin e) Ω) {m₀ : ℕ} (hm₀ : 0 < m₀) (hH : H.IsHomogeneous m₀) (hHc : CoeffsMemClosure K H)
    (hHn : ‖eval s' H‖ = 1) {κ : Ω} (hκ : κ ∈ closureSubfield K) (hκn : ‖κ‖ = 1) {Nn : ℕ} (hN : 0 < Nn)
    (F : Polynomial Ω) (hF : ∀ j, F.coeff j ∈ K) (hF1 : ∀ j, ‖F.coeff j‖ ≤ 1) (hF0 : ∃ j, ‖F.coeff j‖ = 1) :
    ‖F.eval (κ * (eval s' H) ^ Nn)‖ = 1 := by
  classical
  have hz : ‖κ * (eval s' H) ^ Nn‖ = 1 := by rw [norm_mul, norm_pow, hHn, hκn, one_pow, one_mul]
  apply le_antisymm
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    rw [norm_mul, norm_pow, hz, one_pow, mul_one]; exact hF1 j
  set Φ : MvPolynomial (Fin e) Ω := ∑ j ∈ F.support, MvPolynomial.C (F.coeff j * κ ^ j) * H ^ (Nn * j) with hΦ
  have hΦe : eval s' Φ = F.eval (κ * (eval s' H) ^ Nn) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, hΦ, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_pow, mul_pow, ← pow_mul, pow_mul']
    ring
  have hΦS : CoeffsMemClosure K Φ := CoeffsMemClosure.sum _ fun j _ =>
    (CoeffsMemClosure.const (mul_mem (mem_closureSubfield_of_mem (hF j)) (pow_mem hκ j))).mul (hHc.pow _)
  obtain ⟨J, hJ1⟩ := hF0
  have hJ : F.coeff J ≠ 0 := fun h => by rw [h, norm_zero] at hJ1; exact zero_ne_one hJ1
  have hJs : J ∈ F.support := Polynomial.mem_support_iff.2 hJ
  have hterm : ∀ j, (MvPolynomial.C (F.coeff j * κ ^ j) * H ^ (Nn * j) : MvPolynomial (Fin e) Ω) ∈
      homogeneousSubmodule (Fin e) Ω (m₀ * (Nn * j)) := fun j => by
    have := (isHomogeneous_C (Fin e) (F.coeff j * κ ^ j)).mul (hH.pow (Nn * j))
    rw [zero_add] at this; exact this
  have hcomp : homogeneousComponent (m₀ * (Nn * J)) Φ = MvPolynomial.C (F.coeff J * κ ^ J) * H ^ (Nn * J) := by
    rw [hΦ, map_sum]
    rw [Finset.sum_congr rfl fun j _ => homogeneousComponent_of_mem (hterm j)]
    have hiff : ∀ j, (m₀ * (Nn * j) = m₀ * (Nn * J)) ↔ j = J := fun j => by
      constructor
      · intro h; exact Nat.eq_of_mul_eq_mul_left hN (Nat.eq_of_mul_eq_mul_left hm₀ h)
      · rintro rfl; rfl
    rw [Finset.sum_eq_single J (fun j _ hj => if_neg (fun h => hj ((hiff j).1 h.symm))) (fun h => absurd hJs h),
      if_pos rfl]
  have hce : ‖eval s' (homogeneousComponent (m₀ * (Nn * J)) Φ)‖ = 1 := by
    rw [hcomp, eval_mul, eval_C, eval_pow, norm_mul, norm_mul, norm_pow, norm_pow, hJ1, hκn, hHn]; simp
  have hc0 : homogeneousComponent (m₀ * (Nn * J)) Φ ≠ 0 := fun h0 => by
    rw [h0, map_zero, norm_zero] at hce; exact zero_ne_one hce
  obtain ⟨d, -, hle⟩ := exists_mem_support_norm_eval_le_norm_coeff hs1 _ hc0
  rw [hce, coeff_homogeneousComponent] at hle
  rw [← hΦe]
  refine hle.trans ?_
  split_ifs
  · exact norm_coeff_le_norm_eval_of_isGaussOver hG hs' hs1 Φ hΦS d
  · rw [norm_zero]; exact norm_nonneg _

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
