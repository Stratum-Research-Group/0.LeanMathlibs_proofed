import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ToricRefinementLocalRing
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ScaledCoeffsInChartIffBall
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : MonomialChart (normValuation Ω) L) (z : C.R)

structure BoundedDenominatorData where
  f : L
  hf : (f : Ω) ∈ C.R
  μ : C.R
  hμ : C.IsMonomial (μ : Ω)
  hbd : ∀ π', InUnitBall (normValuation Ω) C.R C.x π' → ‖π' ⟨f, hf⟩‖ ≤ ‖(μ : Ω)‖
  d : L
  hdM : C.IsMonomial (d : Ω)
  hdR : (d : Ω) ∈ C.R
  hdSg : (d : Ω) ∈ A.Sg
  hnSg : ((f * d : L) : Ω) ∈ A.Sg

theorem exists_isToricRefinement_scaledCoeff_div_monomialBound_mem [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hB : LargeField k Ω) (hToricRefinementMonomial : ExistsToricRefinementMonomial k Ω (normValuation Ω)) (Z : Set Ω)
    (hSg : (A.Sg : Set Ω) ⊆ C.R) (hz0 : (z : Ω) ≠ 0) (hz1 : ‖(z : Ω)‖ < 1) (hzM : C.IsMonomial (z : Ω))
    (hball : ∀ π, InUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', InUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π')
    {ι : Type*} [Fintype ι] (D : ι → BoundedDenominatorData A C) :
    ∃ C' : MonomialChart (normValuation Ω) L, IsToricRefinement C C' ∧ ∀ j e, (z : Ω) ^ e * A.coeff e (D j).f / (D j).μ ∈ C'.R := by
  classical
  choose ud ad hud hud' hud1 hd using fun j => exists_eq_unit_mul_laurentMonomial_of_isMonomial C (D j).hdM
  choose uμ aμ huμ huμ' huμ1 hμe using fun j => exists_eq_unit_mul_laurentMonomial_of_isMonomial C (D j).hμ
  have hn1 : ∀ j, (((1 : L) * (D j).d : L) : Ω) ∈ A.Sg := fun j => by rw [one_mul]; exact (D j).hdSg
  let g : ι ⊕ ι → ℕ → C.R := fun s e => match s with
    | Sum.inl j => ⟨(z : Ω) ^ e * A.coeff e ((D j).f * (D j).d), pow_mul_coeff_mem_localRing A C z hSg _ (D j).hnSg e⟩
    | Sum.inr j => ⟨(z : Ω) ^ e * A.coeff e ((1 : L) * (D j).d), pow_mul_coeff_mem_localRing A C z hSg _ (hn1 j) e⟩
  let a : ι ⊕ ι → Fin C.r → ℤ := fun s => match s with
    | Sum.inl j => ad j + aμ j
    | Sum.inr j => ad j
  have hdn : ∀ j, ‖((D j).d : Ω)‖ = ‖laurentMonomial C.x (ad j)‖ := fun j => by rw [hd j, norm_mul, hud1 j, one_mul]
  have hμn : ∀ j, ‖((D j).μ : Ω)‖ = ‖laurentMonomial C.x (aμ j)‖ := fun j => by rw [hμe j, norm_mul, huμ1 j, one_mul]
  obtain ⟨C', hT, hdiv⟩ := exists_isToricRefinement_div_laurentMonomial_mem C hToricRefinementMonomial g a (by
    intro s π hπ e
    rcases s with j | j
    · show ‖π ⟨(z : Ω) ^ e * A.coeff e ((D j).f * (D j).d), _⟩‖ ≤ ‖laurentMonomial C.x (ad j + aμ j)‖
      rw [laurentMonomial_add, norm_mul, ← hdn, ← hμn]
      refine norm_algHom_scaledCoeff_mul_le A C z hB Z hSg hz0 hz1 hzM hball (D j).f (D j).hf (D j).d (D j).hdM (D j).hdR
        (D j).hnSg _ (by positivity) (fun π' hπ' => ?_) π hπ e
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left ((D j).hbd π' hπ') (norm_nonneg _)
    · show ‖π ⟨(z : Ω) ^ e * A.coeff e ((1 : L) * (D j).d), _⟩‖ ≤ ‖laurentMonomial C.x (ad j)‖
      rw [← hdn]
      refine norm_algHom_scaledCoeff_mul_le A C z hB Z hSg hz0 hz1 hzM hball 1 C.R.one_mem (D j).d (D j).hdM (D j).hdR
        (hn1 j) _ (norm_nonneg _) (fun π' hπ' => ?_) π hπ e
      have : (⟨((1 : L) : Ω), C.R.one_mem⟩ : C.R) = 1 := rfl
      rw [this, map_one, norm_one, one_mul])
  refine ⟨C', hT, fun j e => ?_⟩
  have hle := localRing_le_of_isToricRefinement C hT
  have hd0 : ((D j).d : Ω) ≠ 0 := (D j).hdM.ne_zero
  have hμ0 : ((D j).μ : Ω) ≠ 0 := (D j).hμ.ne_zero
  have hm1 := laurentMonomial_ne_zero C (ad j)
  have hm2 := laurentMonomial_ne_zero C (aμ j)
  have hν : ∀ e, (z : Ω) ^ e * A.coeff e ((D j).f * (D j).d) / ((D j).d * (D j).μ) ∈ C'.R := by
    intro e
    have h1 := hdiv (Sum.inl j) e
    simp only [g, a, laurentMonomial_add] at h1
    have : (z : Ω) ^ e * A.coeff e ((D j).f * (D j).d) / ((D j).d * (D j).μ) =
        (z : Ω) ^ e * A.coeff e ((D j).f * (D j).d) / (laurentMonomial C.x (ad j) * laurentMonomial C.x (aμ j)) * ((ud j)⁻¹ * (uμ j)⁻¹) := by
      rw [hd j, hμe j]; field_simp
    rw [this]
    exact Subalgebra.mul_mem _ h1 (Subalgebra.mul_mem _ (hle (hud' j)) (hle (huμ' j)))
  have hδ : NormalizedCoeffsMem A (z : Ω) C' (D j).d := by
    refine ⟨hd0, fun e => ?_⟩
    have h1 := hdiv (Sum.inr j) e
    simp only [g, a, one_mul] at h1
    have : normalizedCoeff A (z : Ω) (D j).d e = (z : Ω) ^ e * A.coeff e (D j).d / laurentMonomial C.x (ad j) * (ud j)⁻¹ := by
      unfold normalizedCoeff; rw [hd j]; field_simp
    rw [this]
    exact Subalgebra.mul_mem _ h1 (hle (hud' j))
  have ht := (hδ.inv A (z : Ω) C').2
  have hid : (z : Ω) ^ e * A.coeff e (D j).f / (D j).μ =
      convolution (fun e => (z : Ω) ^ e * A.coeff e ((D j).f * (D j).d) / ((D j).d * (D j).μ)) (normalizedCoeff A (z : Ω) (D j).d⁻¹) e := by
    have hdL : ((D j).d : L) ≠ 0 := fun h => hd0 (by rw [h]; rfl)
    have hf' : (D j).f = ((D j).f * (D j).d) * (D j).d⁻¹ := by field_simp
    conv_lhs => rw [hf', coeff_mul, Finset.mul_sum, Finset.sum_div]
    unfold convolution
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [normalizedCoeff, IntermediateField.coe_inv]
    rw [← hp, pow_add]
    field_simp
  rw [hid]
  exact convolution_mem C'.R hν ht e

end ScaledCoeffsInChartIffBall
end Desingularization.SemistableReduction.FormalFlows
