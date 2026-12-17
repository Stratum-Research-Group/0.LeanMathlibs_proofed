import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricRefinementRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldToricCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

structure DenominatorData where
  f : L
  hf : (f : Ω) ∈ C.R
  μ : C.R
  hμ : C.IsMonomial (μ : Ω)
  hbd : ∀ π', IsInUnitBall (normValuation Ω) C.R C.x π' → ‖π' ⟨f, hf⟩‖ ≤ ‖(μ : Ω)‖
  d : L
  hdM : C.IsMonomial (d : Ω)
  hdR : (d : Ω) ∈ C.R
  hdSg : (d : Ω) ∈ A.Sg
  hnSg : ((f * d : L) : Ω) ∈ A.Sg

theorem exists_isToricRefinement_denominatorData_mem [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) (hMonomialOfConstantNormOnBall : MonomialOfConstantNormOnBall k Ω (normValuation Ω)) (Z : Set Ω)
    (hSg : (A.Sg : Set Ω) ⊆ C.R) (hz0 : (z : Ω) ≠ 0) (hz1 : ‖(z : Ω)‖ < 1) (hzF : C.IsGroundMaximalIdealMultiple (z : Ω)) (hzM : C.IsMonomial (z : Ω))
    (hball : ∀ π, IsInUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', IsInUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π')
    {ι : Type*} [Fintype ι] (D : ι → DenominatorData A C) :
    ∃ C' : ValuationChart (normValuation Ω) L, IsToricRefinement C C' ∧ ∀ j e, (z : Ω) ^ e * A.coeff e (D j).f / (D j).μ ∈ C'.R := by
  classical
  choose γd ud ad hγd hud hud' hud1 hd using fun j => exists_eq_mul_unit_mul_laurentMonomial_of_isMonomial C (D j).hdM
  choose γμ uμ aμ hγμ huμ huμ' huμ1 hμe using fun j => exists_eq_mul_unit_mul_laurentMonomial_of_isMonomial C (D j).hμ
  have hn1 : ∀ j, (((1 : L) * (D j).d : L) : Ω) ∈ A.Sg := fun j => by rw [one_mul]; exact (D j).hdSg
  obtain ⟨ϖ, hϖ1, w, hwR, hzw⟩ := hzF
  have hϖ0 : ϖ ≠ 0 := by rintro rfl; rw [map_zero, zero_mul] at hzw; exact hz0 hzw
  have hϖR : algebraMap k Ω ϖ ∈ C.R :=
    C.R.algebraMap_mem (⟨ϖ, le_of_lt hϖ1⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))
  have evdiv : ∀ (c : ℕ → Ω), (∀ e, c e ∈ C.R) → ∀ (γ : k) (a' : Fin C.r → ℤ), γ ≠ 0 →
      ∃ E : ℕ, ∀ e, E ≤ e → (z : Ω) ^ e * c e / (algebraMap k Ω γ * laurentMonomial C.x a') ∈ C.R := by
    intro c hc γ a' hγ
    have hM : C.IsMonomial (algebraMap k Ω γ * laurentMonomial C.x a') := ⟨γ, hγ, 1, C.R.one_mem, map_one _, a', by rw [mul_one]; rfl⟩
    obtain ⟨N, g₀, hg₀, hN⟩ := ((Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.monomialProperties hB.ground) L C).1 _ hM ϖ hϖ0 hϖ1
    refine ⟨N, fun e he => ?_⟩
    have hpow : (algebraMap k Ω ϖ) ^ e = algebraMap k Ω ϖ ^ (e - N) * algebraMap k Ω ϖ ^ N := by
      rw [← pow_add, Nat.sub_add_cancel he]
    have key : (z : Ω) ^ e * c e / (algebraMap k Ω γ * laurentMonomial C.x a') =
        algebraMap k Ω ϖ ^ (e - N) * w ^ e * c e * (algebraMap k Ω ϖ ^ N / (algebraMap k Ω γ * laurentMonomial C.x a')) := by
      rw [hzw, mul_pow, hpow]; ring
    rw [key, hN]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hϖR _)
      (Subalgebra.pow_mem _ hwR _)) (hc e)) (Subalgebra.mul_mem _ hϖR hg₀)
  let g : ι ⊕ ι → ℕ → C.R := fun s e => match s with
    | Sum.inl j => ⟨(z : Ω) ^ e * A.coeff e ((D j).f * (D j).d), pow_mul_coeff_mem_ring A C z hSg _ (D j).hnSg e⟩
    | Sum.inr j => ⟨(z : Ω) ^ e * A.coeff e ((1 : L) * (D j).d), pow_mul_coeff_mem_ring A C z hSg _ (hn1 j) e⟩
  let γ' : ι ⊕ ι → k := fun s => match s with
    | Sum.inl j => γd j * γμ j
    | Sum.inr j => γd j
  let a : ι ⊕ ι → Fin C.r → ℤ := fun s => match s with
    | Sum.inl j => ad j + aμ j
    | Sum.inr j => ad j
  have hγ' : ∀ s, γ' s ≠ 0 := by
    rintro (j | j)
    · exact mul_ne_zero (hγd j) (hγμ j)
    · exact hγd j
  have hdn : ∀ j, ‖algebraMap k Ω (γd j) * laurentMonomial C.x (ad j)‖ = ‖((D j).d : Ω)‖ := fun j => by
    rw [hd j, norm_mul, norm_mul, norm_mul, hud1 j, mul_one]
  have hdμn : ∀ j, ‖algebraMap k Ω (γd j * γμ j) * laurentMonomial C.x (ad j + aμ j)‖ = ‖((D j).d : Ω)‖ * ‖((D j).μ : Ω)‖ :=
    fun j => by
      rw [hd j, hμe j, laurentMonomial_add, map_mul]
      simp only [norm_mul, hud1 j, huμ1 j]
      ring
  have hcoR : ∀ (x : L), (x : Ω) ∈ A.Sg → ∀ e, A.coeff e x ∈ C.R := fun x hx e => hSg (A.Sg_co x e hx)
  obtain ⟨C', hT, hdiv⟩ := exists_isToricRefinement_div_mem_ring C hMonomialOfConstantNormOnBall g γ' hγ' a (by
    intro s π hπ e
    rcases s with j | j
    · show ‖π ⟨(z : Ω) ^ e * A.coeff e ((D j).f * (D j).d), _⟩‖ ≤ ‖algebraMap k Ω (γd j * γμ j) * laurentMonomial C.x (ad j + aμ j)‖
      rw [hdμn]
      refine norm_scaledCoeff_le_of_isInUnitBall A C z hB Z hSg hz0 hz1 hzM hball (D j).f (D j).hf (D j).d (D j).hdM (D j).hdR
        (D j).hnSg _ (by positivity) (fun π' hπ' => ?_) π hπ e
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left ((D j).hbd π' hπ') (norm_nonneg _)
    · show ‖π ⟨(z : Ω) ^ e * A.coeff e ((1 : L) * (D j).d), _⟩‖ ≤ ‖algebraMap k Ω (γd j) * laurentMonomial C.x (ad j)‖
      rw [hdn]
      refine norm_scaledCoeff_le_of_isInUnitBall A C z hB Z hSg hz0 hz1 hzM hball 1 C.R.one_mem (D j).d (D j).hdM (D j).hdR
        (hn1 j) _ (norm_nonneg _) (fun π' hπ' => ?_) π hπ e
      have : (⟨((1 : L) : Ω), C.R.one_mem⟩ : C.R) = 1 := rfl
      rw [this, map_one, norm_one, one_mul]) (by
    rintro (j | j)
    · exact evdiv (fun e => A.coeff e ((D j).f * (D j).d)) (fun e => hcoR _ (D j).hnSg e) _ _ (hγ' (Sum.inl j))
    · exact evdiv (fun e => A.coeff e ((1 : L) * (D j).d)) (fun e => hcoR _ (hn1 j) e) _ _ (hγd j))
  refine ⟨C', hT, fun j e => ?_⟩
  have hle := ring_le_of_isToricRefinement C hT
  have hd0 : ((D j).d : Ω) ≠ 0 := (D j).hdM.ne_zero
  have hμ0 : ((D j).μ : Ω) ≠ 0 := (D j).hμ.ne_zero
  have hm1 := laurentMonomial_ne_zero C (ad j)
  have hm2 := laurentMonomial_ne_zero C (aμ j)
  have hγd0 : algebraMap k Ω (γd j) ≠ 0 := (map_ne_zero _).2 (hγd j)
  have hγμ0 : algebraMap k Ω (γμ j) ≠ 0 := (map_ne_zero _).2 (hγμ j)
  have hud0 : ud j ≠ 0 := fun h => by have := hud1 j; rw [h, norm_zero] at this; exact zero_ne_one this
  have huμ0 : uμ j ≠ 0 := fun h => by have := huμ1 j; rw [h, norm_zero] at this; exact zero_ne_one this
  have hν : ∀ e, (z : Ω) ^ e * A.coeff e ((D j).f * (D j).d) / ((D j).d * (D j).μ) ∈ C'.R := by
    intro e
    have h1 := hdiv (Sum.inl j) e
    simp only [g, a, γ', laurentMonomial_add, map_mul] at h1
    have : (z : Ω) ^ e * A.coeff e ((D j).f * (D j).d) / ((D j).d * (D j).μ) =
        (z : Ω) ^ e * A.coeff e ((D j).f * (D j).d) / (algebraMap k Ω (γd j) * algebraMap k Ω (γμ j) *
          (laurentMonomial C.x (ad j) * laurentMonomial C.x (aμ j))) * ((ud j)⁻¹ * (uμ j)⁻¹) := by
      rw [hd j, hμe j]; field_simp
    rw [this]
    exact Subalgebra.mul_mem _ h1 (Subalgebra.mul_mem _ (hle (hud' j)) (hle (huμ' j)))
  have hδ : NormalizedCoeffsMemRing A (z : Ω) C' (D j).d := by
    refine ⟨hd0, fun e => ?_⟩
    have h1 := hdiv (Sum.inr j) e
    simp only [g, a, γ', one_mul] at h1
    have : normalizedCoeff A (z : Ω) (D j).d e = (z : Ω) ^ e * A.coeff e (D j).d / (algebraMap k Ω (γd j) * laurentMonomial C.x (ad j)) * (ud j)⁻¹ := by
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

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
