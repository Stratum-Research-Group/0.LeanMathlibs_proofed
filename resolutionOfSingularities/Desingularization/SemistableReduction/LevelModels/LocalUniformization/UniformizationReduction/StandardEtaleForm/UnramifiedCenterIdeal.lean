import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.StandardEtaleForm.LocalizationAtCenter
open Polynomial IsLocalRing
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter

variable {O : Type*} [CommRing O] {Ω : Type u} [Field Ω] [Algebra O Ω] {w : Valuation Ω ℝ≥0}

set_option maxHeartbeats 1600000 in
theorem isUnramifiedAt_centerIdeal {R : Type*} [CommRing R] (A : Subalgebra O Ω) (hA : ∀ f ∈ A, w f ≤ 1)
    [Algebra R A] [Algebra.FiniteType R A] (ρ : R →+* Ω)
    (hρ : ∀ a, ((algebraMap R A a : A) : Ω) = ρ a)
    {s : ℕ} (W : Fin s → Ω) (σ : MvPolynomial (Fin s) O →+* R)
    (hσ : ∀ P, ρ (σ P) = MvPolynomial.aeval W P)
    (hsep : ∀ f ∈ localizationAtCenter w A, ∃ G : (MvPolynomial (Fin s) O)[X],
      w ((G.map (MvPolynomial.aeval W).toRingHom).eval f) < 1 ∧
      w ((derivative (G.map (MvPolynomial.aeval W).toRingHom)).eval f) = 1)
    (hmax : ∀ f ∈ localizationAtCenter w A, w f < 1 → ∃ (ι : Type) (_ : Fintype ι) (z : ι → R) (a : ι → Ω),
      (∀ i, w (ρ (z i)) < 1) ∧ (∀ i, a i ∈ localizationAtCenter w A) ∧ f = ∑ i, a i * ρ (z i)) :
    Algebra.IsUnramifiedAt R (centerIdeal A hA) := by
  set q := centerIdeal A hA
  set p := q.under R
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  have hφR : ∀ r : R, liftLocalizationAtCenter A hA (algebraMap R (Localization.AtPrime q) r) = ρ r := by
    intro r
    rw [IsScalarTower.algebraMap_apply R A (Localization.AtPrime q), liftLocalizationAtCenter_algebraMap, hρ]
  rw [Algebra.isUnramifiedAt_iff_map_eq R p q]
  constructor
  · constructor
    intro x
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨G, hG0, hG1⟩ := hsep _ (liftLocalizationAtCenter_mem_localizationAtCenter y)
    set τ : MvPolynomial (Fin s) O →+* p.ResidueField := (algebraMap R p.ResidueField).comp σ
    set τ' : MvPolynomial (Fin s) O →+* Localization.AtPrime q := (algebraMap R _).comp σ
    have hres : ∀ r : R, algebraMap R q.ResidueField r =
        residue _ (algebraMap R (Localization.AtPrime q) r) := fun r => by
      rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime q) q.ResidueField]; rfl
    have hc1 : (algebraMap p.ResidueField q.ResidueField).comp τ = (residue _).comp τ' := by
      refine RingHom.ext fun P => ?_
      simp only [RingHom.comp_apply, τ, τ']
      rw [← IsScalarTower.algebraMap_apply, hres]
    have hc2 : (liftLocalizationAtCenter A hA).comp τ' = (MvPolynomial.aeval W).toRingHom := by
      ext P <;> simp [τ', hφR, hσ]
    have key : ∀ H : (MvPolynomial (Fin s) O)[X],
        aeval (residue _ y) (H.map τ) = residue _ ((H.map τ').eval y) ∧
        liftLocalizationAtCenter A hA ((H.map τ').eval y) = (H.map (MvPolynomial.aeval W).toRingHom).eval (liftLocalizationAtCenter A hA y) := by
      intro H
      constructor
      · rw [aeval_def, eval₂_map, hc1, eval_map, hom_eval₂]
      · rw [eval_map, hom_eval₂, hc2, eval_map]
    apply isSeparable_of_aeval_eq_zero_of_aeval_derivative_ne_zero (G := G.map τ)
    · rw [(key G).1, residue_eq_zero_iff, mem_maximalIdeal_iff_liftLocalizationAtCenter_lt_one, (key G).2]; exact hG0
    · rw [derivative_map, (key (derivative G)).1]
      intro h
      rw [residue_eq_zero_iff] at h
      have h2 := (mem_maximalIdeal_iff_liftLocalizationAtCenter_lt_one (hA := hA) _).1 h
      rw [(key (derivative G)).2, ← derivative_map, hG1] at h2
      exact lt_irrefl _ h2
  · apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap]
      refine (mem_maximalIdeal_iff_liftLocalizationAtCenter_lt_one (hA := hA) _).2 ?_
      rw [hφR, ← hρ]
      exact hr
    · intro y hy
      replace hy := (mem_maximalIdeal_iff_liftLocalizationAtCenter_lt_one (hA := hA) _).1 hy
      obtain ⟨ι, _, z, a, hz, ha, he⟩ := hmax _ (liftLocalizationAtCenter_mem_localizationAtCenter y) hy
      choose y' hy' using fun i => exists_liftLocalizationAtCenter_eq (hA := hA) (ha i)
      have hzp : ∀ i, z i ∈ p := fun i => by
        show algebraMap R A (z i) ∈ q
        rw [mem_centerIdeal_iff, hρ]; exact hz i
      have : y = ∑ i, y' i * algebraMap R _ (z i) :=
        liftLocalizationAtCenter_injective (by
          simp only [map_sum, map_mul, hy', he]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hφR (z i)])
      rw [this]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hzp i))

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter
