import Desingularization.SemistableReduction.ChartsOfValuations.CenterIdeal

open Polynomial IsLocalRing
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.UnramifiedLocalization
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

set_option maxHeartbeats 1600000 in
theorem isUnramifiedAt_centerIdeal {R : Type*} [CommRing R] (A : Subalgebra k Ω) (hA : ∀ f ∈ A, w f ≤ 1)
    [Algebra R A] [Algebra.FiniteType R A] (ρ : R →+* Ω)
    (hρ : ∀ a, ((algebraMap R A a : A) : Ω) = ρ a)
    {s : ℕ} (W : Fin s → Ω) (σ : MvPolynomial (Fin s) k →+* R)
    (hσ : ∀ P, ρ (σ P) = MvPolynomial.aeval W P) (hsep : ResidueSeparableOver w (localizationAtCenterSubalgebra w A) W)
    {ι : Type} [Fintype ι] (z : ι → R) (hz : ∀ i, w (ρ (z i)) < 1)
    (hmax : ∀ f ∈ localizationAtCenterSubalgebra w A, w f < 1 → MemIdealSpan (localizationAtCenterSubalgebra w A) (fun i => ρ (z i)) f) :
    Algebra.IsUnramifiedAt R (centerIdeal A hA) := by
  set q := centerIdeal A hA
  set p := q.under R
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  have hφR : ∀ r : R, liftLocalization A hA (algebraMap R (Localization.AtPrime q) r) = ρ r := by
    intro r
    rw [IsScalarTower.algebraMap_apply R A (Localization.AtPrime q), liftLocalization_algebraMap, hρ]
  rw [Algebra.isUnramifiedAt_iff_map_eq R p q]
  constructor
  · constructor
    intro x
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨G, hG0, hG1⟩ := hsep _ (liftLocalization_mem_localizationAtCenterSubalgebra y)
    set τ : MvPolynomial (Fin s) k →+* p.ResidueField := (algebraMap R p.ResidueField).comp σ
    set τ' : MvPolynomial (Fin s) k →+* Localization.AtPrime q := (algebraMap R _).comp σ
    have hres : ∀ r : R, algebraMap R q.ResidueField r =
        residue _ (algebraMap R (Localization.AtPrime q) r) := fun r => by
      rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime q) q.ResidueField]; rfl
    have hc1 : (algebraMap p.ResidueField q.ResidueField).comp τ = (residue _).comp τ' := by
      refine RingHom.ext fun P => ?_
      simp only [RingHom.comp_apply, τ, τ']
      rw [← IsScalarTower.algebraMap_apply, hres]
    have hc2 : (liftLocalization A hA).comp τ' = (MvPolynomial.aeval W).toRingHom := by
      ext P <;> simp [τ', hφR, hσ]
    have key : ∀ H : (MvPolynomial (Fin s) k)[X],
        aeval (residue _ y) (H.map τ) = residue _ ((H.map τ').eval y) ∧
        liftLocalization A hA ((H.map τ').eval y) = (H.map (MvPolynomial.aeval W).toRingHom).eval (liftLocalization A hA y) := by
      intro H
      constructor
      · rw [aeval_def, eval₂_map, hc1, eval_map, hom_eval₂]
      · rw [eval_map, hom_eval₂, hc2, eval_map]
    apply isSeparable_of_aeval_eq_zero_of_aeval_derivative_ne_zero (G := G.map τ)
    · rw [(key G).1, residue_eq_zero_iff, mem_maximalIdeal_iff_valuation_liftLocalization_lt_one, (key G).2]; exact hG0
    · rw [derivative_map, (key (derivative G)).1]
      intro h
      rw [residue_eq_zero_iff] at h
      have h2 := (mem_maximalIdeal_iff_valuation_liftLocalization_lt_one (hA := hA) _).1 h
      rw [(key (derivative G)).2, ← derivative_map, hG1] at h2
      exact lt_irrefl _ h2
  · apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap]
      refine (mem_maximalIdeal_iff_valuation_liftLocalization_lt_one (hA := hA) _).2 ?_
      rw [hφR, ← hρ]
      exact hr
    · intro y hy
      replace hy := (mem_maximalIdeal_iff_valuation_liftLocalization_lt_one (hA := hA) _).1 hy
      obtain ⟨a, ha, he⟩ := hmax _ (liftLocalization_mem_localizationAtCenterSubalgebra y) hy
      choose y' hy' using fun i => exists_liftLocalization_eq (hA := hA) (ha i)
      have hzp : ∀ i, z i ∈ p := fun i => by
        show algebraMap R A (z i) ∈ q
        rw [mem_centerIdeal_iff, hρ]; exact hz i
      have : y = ∑ i, y' i * algebraMap R _ (z i) :=
        liftLocalization_injective (by
          simp only [map_sum, map_mul, hy', he]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hφR (z i)])
      rw [this]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hzp i))

end Desingularization.SemistableReduction.Charts.UnramifiedLocalization
