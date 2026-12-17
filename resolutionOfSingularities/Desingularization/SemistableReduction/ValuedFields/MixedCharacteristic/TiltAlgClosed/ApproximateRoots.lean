import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TiltAlgClosed.SmallRoots
open Polynomial
open scoped NNReal
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltAlgClosed

variable {F Ω OF OΩ A : Type*} [Field F] [Field Ω] [CommRing OF] [CommRing OΩ] [CommRing A]
  [Algebra OF F] [Algebra OΩ Ω] {vF : Valuation F ℝ≥0} {w : Valuation Ω ℝ≥0}

theorem exists_approx_root [IsAlgClosed Ω] (hOF : vF.Integers OF) (hOΩ : w.Integers OΩ)
    (f : OF →+* A) (g : OΩ →+* A) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (ϖ : F) (hϖ : vF ϖ < 1) (hker : ∀ x, f x = 0 → vF (algebraMap OF F x) ≤ vF ϖ)
    (hnil : ∀ x, w (algebraMap OΩ Ω x) < 1 → IsNilpotent (g x))
    (S : F[X]) (hS : ∀ n, vF (S.coeff n) ≤ 1) (h0 : S.coeff 0 = 1) (m : ℕ) (hm : 1 ≤ m)
    (hSm : vF (S.coeff m) = 1) : ∃ z, vF z ≤ 1 ∧ vF (S.eval z) ≤ vF ϖ := by
  have hA : Nontrivial A := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have h1 := hker 1 (by rw [map_one, h])
    rw [map_one, map_one] at h1
    exact absurd h1 (not_le.2 hϖ)
  have hunit : ∀ (s : OF) (t : OΩ), vF (algebraMap OF F s) = 1 → g t = f s →
      w (algebraMap OΩ Ω t) = 1 := fun s t hs hst => by
    by_contra hne
    have hlt : w (algebraMap OΩ Ω t) < 1 := lt_of_le_of_ne (hOΩ.map_le_one t) hne
    have hu : IsUnit (g t) := by
      rw [hst]
      exact (hOF.isUnit_of_one' hs).map f
    exact hu.not_isNilpotent (hnil t hlt)
  obtain ⟨S₀, hS₀⟩ := (mem_lifts S).1
    ((lifts_iff_coeff_lifts S).2 (fun n => hOF.exists_of_le_one (hS n)))
  obtain ⟨T₀, hT₀⟩ := map_surjective g hg (S₀.map f)
  have hc : ∀ n, g (T₀.coeff n) = f (S₀.coeff n) := fun n => by
    have := congrArg (fun P => P.coeff n) hT₀
    simpa [coeff_map] using this
  have hcS : ∀ n, algebraMap OF F (S₀.coeff n) = S.coeff n := fun n => by
    rw [← hS₀, coeff_map]
  have hT0 : w ((T₀.map (algebraMap OΩ Ω)).coeff 0) = 1 := by
    rw [coeff_map]
    exact hunit _ _ (by rw [hcS, h0, map_one]) (hc 0)
  have hTm : w ((T₀.map (algebraMap OΩ Ω)).coeff m) = 1 := by
    rw [coeff_map]
    exact hunit _ _ (by rw [hcS, hSm]) (hc m)
  obtain ⟨β, hβ, hroot⟩ := exists_small_root w (T₀.map (algebraMap OΩ Ω)) m hm
    (fun h => by rw [h, map_zero] at hT0; exact zero_ne_one hT0) (by rw [hT0, hTm])
  obtain ⟨β₀, rfl⟩ := hOΩ.exists_of_le_one hβ
  have hβ₀ : T₀.eval β₀ = 0 := hOΩ.hom_inj (by rw [map_zero, ← hroot, eval_map_apply])
  obtain ⟨z₀, hz₀⟩ := hf (g β₀)
  refine ⟨algebraMap OF F z₀, hOF.map_le_one z₀, ?_⟩
  rw [← hS₀, eval_map_apply]
  apply hker
  rw [← eval_map_apply, ← hT₀, hz₀, eval_map_apply, hβ₀, map_zero]

theorem exists_closer_approx_root [IsAlgClosed Ω] (hOF : vF.Integers OF) (hOΩ : w.Integers OΩ)
    (f : OF →+* A) (g : OΩ →+* A) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (ϖ : F) (hϖ : vF ϖ < 1) (hker : ∀ x, f x = 0 → vF (algebraMap OF F x) ≤ vF ϖ)
    (hnil : ∀ x, w (algebraMap OΩ Ω x) < 1 → IsNilpotent (g x))
    (hroot : ∀ d : ℕ, 1 ≤ d → ∀ x : F, ∃ γ : F, vF γ ^ d = vF x)
    (Q : F[X]) (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree) (y : F) :
    ∃ y₁, vF (Q.eval y₁) ≤ vF ϖ * vF (Q.eval y) ∧ vF (y₁ - y) ^ Q.natDegree ≤ vF (Q.eval y) := by
  by_cases hy : Q.eval y = 0
  · exact ⟨y, by simp [hy], by
      rw [sub_self, map_zero, zero_pow (by omega)]
      exact zero_le⟩
  set R := taylor y Q with hR
  have hR0 : R.coeff 0 = Q.eval y := taylor_coeff_zero _ _
  have hv0 : vF (Q.eval y) ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  obtain ⟨γ, hγd, hγ, m, hm, hγm⟩ := exists_scale vF hroot (fun n => R.coeff n) Q.natDegree hd
    ((coeff_taylor_natDegree y Q).trans hQ.leadingCoeff)
    (fun n hn => coeff_eq_zero_of_natDegree_lt (by rwa [hR, natDegree_taylor]))
  simp only [hR0] at hγd hγ hγm
  have hSc : ∀ n, vF ((C (Q.eval y)⁻¹ * R.comp (C γ * X)).coeff n)
      = (vF (Q.eval y))⁻¹ * (vF (R.coeff n) * vF γ ^ n) := fun n => by
    rw [coeff_C_mul, comp_C_mul_X_coeff, map_mul, map_mul, map_pow, map_inv₀]
  obtain ⟨z, hz, hSz⟩ := exists_approx_root hOF hOΩ f g hf hg ϖ hϖ hker hnil
    (C (Q.eval y)⁻¹ * R.comp (C γ * X))
    (fun n => by
      rw [hSc, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hv0), mul_one]
      exact hγ n)
    (by rw [coeff_C_mul, comp_C_mul_X_coeff, hR0, pow_zero, mul_one, inv_mul_cancel₀ hy])
    m hm (by rw [hSc, hγm, inv_mul_cancel₀ hv0])
  refine ⟨γ * z + y, ?_, ?_⟩
  · have e : Q.eval (γ * z + y) = Q.eval y * (C (Q.eval y)⁻¹ * R.comp (C γ * X)).eval z := by
      rw [eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, hR, taylor_eval,
        mul_inv_cancel_left₀ hy]
    rw [e, map_mul, mul_comm]
    exact mul_le_mul' hSz le_rfl
  · rw [add_sub_cancel_right, map_mul, mul_pow]
    calc vF γ ^ Q.natDegree * vF z ^ Q.natDegree ≤ vF (Q.eval y) * 1 :=
          mul_le_mul' hγd (pow_le_one' hz _)
      _ = vF (Q.eval y) := mul_one _

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltAlgClosed
