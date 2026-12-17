import Desingularization.SemistableReduction.EquivariantFamilies.GaussPoint
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : MonomialChart (FormalFlows.normValuation Ω) K} {j : Fin C.c}
  {θ : Ω} {G : Polynomial (MvPolynomial C.CoordinateIndex k)} [IsAlgClosed Ω]

theorem coeff_mem_of_coeffsMem {p : Polynomial Ω} (hp : CoeffsMem C.R p) (i : ℕ) : p.coeff i ∈ K :=
  mem_of_mem_localRing C (hp i)

theorem coeffsMem_sub_C {p : Polynomial Ω} (hp : CoeffsMem C.R p) {f : Ω} (hf : f ∈ C.R) :
    CoeffsMem C.R (p - Polynomial.C f) := by
  rw [sub_eq_add_neg]
  exact hp.add (coeffsMem_C hf).neg

theorem norm_translatedPoint_sub_le_of_isGaussPoint (hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    (hstd : C.IsStandardEtale θ G) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) {u : Ω} (hu : IsGaussPoint K u s)
    (f : C.R) {b : Ω} (hb : ‖b‖ ≤ s) :
    ‖translatedPoint C hS j b f - f‖ ≤ ‖translatedPoint C hS j u f - f‖ := by
  refine le_of_forall_le_max (norm_nonneg _) fun ε hε => ?_
  obtain ⟨p, hp, hp'⟩ := isUniformLimitOfPolynomials_translatedPoint (j := j) hS htriv hstd hs0 hs f ε hε
  have hq := coeffsMem_sub_C hp f.2
  have h1 := norm_eval_le_norm_eval_of_isGaussPoint hs0 hu (coeff_mem_of_coeffsMem hq) hb
  simp only [eval_sub, eval_C] at h1
  refine (norm_sub_le_max_norm_sub _ (p.eval b) _).trans (max_le (le_max_of_le_left (hp' b hb)) ?_)
  refine h1.trans ((norm_sub_le_max_norm_sub _ (translatedPoint C hS j u f) _).trans (max_le ?_ (le_max_right _ _)))
  rw [norm_sub_rev]
  exact le_max_of_le_left (hp' u hu.1.le)

theorem norm_le_norm_translatedPoint_of_isGaussPoint (hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    (hstd : C.IsStandardEtale θ G) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) {u : Ω} (hu : IsGaussPoint K u s)
    (f : C.R) : ‖(f : Ω)‖ ≤ ‖translatedPoint C hS j u f‖ := by
  by_cases hf : (f : Ω) = 0
  · rw [hf, norm_zero]
    exact norm_nonneg _
  have hfp : 0 < ‖(f : Ω)‖ := norm_pos_iff.2 hf
  obtain ⟨p, hp, hp'⟩ := isUniformLimitOfPolynomials_translatedPoint (j := j) hS htriv hstd hs0 hs f (‖(f : Ω)‖ / 2) (by positivity)
  have h0 := hp' 0 (by simpa using hs0)
  simp only [translatedPoint_zero] at h0
  change ‖(f : Ω) - p.eval 0‖ ≤ _ at h0
  have hc0 : ‖p.coeff 0‖ = ‖(f : Ω)‖ := by
    refine norm_eq_of_norm_sub_lt_norm ?_
    rw [norm_sub_rev, coeff_zero_eq_eval_zero]
    linarith
  have hg := hu.2 p (coeff_mem_of_coeffsMem hp) 0
  rw [pow_zero, mul_one, hc0] at hg
  have h1 := hp' u hu.1.le
  have h2 : ‖translatedPoint C hS j u f - p.eval u‖ < ‖p.eval u‖ := by linarith
  rw [norm_eq_of_norm_sub_lt_norm h2]
  exact hg

end
end Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
