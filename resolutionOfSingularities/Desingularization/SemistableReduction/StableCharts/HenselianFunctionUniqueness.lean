import Desingularization.SemistableReduction.StableCharts.ChartTowerCommutators
import Desingularization.SemistableReduction.StableCharts.CenteredPoints
import Desingularization.SemistableReduction.StableCharts.HenselianIdentityPrinciple
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap

section
variable {A B : Type u} [CommRing A] [CommRing B] {F : Type u} [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem isHenselianFunctionWithResidue_comp_ringHom {I : Ideal A} {J : Ideal B} (φ : A →+* B) (hφ : ∀ x ∈ I, φ x ∈ J)
    {f : (A →+* F) → F} {a₀ : A} (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I f a₀) : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue J (fun π => f (π.comp φ)) (φ a₀) := by
  have hC := Desingularization.HenselianFunctions.henselian_function_axioms.2.2.2 B F J
  have hR := Desingularization.HenselianFunctions.henselian_function_axioms.2.1 B F J
  have h := hC A I (fun π => π.comp φ) ((Ideal.Quotient.mk J).comp φ) ?_ ?_
  · exact h.2 f a₀ (φ a₀) hf rfl
  · intro b x hx
    refine hR.2.2.1 _ (φ b) x (hR.1 (φ b)) ?_
    exact Ideal.Quotient.eq.1 hx.symm
  · intro b hb
    simp [Ideal.Quotient.eq_zero_iff_mem, hφ b hb]

theorem isHenselianFunctionWithResidue_sub {I : Ideal A} {f g : (A →+* F) → F} {a b : A} (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I f a) (hg : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I g b) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π => f π + -g π) (a + -b) := by
  have hR := Desingularization.HenselianFunctions.henselian_function_axioms.2.1 A F I
  exact (hR.2.1 _ _ _ _ hf (hR.2.1 _ _ _ _ hg hg).2.2).1

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  (𝒜 : Atlas k K v)

theorem eq_of_eq_at_evalPoint_mvPolynomial {e : ℕ} (j : 𝒜.ι) (μ : 𝒜.R j) (hμ : (μ : K) ≠ 0) {P : K →ₐ[k] F} (hP : IsPointOverValuation v P)
    {s₀ : Fin e → F} (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P v.integer) s₀)
    {f g : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {a b : MvPolynomial (Fin e) (𝒜.R j)}
    (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f a) (hg : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) g b)
    (h0 : f (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (μ : K) * s₀ l) = g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (μ : K) * s₀ l))
    (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π) : f π = g π := by
  obtain ⟨hadm, hinj⟩ := isAdmissible_and_injective_evalPoint_of_isGaussPoint 𝒜 hP hs₀ j μ hμ
  have := 𝒜.normal j
  have hI := henselianFunctionIdentityPrinciple_of_closureProperties Desingularization.HenselianFunctions.henselian_function_axioms (MvPolynomial (Fin e) (𝒜.R j)) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e)
  have h := hI inferInstance (isIntegrallyClosed_mvPolynomial_fin _ e) (maximalIdealMvPolynomial_isPrime v _ (𝒜.R_le j) e)
    (fun π => f π + -g π) ⟨_, isHenselianFunctionWithResidue_sub hf hg⟩ _ hadm hinj (by simp [h0]) π hπ
  simpa [← sub_eq_add_neg, sub_eq_zero] using h

theorem eq_of_eq_at_restrictPoint_chartRing (j : 𝒜.ι) {P : K →ₐ[k] F} (hP : IsPointOverValuation v P)
    {f g : (𝒜.R j →+* F) → F} {a b : 𝒜.R j}
    (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (idealValuationLtOne v (𝒜.R j) (𝒜.R_le j)) f a) (hg : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (idealValuationLtOne v (𝒜.R j) (𝒜.R_le j)) g b)
    (h0 : f (restrictPoint P (𝒜.R j)) = g (restrictPoint P (𝒜.R j)))
    (π : 𝒜.R j →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible (idealValuationLtOne v (𝒜.R j) (𝒜.R_le j)) π) : f π = g π := by
  have := 𝒜.normal j
  have hI := henselianFunctionIdentityPrinciple_of_closureProperties Desingularization.HenselianFunctions.henselian_function_axioms (𝒜.R j) F (idealValuationLtOne v (𝒜.R j) (𝒜.R_le j))
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (idealValuationLtOne v (𝒜.R j) (𝒜.R_le j)) (restrictPoint P (𝒜.R j)) := by
    refine ⟨fun r => norm_restrictPoint_le_one hP _ (𝒜.R_le j) r, fun r hr => ?_⟩
    have h1 : ‖P (r : K)‖₊ < 1 := (hP r).trans_lt hr
    exact_mod_cast h1
  have hinj : Function.Injective (restrictPoint P (𝒜.R j)) := by
    intro x y hxy
    exact Subtype.ext (P.toRingHom.injective hxy)
  have h := hI inferInstance inferInstance (idealValuationLtOne_isPrime v _ (𝒜.R_le j))
    (fun π => f π + -g π) ⟨_, isHenselianFunctionWithResidue_sub hf hg⟩ _ hadm hinj (by simp [h0]) π hπ
  simpa [← sub_eq_add_neg, sub_eq_zero] using h

end
end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
