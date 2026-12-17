import Desingularization.LogResolution.StableChartRefinement.ChainStateWordEvaluation
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] {γg : Subfield K} [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

def HasDescendingIntegralEquation (γg : Subfield K) {M M' : ℕ} (val : (K →ₐ[k] F) → (Fin (M + M') → F) → F) (q : ℕ)
    (LoV : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) v.integer)) (ϖ : K) (ρb : ℝ≥0)
    (Sf : K → Finset K) : Prop :=
  ρb < 1 ∧ ∃ (N : ℕ) (c : Fin N → (MvPolynomial (Fin M) v.integer →+* F) → F),
    (∀ P : K →ₐ[k] F, IsIsometricPoint v P → ∀ z : Fin M → F, (∀ l, ‖z l‖ ≤ 1) → ∀ z' : Fin M' → F,
      (∀ l, z' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) z' (LoV l) = 0) →
      val P (Fin.append z z') ^ N + ∑ j : Fin N, c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) * val P (Fin.append z z') ^ (j : ℕ) = 0) ∧
    ∀ ν'' : K, ρb < v ν'' → v ν'' ≤ 1 → (∀ r ∈ Sf ν'', v r ≤ 1) ∧
      ∀ (R : Subring K), R ≤ v.integer → γg.toSubring ≤ R → (↑(Sf ν'') : Set K) ⊆ R →
        ∃ f' : Fin N → (MvPolynomial (Fin M) R →+* F) → F, (∀ j, IsPresentedFunctionWithResidue (groundPolynomial γg R M) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M) (f' j) 0) ∧
          ∀ (j : Fin N) (P : K →ₐ[k] F) (z : Fin M → F), IsIsometricPoint v P → (∀ i, ‖z i‖ ≤ 1) →
            c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) = P (ϖ ^ (N - j)) * f' j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P R) fun i => P ν'' * z i)

variable (𝒜 : ChartAtlas k K v)
variable {M M' : ℕ} {j0 jt : 𝒜.ι} {μ : K} {hμ : μ ∈ 𝒜.R jt} {rm : ℝ≥0} {Y₁ Y₂ : Finset K} {jc₁ jc₂ : 𝒜.ι}
    {Pt₁ : (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → (𝒜.R jc₁ →+* F)}
    {Pt₂ : (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → (𝒜.R jc₂ →+* F)}
    {Pk₁ Pk₂ : (K →ₐ[k] F) → (Fin (M + M') → F) → (K →ₐ[k] F)}
    {U₁ U₂ : K → (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → F}
    {Mk₁ Mk₂ : (Fin (M + M') → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F)}

theorem hasDescendingIntegralEquation_of_chainState (hS₁ : ChainState (F := F) 𝒜 j0 jt (M + M') μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : ChainState (F := F) 𝒜 j0 jt (M + M') μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂) (hμ0 : μ ≠ 0)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (z₀ : Fin M → F) (hz₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) z₀)
    {q : ℕ} (hq : 0 < q)
    (LoA : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) (𝒜.R jt)))
    (LoV : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) v.integer))
    (hLo : ∀ l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.R_le jt))) (LoA l) = LoV l)
    (hdeg : ∀ l, ∀ d ∈ (LoA l).support, d.degree < q)
    (hdegV : ∀ l, ∀ d ∈ (LoV l).support, d.degree < q)
    (hd : ∀ l, ∀ d ∈ (LoA l).support, ∀ a ∈ ((LoA l).coeff d).support, a.degree + d.degree ≤ q)
    (b : 𝒜.R j0) (θb : ℝ≥0) (ϖ : K) (hϖ1 : v ϖ ≤ 1) (hθϖ : θb < v ϖ) (hr : ∃ r : K, r ≠ 0 ∧ v r < 1)
    (hiso : ∀ z' : Fin M' → F, (∀ l, z' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) z₀) z' (LoV l) = 0) →
      ‖Pk₁ P₀ (Fin.append z₀ z') b - Pk₂ P₀ (Fin.append z₀ z') b‖₊ ≤ θb) :
    ∃ ρb Sf, HasDescendingIntegralEquation 𝒜.gr (fun P Z => Pk₁ P Z b - Pk₂ P Z b) q LoV ϖ ρb Sf := by
  classical
  obtain ⟨N, c, hc, hK2, hSolutionBound⟩ := exists_monic_equation_of_chainState 𝒜 hS₁ hS₂ hμ0 P₀ hP₀ z₀ hz₀.1 hq LoA LoV hLo hdeg hdegV hd b θb hiso
  obtain ⟨ρb, hρb, hk⟩ := exists_descended_coeffs_of_nnnorm_le_pow (valuation_eq_one_of_mem_groundField 𝒜 jt) c hc P₀ hP₀ z₀ hz₀ θb hK2 ϖ hϖ1 hθϖ hr
  refine ⟨ρb, fun ν'' => if h : ρb < v ν'' ∧ v ν'' ≤ 1 then Classical.choose (hk ν'' h.1 h.2) else ∅,
    hρb, N, c, hSolutionBound, fun ν'' h1 h2 => ?_⟩
  have hh : ρb < v ν'' ∧ v ν'' ≤ 1 := ⟨h1, h2⟩
  simp only [dif_pos hh]
  exact Classical.choose_spec (hk ν'' h1 h2)

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
