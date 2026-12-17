import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsometricPoints
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

universe u

section
variable {A : Type u} [CommRing A]

noncomputable def toMvPolynomialFinOne (q : Polynomial A) : MvPolynomial (Fin 1) A := Polynomial.aeval (X 0) q

theorem eval₂_toMvPolynomialFinOne {B : Type*} [CommRing B] (π : A →+* B) (y : Fin 1 → B) (q : Polynomial A) :
    eval₂ π y (toMvPolynomialFinOne q) = Polynomial.eval₂ π (y 0) q := by
  unfold toMvPolynomialFinOne
  rw [Polynomial.aeval_def]
  have := Polynomial.hom_eval₂ q (algebraMap A (MvPolynomial (Fin 1) A)) (eval₂Hom π y) (X 0)
  rw [coe_eval₂Hom] at this
  rw [this, eval₂_X]
  congr 1
  ext a
  simp

theorem aeval_toMvPolynomialFinOne (y : Fin 1 → A) (q : Polynomial A) : aeval y (toMvPolynomialFinOne q) = q.eval (y 0) := by
  rw [aeval_def, eval₂_toMvPolynomialFinOne]
  rfl

theorem pderiv_toMvPolynomialFinOne (q : Polynomial A) : pderiv 0 (toMvPolynomialFinOne q) = toMvPolynomialFinOne (Polynomial.derivative q) := by
  unfold toMvPolynomialFinOne
  rw [Derivation.map_aeval, pderiv_X_self, smul_eq_mul, mul_one]

noncomputable def simpleRootSystem (I : Ideal A) (G : Polynomial A) (y₀ u : A) (hG : G.eval y₀ ∈ I)
    (hu : u * (Polynomial.derivative G).eval y₀ - 1 ∈ I) : HenselSystem A I where
  m := 1
  G := fun _ => toMvPolynomialFinOne G
  y₀ := fun _ => y₀
  hG := fun _ => by rw [aeval_toMvPolynomialFinOne]; exact hG
  hJ := ⟨u, by rw [Matrix.det_unique]; simpa [jacobian, pderiv_toMvPolynomialFinOne, aeval_toMvPolynomialFinOne] using hu⟩

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem exists_isHenselianFunctionWithResidue_eval_root [CompleteSpace F] {I : Ideal A} (G : Polynomial A) (y₀ u : A) (hG : G.eval y₀ ∈ I)
    (hu : u * (Polynomial.derivative G).eval y₀ - 1 ∈ I) (z : Polynomial A) :
    ∃ f : (A →+* F) → F, IsHenselianFunctionWithResidue I f (z.eval y₀) ∧ ∀ π, IsAdmissiblePoint I π → ∀ t : F,
      Polynomial.eval₂ π t G = 0 → ‖t - π y₀‖ < 1 → f π = Polynomial.eval₂ π t z := by
  classical
  let p := simpleRootSystem I G y₀ u hG hu
  let sol : (A →+* F) → Fin 1 → F := fun π =>
    if h : IsAdmissiblePoint I π then (existsUnique_isHenselSolution p π h).exists.choose else 0
  have hsol : ∀ π (h : IsAdmissiblePoint I π) y, p.IsHenselSolution π y → sol π = y := fun π h y hy => by
    have e := (existsUnique_isHenselSolution p π h).unique (existsUnique_isHenselSolution p π h).exists.choose_spec hy
    exact (dif_pos h).trans e
  refine ⟨fun π => eval₂ π (sol π) (toMvPolynomialFinOne z), ⟨p, toMvPolynomialFinOne z, ?_, fun π hπ y hy => ?_⟩, fun π hπ t ht1 ht2 => ?_⟩
  · change aeval (fun _ : Fin 1 => y₀) (toMvPolynomialFinOne z) - _ ∈ I
    rw [aeval_toMvPolynomialFinOne, sub_self]; exact I.zero_mem
  · change eval₂ π (sol π) (toMvPolynomialFinOne z) = eval₂ π (y : Fin 1 → F) (toMvPolynomialFinOne z)
    rw [hsol π hπ y hy]
    rfl
  have hy : p.IsHenselSolution π (fun _ => t) := ⟨fun _ => by
    change eval₂ π (fun _ : Fin 1 => t) (toMvPolynomialFinOne G) = 0
    rw [eval₂_toMvPolynomialFinOne]; exact ht1, fun _ => ht2⟩
  change eval₂ π (sol π) (toMvPolynomialFinOne z) = _
  rw [hsol π hπ _ hy]
  exact eval₂_toMvPolynomialFinOne π (fun _ => t) z

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [IsUltrametricDist F] [Algebra k F]

noncomputable def invOfValuationOne (r : v.integer) (hr : v (r : K) = 1) : v.integer :=
  ⟨(r : K)⁻¹, by
    change v (r : K)⁻¹ ≤ 1
    rw [map_inv₀, hr, inv_one]⟩

theorem invOfValuationOne_mul (r : v.integer) (hr : v (r : K) = 1) : invOfValuationOne r hr * r = 1 := by
  have h0 : (r : K) ≠ 0 := by
    intro h; rw [h, map_zero] at hr; exact zero_ne_one hr
  apply Subtype.ext
  change (r : K)⁻¹ * r = 1
  exact inv_mul_cancel₀ h0

theorem C_mem_extendedMaximalIdeal {e : ℕ} (r : v.integer) (hr : v (r : K) < 1) : (C r : MvPolynomial (Fin e) v.integer) ∈ extendedMaximalIdeal v v.integer e :=
  Ideal.subset_span ⟨r, hr, rfl⟩

theorem evalPoint_C {e : ℕ} (Q : v.integer →+* F) (s : Fin e → F) (r : v.integer) : evalPoint Q s (C r) = Q r := by
  simp [evalPoint]

theorem evalPoint_comp_C {e : ℕ} (Q : v.integer →+* F) (s : Fin e → F) :
    (evalPoint Q s).comp (C : v.integer →+* MvPolynomial (Fin e) v.integer) = Q := by
  ext r; exact evalPoint_C Q s r

theorem exists_isHenselianFunctionWithResidue_div_at_root [CompleteSpace F] {e : ℕ} (G P₁ P₂ : Polynomial v.integer) (θ₀ : v.integer)
    (hG : v ((G.eval θ₀ : v.integer) : K) < 1)
    (hG' : v (((Polynomial.derivative G).eval θ₀ : v.integer) : K) = 1)
    (hP : v ((P₂.eval θ₀ : v.integer) : K) = 1) :
    ∃ c : v.integer, c * P₂.eval θ₀ = P₁.eval θ₀ ∧ ∃ g : (MvPolynomial (Fin e) v.integer →+* F) → F,
      IsHenselianFunctionWithResidue (extendedMaximalIdeal v v.integer e) g (C c) ∧
      ∀ P : K →ₐ[k] F, IsIsometricPoint v P → ∀ s : Fin e → F, (∀ i, ‖s i‖ ≤ 1) → ∀ t : F,
        Polynomial.eval₂ (restrictPoint P v.integer) t G = 0 → ‖t - P (θ₀ : K)‖ < 1 →
        g (evalPoint (restrictPoint P v.integer) s) =
          Polynomial.eval₂ (restrictPoint P v.integer) t P₁ / Polynomial.eval₂ (restrictPoint P v.integer) t P₂ := by
  classical
  let CC : v.integer →+* MvPolynomial (Fin e) v.integer := C
  have hev : ∀ q : Polynomial v.integer, (q.map CC).eval (CC θ₀) = CC (q.eval θ₀) := fun q => by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  have hG1 : (G.map CC).eval (CC θ₀) ∈ extendedMaximalIdeal v v.integer e := by rw [hev]; exact C_mem_extendedMaximalIdeal _ hG
  have hu1 : CC (invOfValuationOne _ hG') * (Polynomial.derivative (G.map CC)).eval (CC θ₀) - 1 ∈ extendedMaximalIdeal v v.integer e := by
    rw [Polynomial.derivative_map, hev, ← map_mul, invOfValuationOne_mul, map_one, sub_self]; exact Ideal.zero_mem _
  obtain ⟨f₁, hf₁, hv₁⟩ := exists_isHenselianFunctionWithResidue_eval_root (F := F) (G.map CC) (CC θ₀) _ hG1 hu1 (P₁.map CC)
  obtain ⟨f₂, hf₂, hv₂⟩ := exists_isHenselianFunctionWithResidue_eval_root (F := F) (G.map CC) (CC θ₀) _ hG1 hu1 (P₂.map CC)
  rw [hev] at hf₁ hf₂
  have hi : CC (invOfValuationOne _ hP) * CC (P₂.eval θ₀) - 1 ∈ extendedMaximalIdeal v v.integer e := by
    rw [← map_mul, invOfValuationOne_mul, map_one, sub_self]; exact Ideal.zero_mem _
  have hg := isHenselianFunctionWithResidue_mul hf₁ (isHenselianFunctionWithResidue_inv hf₂ hi)
  rw [← map_mul] at hg
  refine ⟨P₁.eval θ₀ * invOfValuationOne _ hP, by rw [mul_assoc, invOfValuationOne_mul, mul_one], _, hg, fun P hP' s hs t ht1 ht2 => ?_⟩
  have hπ := LetterComposition.isAdmissiblePoint_evalPoint_restrictPoint hP' hs
  have hc : (evalPoint (restrictPoint P v.integer) s).comp CC = restrictPoint P v.integer := evalPoint_comp_C _ _
  have h1 : Polynomial.eval₂ (evalPoint (restrictPoint P v.integer) s) t (G.map CC) = 0 := by
    rw [Polynomial.eval₂_map, hc]; exact ht1
  have h2 : ‖t - evalPoint (restrictPoint P v.integer) s (CC θ₀)‖ < 1 := by
    rw [evalPoint_C]; exact ht2
  show f₁ _ * (f₂ _)⁻¹ = _
  rw [hv₁ _ hπ t h1 h2, hv₂ _ hπ t h1 h2, Polynomial.eval₂_map, Polynomial.eval₂_map, hc, div_eq_mul_inv]

end
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction
