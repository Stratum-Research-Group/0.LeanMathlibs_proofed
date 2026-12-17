import Desingularization.SemistableReduction.StableCharts.HenselianMapQuotient
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
open Desingularization.HenselianFunctions.IsHenselianFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : Atlas k K v)

variable {M M' : ℕ} {j0 jt : 𝒜.ι} {μ : K} {hμ : μ ∈ 𝒜.R jt} {rm : ℝ≥0} {Y₁ Y₂ : Finset K} {jc₁ jc₂ : 𝒜.ι}
    {Pt₁ : (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → (𝒜.R jc₁ →+* F)}
    {Pt₂ : (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → (𝒜.R jc₂ →+* F)}
    {Pk₁ Pk₂ : (K →ₐ[k] F) → (Fin (M + M') → F) → (K →ₐ[k] F)}
    {U₁ U₂ : K → (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → F}
    {Mk₁ Mk₂ : (Fin (M + M') → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F)}

theorem nnnorm_chain_sub_le_on_integral_solutions (hS₁ : LetterChainState (F := F) 𝒜 j0 jt (M + M') μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : LetterChainState (F := F) 𝒜 j0 jt (M + M') μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂)
    (hμn : ∀ π ∈ 𝒜.centredPoints F jt, ‖π ⟨μ, hμ⟩‖₊ = v μ) (hμρ : v μ ≤ rm)
    (P₀ : K →ₐ[k] F) (hP₀ : IsPointOverValuation v P₀) (z₀ : Fin M → F) (hz₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) z₀)
    {q : ℕ} (hq : 0 < q) (LoV : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) v.integer))
    (hdegV : ∀ l, ∀ d ∈ (LoV l).support, d.degree < q) (b : 𝒜.R j0) (N : ℕ)
    (c : Fin N → (MvPolynomial (Fin M) v.integer →+* F) → F)
    (hSolutionBound : ∀ P : K →ₐ[k] F, IsPointOverValuation v P → ∀ z : Fin M → F, (∀ l, ‖z l‖ ≤ 1) → ∀ z' : Fin M' → F,
        (∀ l, z' l ^ q + eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) z' (LoV l) = 0) →
        (Pk₁ P (Fin.append z z') b - Pk₂ P (Fin.append z z') b) ^ N +
          ∑ j : Fin N, c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) *
            (Pk₁ P (Fin.append z z') b - Pk₂ P (Fin.append z z') b) ^ (j : ℕ) = 0)
    {j5 : 𝒜.ι} (h5 : 𝒜.le jt j5) {ν'' : K} (hν5 : NormSeenInChart F 𝒜 j5 ν'') (hν0 : ν'' ≠ 0) (hμ5 : NormSeenInChart F 𝒜 j5 (μ / ν''))
    (ϖ : K) (hϖ5 : NormSeenInChart F 𝒜 j5 ϖ)
    (f' : Fin N → (MvPolynomial (Fin M) (𝒜.R j5) →+* F) → F) (hf'0 : ∀ j, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j5) M) (f' j) 0)
    (hf'e : ∀ (j : Fin N) (P : K →ₐ[k] F) (z : Fin M → F), IsPointOverValuation v P → (∀ i, ‖z i‖ ≤ 1) →
      c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) = P (ϖ ^ (N - j)) * f' j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j5)) fun i => P ν'' * z i))
    (Lo5 : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) (𝒜.R j5)))
    (hLo5 : ∀ l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.R_le j5))) (Lo5 l) = LoV l)
    (hdeg5 : ∀ l, ∀ d ∈ (Lo5 l).support, d.degree < q)
    (hd5 : ∀ l, ∀ d ∈ (Lo5 l).support, ∀ a ∈ ((Lo5 l).coeff d).support, a.degree + d.degree ≤ q) :
    ∀ ρ : ℝ≥0, ρ * rm ≤ 1 → ρ * v ν'' ≤ 1 → ∀ π ∈ 𝒜.centredPoints F j5, ∀ (z : Fin M → F) (z' : Fin M' → F),
      (∀ l, ‖z l‖₊ ≤ ρ) → (∀ l, ‖z' l‖₊ ≤ ρ) → (∀ l, z' l ^ q + eval₂ (Desingularization.HenselianFunctions.evalPoint π z) z' (Lo5 l) = 0) →
      ∀ h0 : 𝒜.R j0 ≤ 𝒜.R j5,
      ‖Mk₁ (Fin.append z z') (π.comp (Subring.inclusion h0)) b -
        Mk₂ (Fin.append z z') (π.comp (Subring.inclusion h0)) b‖₊ ≤ v ϖ := by
  classical
  obtain ⟨hνm, hνn⟩ := hν5
  obtain ⟨hμm, hμn5⟩ := hμ5
  obtain ⟨hϖm, hϖn⟩ := hϖ5
  set ν5 : 𝒜.R j5 := ⟨ν'', hνm⟩
  obtain ⟨hfree, hfin⟩ := free_and_finite_quotient_relationIdeal ν5 hq Lo5 hdeg5
  set A5 := MvPolynomial (Fin M) (𝒜.R j5)
  set E5 := MvPolynomial (Fin M') A5 ⧸ relationIdeal ν5 q Lo5
  set φE5 : MvPolynomial (Fin (M + M')) (𝒜.R j5) →+* E5 := (Ideal.Quotient.mk (relationIdeal ν5 q Lo5)).comp splitVariablesHom
  set resc := rescalePoint (K := K) (F := F) (R := 𝒜.R jt) (R' := 𝒜.R j5) (𝒜.le_R jt j5 h5) (e := M + M')
    (⟨μ / ν'', hμm⟩ : 𝒜.R j5)
  set G : (E5 →+* F) → F := fun χ => chainDiff 𝒜 hS₁ hS₂ b (resc (χ.comp φE5))
  set cb : Fin N → (A5 →+* F) → F := fun j π' => π' (C ⟨ϖ ^ (N - j), pow_mem hϖm _⟩) * f' j π'
  set Φ : (E5 →+* F) → F := fun χ => G χ ^ N + ∑ j : Fin N, cb j (χ.comp (algebraMap A5 E5)) * G χ ^ (j : ℕ)
  have hG : Desingularization.HenselianFunctions.IsHenselianFunction ((Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j5) M).map (algebraMap A5 E5)) G :=
    isHenselianFunction_comp_of_isHenselianMap (isHenselianMap_comp (isHenselianMap_comp_splitVariablesHom (𝒜.R j5) ν5 q Lo5) (isHenselianMap_rescalePoint v (𝒜.R_le j5) (𝒜.le_R jt j5 h5) (e := M + M') (⟨μ / ν'', hμm⟩ : 𝒜.R j5))) (chainDiff_isHenselianFunction 𝒜 hS₁ hS₂ b)
  have hcb : ∀ j, Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j5) M) (cb j) := fun j => isHenselianFunction_mul ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩ ⟨0, hf'0 j⟩
  have hΦ : Desingularization.HenselianFunctions.IsHenselianFunction ((Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j5) M).map (algebraMap A5 E5)) Φ :=
    isHenselianFunction_add (isHenselianFunction_pow hG N) (isHenselianFunction_sum Finset.univ _ fun j =>
      isHenselianFunction_mul (isHenselianFunction_comp_of_isHenselianMap (isHenselianMap_comp_algebraMap_quotient (𝒜.R j5) ν5 q Lo5) (hcb j)) (isHenselianFunction_pow hG j))
  obtain ⟨Nd, d, hd, hdroot⟩ := Desingularization.HenselianFunctions.isTrueForAlgClosedUltrametric_henselianFunctionFiniteFree A5 F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j5) M) E5 Φ hΦ
  have hGval : ∀ (π' : 𝒜.R j5 →+* F) (z : Fin M → F) (z' : Fin M' → F) (χ : E5 →+* F),
      χ.comp φE5 = Desingularization.HenselianFunctions.evalPoint π' (Fin.append (fun i => π' ν5 * z i) (fun i => π' ν5 * z' i)) →
      G χ = chainDiff 𝒜 hS₁ hS₂ b (Desingularization.HenselianFunctions.evalPoint (π'.comp (Subring.inclusion (𝒜.le_R jt j5 h5)))
        fun l => π' ⟨μ, 𝒜.le_R jt j5 h5 hμ⟩ * Fin.append z z' l) := by
    intro π' z z' χ hχ
    simp only [G, hχ, finAppend_const_mul, resc, rescalePoint_evalPoint]
    congr 2
    funext l
    rw [← mul_assoc, ← map_mul]
    congr 2
    exact Subtype.ext (div_mul_cancel₀ μ hν0)
  have hπ₀ := HenselianExtensionMap.isAdmissible_and_injective_evalPoint_of_isGaussPoint 𝒜 hP₀ hz₀ j5 ν5 hν0
  have hΦ0 : ∀ χ : E5 →+* F, χ.comp (algebraMap A5 E5) = Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R j5)) (fun l => P₀ ν'' * z₀ l) →
      Φ χ = 0 := by
    intro χ hχ
    obtain ⟨σ', hrel, hcomp⟩ := exists_eval_eq_zero_of_lift_relationIdeal ν5 q Lo5 (restrictPoint P₀ (𝒜.R j5)) _ χ hχ
    obtain ⟨z', hσ', hsol⟩ := exists_solution_of_homogenized_relation (F := F) ν5 Lo5 hd5 (restrictPoint P₀ (𝒜.R j5)) (apply_ne_zero_of_isPointOverValuation hP₀ hν0) z₀ σ' hrel
    subst hσ'
    have hsolV : ∀ l, z' l ^ q + eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) z₀) z' (LoV l) = 0 := fun l => by
      rw [← hLo5, eval₂_restrictPoint_map_inclusion P₀ (𝒜.R_le j5)]; exact hsol l
    have hle := nnnorm_solution_le_one_of_degree_lt P₀ hP₀ le_rfl LoV hdegV z₀ hz₀.1 z' hsolV
    have hap : ∀ l, ‖Fin.append z₀ z' l‖ ≤ 1 := fun l => by
      have := nnnorm_finAppend_le z₀ z' 1 (fun l => by have := hz₀.1 l; exact_mod_cast this) hle l
      exact_mod_cast this
    have hGχ := hGval (restrictPoint P₀ (𝒜.R j5)) z₀ z' χ hcomp
    rw [restrictPoint_comp_inclusion] at hGχ
    have e1 := chainDiff_restrictPoint_eq_sub 𝒜 hS₁ hS₂ b P₀ hP₀ _ hap
    have hcb0 : ∀ j, cb j (χ.comp (algebraMap A5 E5)) = c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) z₀) := by
      intro j
      rw [hχ, hf'e j P₀ z₀ hP₀ hz₀.1]
      simp only [cb, Desingularization.HenselianFunctions.evalPoint]
      congr 1
      exact eval₂_C _ _ _
    have := hSolutionBound P₀ hP₀ z₀ hz₀.1 z' hsolV
    simp only [Φ, hcb0]
    rw [hGχ]
    exact e1 ▸ this
  have hd0 : ∀ i, ∀ π', Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j5) M) π' → d i π' = 0 := by
    intro i
    have h1 := (nnnorm_roots_le_iff_nnnorm_coeff_le Nd (fun i => d i (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R j5)) fun l => P₀ ν'' * z₀ l)) 0).1
      (fun w hw => by
        obtain ⟨χ, hχ, rfl⟩ := (hdroot _ hπ₀.1 w).1 hw
        rw [hΦ0 χ hχ, nnnorm_zero]) i
    rw [zero_pow (by omega)] at h1
    have h2 : d i (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R j5)) fun l => P₀ ν'' * z₀ l) = 0 :=
      nnnorm_eq_zero.1 (le_antisymm h1 zero_le)
    exact isHenselianFunction_eq_of_eq_at_injective v (𝒜.R j5) (𝒜.R_le j5) (𝒜.normal j5) (hd i) (g := fun _ => 0)
      ⟨0, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply 0) fun _ _ => by simp⟩ _ hπ₀.1 hπ₀.2 (by rw [h2])
  intro ρ hρ hρν π hπ z z' hz hz' hrel h0
  have hσ := norm_mul_le_one_of_mul_valuation_le_one 𝒜 hνm (hνn π hπ) hρν hz
  have hadm := HenselianExtensionMap.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ _ hσ
  obtain ⟨χr, hχr, hcompr⟩ := exists_lift_relationIdeal_of_eval_eq_zero ν5 q Lo5 π (fun i => π ν5 * z i) (fun i => π ν5 * z' i)
    (eval₂Hom_pow_add_homogenize_eq_zero ν5 Lo5 hd5 π z z' hrel)
  have hroot := (hdroot _ hadm (Φ χr)).2 ⟨χr, hχr, rfl⟩
  simp only [hd0 _ _ hadm, zero_mul, Finset.sum_const_zero, add_zero] at hroot
  have hΦr : Φ χr = 0 := by
    by_cases hN : Nd = 0
    · subst hN; simp at hroot
    · exact (pow_eq_zero_iff hN).1 hroot
  have hcbr : ∀ j : Fin N, ‖cb j (Desingularization.HenselianFunctions.evalPoint π fun i => π ν5 * z i)‖₊ ≤ (v ϖ) ^ (N - j) := by
    intro j
    simp only [cb]
    rw [nnnorm_mul]
    have e1 : ‖(Desingularization.HenselianFunctions.evalPoint π fun i => π ν5 * z i) (C ⟨ϖ ^ (N - j), pow_mem hϖm _⟩)‖₊ = v ϖ ^ (N - j) := by
      have := (normSeenInChart_pow 𝒜 ⟨hϖm, hϖn⟩ (N - j)).2 π hπ
      simpa [Desingularization.HenselianFunctions.evalPoint, map_pow] using this
    rw [e1]
    have e2 := (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (hf'0 j) _ hadm).1
    simp only [map_zero, sub_zero] at e2
    have e3 : ‖f' j (Desingularization.HenselianFunctions.evalPoint π fun i => π ν5 * z i)‖₊ ≤ 1 := by
      have := e2.le; exact_mod_cast this
    calc v ϖ ^ (N - j) * ‖f' j (Desingularization.HenselianFunctions.evalPoint π fun i => π ν5 * z i)‖₊ ≤ v ϖ ^ (N - j) * 1 :=
          mul_le_mul_of_nonneg_left e3 zero_le
      _ = _ := mul_one _
  have hGr := (nnnorm_roots_le_iff_nnnorm_coeff_le N (fun j => cb j (Desingularization.HenselianFunctions.evalPoint π fun i => π ν5 * z i)) (v ϖ)).2 hcbr (G χr) (by
    have := hΦr; simp only [Φ] at this; rw [hχr] at this; exact this)
  rw [hGval π z z' χr hcompr] at hGr
  have hπt := HenselianExtensionMap.comp_inclusion_mem_centredPoints 𝒜 h5 hπ
  have e3 := chainMap_sub_eq_chainDiff_evalPoint 𝒜 hS₁ hS₂ b ρ hρ _ hπt (Fin.append z z') (nnnorm_finAppend_le z z' ρ hz hz') hS₁.h0t
  have e4 : π.comp (Subring.inclusion h0) =
      (π.comp (Subring.inclusion (𝒜.le_R jt j5 h5))).comp (Subring.inclusion hS₁.h0t) := rfl
  rw [e4, e3]
  exact hGr

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
