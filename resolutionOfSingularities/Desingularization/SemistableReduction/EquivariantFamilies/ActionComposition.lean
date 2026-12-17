import Desingularization.SemistableReduction.EquivariantFamilies.HenselianRootLift
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.LetterComposition
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.HenselianFunctions.IsHenselianFunction

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [IsUltrametricDist F] [Algebra k F]

theorem exists_act_act_eq_mul_henselianFunction [CompleteSpace F] {a b n : ℕ} (ℓA : HenselianPointAction k v F a) (ℓB : HenselianPointAction k v F b)
    (hA : PreservesClass ℓA) (σA : Fin a → Fin n) (σB : Fin b → Fin n) (f : K) (hf : f ≠ 0) :
    ∃ c : v.integer, v (c : K) = 1 ∧ ∃ g : (MvPolynomial (Fin n) v.integer →+* F) → F,
      Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) g (C c) ∧ ∀ P s, IsPointOverValuation v P → (∀ i, ‖s i‖ ≤ 1) →
        ℓB.act (ℓA.act P (fun i => s (σA i))) (fun i => s (σB i)) f =
          P f * g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) := by
  by_cases hex : ∃ P₀ : K →ₐ[k] F, IsPointOverValuation v P₀
  swap
  · exact ⟨1, by simp, fun _ => 1, isHenselianFunctionWithResidue_one, fun P _ hP _ => absurd ⟨P, hP⟩ hex⟩
  obtain ⟨P₀, hP₀⟩ := hex
  choose h hh1 hh2 using exists_henselianFunction_eq_act_of_preservesClass ℓA hA P₀ hP₀ σA
  obtain ⟨cA, hcA, gA, hgA, hactA⟩ := ℓA.hf f hf
  obtain ⟨cB, hcB, gB, hgB, hactB⟩ := ℓB.hf f hf
  obtain ⟨p, z, hz, hgBz⟩ := hgB
  obtain ⟨G, y, hG, hy1, hy2⟩ := exists_lift_equations_henselian_root σB h hh1 p
  obtain ⟨z', hz'⟩ := MvPolynomial.map_surjective (σ := Fin p.m) _
    (MvPolynomial.map_surjective (σ := Fin b) _ (symbolEval_surjective (R := v.integer))) z
  have hg' : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) (fun π => eval₂ (evalSymbols σB h π) (y π) z') (C cB) := by
    refine Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_eval₂ (evalSymbols σB h) ((Ideal.Quotient.mk _).comp (symbolResidueHom σB)) (isHenselianFunctionWithResidue_evalSymbols _ σB h hh1) y
      (fun l => rename σB (p.y₀ l)) hy1 z' (C cB) ?_
    rw [eval₂_symbolResidueHom_mk_rename, hz']
    refine Ideal.Quotient.eq.2 ?_
    have := rename_mem_maximalIdealMvPolynomial σB _ hz
    rw [map_sub, rename_C] at this
    rw [← neg_sub]; exact neg_mem this
  refine ⟨cA * cB, by simp [hcA, hcB], fun π => gA (π.comp
    (rename σA : MvPolynomial (Fin a) v.integer →ₐ[v.integer] _).toRingHom) *
      eval₂ (evalSymbols σB h π) (y π) z', ?_, ?_⟩
  · have := Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul (isHenselianFunctionWithResidue_comp_rename σA hgA) hg'
    rw [rename_C, ← map_mul] at this; exact this
  · intro P s hP hs
    have hsA : ∀ i, ‖s (σA i)‖ ≤ 1 := fun i => hs _
    have hsB : ∀ i, ‖s (σB i)‖ ≤ 1 := fun i => hs _
    have hgr := hA P _ hP hsA
    have hP' := isPointOverValuation_of_sameGraded hP hgr
    have hTπ : evalSymbols σB h (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) =
        (Desingularization.HenselianFunctions.evalPoint (restrictPoint (ℓA.act P (fun i => s (σA i))) v.integer) (fun i => s (σB i))).comp
          (map (symbolEval v.integer)) := by
      apply MvPolynomial.ringHom_ext
      · intro q
        have e : eval₂Hom (Int.castRingHom F) (fun c => h c (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s)) =
            ((Desingularization.HenselianFunctions.evalPoint (restrictPoint (ℓA.act P (fun i => s (σA i))) v.integer) (fun i => s (σB i))).comp C).comp
              (symbolEval v.integer) := by
          apply MvPolynomial.ringHom_ext
          · intro z; simp
          · intro c; simp [symbolEval, Desingularization.HenselianFunctions.evalPoint, restrictPoint, hh2 c P s hP hs]
        simp only [evalSymbols, coe_eval₂Hom, eval₂_C, RingHom.comp_apply, map_C]
        exact congrArg (fun φ => φ q) e
      · intro i; simp [evalSymbols, Desingularization.HenselianFunctions.evalPoint]
    have hsol : p.IsHenselSolution (Desingularization.HenselianFunctions.evalPoint (restrictPoint (ℓA.act P (fun i => s (σA i))) v.integer) (fun i => s (σB i)))
        (y (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s)) := by
      refine ⟨fun i => ?_, fun l => ?_⟩
      · have := hy2 _ (isAdmissible_evalPoint_of_isPointOverValuation hP hs) i
        rw [hTπ, ← eval₂_map, hG i] at this; exact this
      · have h1 := (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (hy1 l) _ (isAdmissible_evalPoint_of_isPointOverValuation hP hs)).1
        have h2 : ‖Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s (rename σB (p.y₀ l)) -
            Desingularization.HenselianFunctions.evalPoint (restrictPoint (ℓA.act P (fun i => s (σA i))) v.integer) (fun i => s (σB i)) (p.y₀ l)‖ < 1 := by
          simp only [Desingularization.HenselianFunctions.evalPoint, coe_eval₂Hom]
          rw [eval₂_rename, norm_sub_rev]
          refine norm_eval₂_sub_lt_one (restrictPoint P v.integer) (restrictPoint (ℓA.act P (fun i => s (σA i))) v.integer)
            (fun i => s (σB i)) hsB (fun r => ?_) (p.y₀ l)
          by_cases hr : (r : K) = 0
          · simp [restrictPoint, hr]
          · exact (hgr r hr).trans_le (norm_restrictPoint_le_one hP r)
        exact Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_sub_lt_of_lt_of_lt h1 h2
    rw [hactB _ _ hP' hsB, hgBz _ (isAdmissible_evalPoint_of_isPointOverValuation hP' hsB) _ hsol, hactA P _ hP hsA]
    have e3 : eval₂ (evalSymbols σB h (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s)) (y (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s)) z' =
        eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (ℓA.act P (fun i => s (σA i))) v.integer) (fun i => s (σB i)))
          (y (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s)) z := by
      rw [hTπ, ← eval₂_map, hz']
    show _ = P f * (gA ((Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s).comp _) * _)
    rw [e3, evalPoint_comp_rename]; ring

end Desingularization.SemistableReduction.EquivariantActions.LetterComposition
