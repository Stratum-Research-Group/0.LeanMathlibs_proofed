import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.HenselianFunctionComposition
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {L : IntermediateField k Ω}

noncomputable def appendSlope (D : PushedEmbeddingData X L) : Fin (1 + X.e) → Ω := Fin.append ![D.Y.u] D.Y.s'

theorem pos_append_parameterNorm_one (D : PushedEmbeddingData X L) : ∀ i, 0 < (Fin.append ![D.Y.ru] 1 : Fin (1 + X.e) → ℝ≥0) i := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]; fin_cases i; simpa using D.Y.ru_pos
  · rw [Fin.append_right]; simp

theorem isGaussTuple_appendSlope (D : PushedEmbeddingData X L) : IsGaussTuple (normValuation Ω) K.val (appendSlope D) (Fin.append ![D.Y.ru] 1) := by
  have h : 1 + X.e ≤ 1 + (X.e + X.e) := by omega
  have h1 := isGaussTuple_comp_injective D.hgauss (Fin.castLE_injective h)
  have e1 : (Fin.append ![D.Y.u] (Fin.append D.Y.s' D.Y.c)) ∘ Fin.castLE h = appendSlope D := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have : Fin.castLE h (Fin.castAdd X.e i) = Fin.castAdd (X.e + X.e) i := Fin.ext (by simp)
      simp [appendSlope, this]
    · have : Fin.castLE h (Fin.natAdd 1 i) = Fin.natAdd 1 (Fin.castAdd X.e i) := Fin.ext (by simp)
      simp [appendSlope, this]
  have e2 : (Fin.append ![D.Y.ru] (1 : Fin (X.e + X.e) → ℝ≥0)) ∘ Fin.castLE h =
      (Fin.append ![D.Y.ru] 1 : Fin (1 + X.e) → ℝ≥0) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have : Fin.castLE h (Fin.castAdd X.e i) = Fin.castAdd (X.e + X.e) i := Fin.ext (by simp)
      simp [this]
    · have : Fin.castLE h (Fin.natAdd 1 i) = Fin.natAdd 1 (Fin.castAdd X.e i) := Fin.ext (by simp)
      simp [this]
  rw [e1, e2] at h1
  exact isGaussTuple_of_le (base_le D) h1

theorem finite_trdeg (X : ChartTowerData p K a FF ℓA) : Algebra.trdeg k K < Cardinal.aleph0 := by
  rw [← X.C₃.dim_eq]; exact Cardinal.natCast_lt_aleph0

theorem exists_isometric_algEquiv_extending [Desingularization.PerfectBaseField k] (hB : LargeField k Ω) (D : PushedEmbeddingData X L) (P₀ : K →ₐ[k] Ω) (hO : IsOverValuation (normValuation Ω) P₀)
    (s'' : Fin X.e → Ω)
    (hG : IsGaussTuple (normValuation Ω) P₀.fieldRange.val (Fin.append ![D.Y.u] s'') (Fin.append ![D.Y.ru] 1)) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ x : K, j x = P₀ x) ∧ j D.Y.u = D.Y.u ∧
      ∀ i, j (D.Y.s' i) = s'' i := by
  have hP : ∀ x : K, ‖P₀ x‖ = ‖(x : Ω)‖ := fun x => by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) (hO x)
    simpa [normValuation_apply] using this
  obtain ⟨χ, hχK, hχb⟩ := exists_algHom_adjoinTuple_extend P₀ (eval₂Hom_injective_of_isGaussTuple (isGaussTuple_appendSlope D) (pos_append_parameterNorm_one D))
    (eval₂Hom_injective_of_isGaussTuple_fieldRange P₀ hG (pos_append_parameterNorm_one D))
  have hc : χ.comp (IntermediateField.inclusion le_sup_left) = P₀ := AlgHom.ext hχK
  have hG' : IsGaussTuple (normValuation Ω) (χ.comp (IntermediateField.inclusion le_sup_left)) (Fin.append ![D.Y.u] s'')
      (Fin.append ![D.Y.ru] 1) := by
    rw [hc]; exact isGaussTuple_of_map_mem (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩) hG
  have hiso := norm_apply_eq_of_isGaussTuple (isGaussTuple_appendSlope D) χ (fun x => by rw [hχK]; exact hP x) hχb hG'
  have htr : Algebra.trdeg k (adjoinTuple K (appendSlope D)) < Cardinal.aleph0 :=
    trdeg_sup_finite_of_fg K _ (finite_trdeg X) (fg_adjoin_of_finite (finite_range _))
  obtain ⟨j, hj, hjχ⟩ := hB.ext (adjoinTuple K (appendSlope D)) htr χ hiso
  refine ⟨j, hj, fun x => ?_, ?_, fun i => ?_⟩
  · rw [← hχK x]; exact hjχ (IntermediateField.inclusion le_sup_left x)
  · have := (hjχ ⟨appendSlope D (Fin.castAdd X.e 0), mem_adjoinTuple K (appendSlope D) _⟩).trans (hχb _)
    simpa [appendSlope] using this
  · have := (hjχ ⟨appendSlope D (Fin.natAdd 1 i), mem_adjoinTuple K (appendSlope D) _⟩).trans (hχb _)
    simpa [appendSlope] using this

end PushedEmbedding
end Desingularization.SemistableReduction.FormalFlows
