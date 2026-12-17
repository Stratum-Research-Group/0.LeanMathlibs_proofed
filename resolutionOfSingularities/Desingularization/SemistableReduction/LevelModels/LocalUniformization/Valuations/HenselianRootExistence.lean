import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.NewtonLimitInCompletion
open MvPolynomial Filter Topology
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.MultivariateHensel
open Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ClosureInCompletion

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) {n : ℕ}

theorem exists_toCompletion_eq_of_isSeparable [IsAlgClosed Ω] (E : IntermediateField k Ω) (Y : Completion w) (hY : IsSeparable E Y) :
    ∃ a : Ω, toCompletion w a = Y ∧ IsSeparable E a := by
  have hi := hY.isIntegral
  set f := minpoly E Y with hf
  have hfm : f.Monic := minpoly.monic hi
  set g := f.map (algebraMap E Ω) with hg
  have hgm : g.Monic := hfm.map _
  have hroots : (g.roots).map (toCompletion w) = (g.map (toCompletion w)).roots :=
    Polynomial.roots_map_of_injective_of_card_eq_natDegree (toCompletion w).injective
      IsAlgClosed.card_roots_eq_natDegree
  have hYr : Y ∈ (g.map (toCompletion w)).roots := by
    rw [Polynomial.mem_roots (hgm.map _).ne_zero, Polynomial.IsRoot, hg, Polynomial.map_map]
    have := minpoly.aeval E Y
    rw [Polynomial.aeval_def, ← Polynomial.eval_map] at this
    exact this
  rw [← hroots, Multiset.mem_map] at hYr
  obtain ⟨a, ha, rfl⟩ := hYr
  refine ⟨a, rfl, ?_⟩
  have haf : Polynomial.aeval a f = 0 := by
    rw [Polynomial.mem_roots hgm.ne_zero, Polynomial.IsRoot, hg, Polynomial.eval_map,
      ← Polynomial.aeval_def] at ha
    exact ha
  have hmin : f = minpoly E a := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) haf hfm
  unfold IsSeparable at hY ⊢
  rw [← hmin]; exact hY

theorem exists_root_mem_of_henselization_eq [IsAlgClosed Ω] (E : IntermediateField k Ω) (hE : henselization w E = (E : Set Ω))
    (G : Fin n → MvPolynomial (Fin n) Ω) (hG : ∀ i, CoeffsValuationLeOne w (G i)) (hGE : ∀ i d, (G i).coeff d ∈ E)
    (X₀ : Fin n → Ω) (hX₀ : ∀ j, w (X₀ j) ≤ 1) (hX₀E : ∀ j, X₀ j ∈ E) (r t : ℝ≥0)
    (hr : w (jacobianMatrix G X₀).det = r) (hr0 : r ≠ 0) (ht : t < 1)
    (hg0 : ∀ i, w (eval X₀ (G i)) ≤ r * (r * t)) :
    ∃ X : Fin n → Ω, (∀ j, X j ∈ E) ∧ (∀ i, eval X (G i) = 0) ∧ ∀ j, w (X j - X₀ j) ≤ r * t := by
  set x := newtonSeq G X₀ with hx
  have hs := valuation_newtonSeq_estimates w G hG X₀ hX₀ r t hr hr0 ht hg0
  obtain ⟨Y, hY, hYb⟩ := exists_tendsto_toCompletion_of_geometric w x r t ht (fun m j => (hs m).2 j)
  have hb0 : Tendsto (fun m : ℕ => ((r * (r * t ^ (m + 1)) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (t : ℝ)) (by positivity)
      (by exact_mod_cast ht)).comp (tendsto_add_atTop_nat 1)
    have h2 := h1.const_mul ((r : ℝ) * r)
    simp only [mul_zero] at h2
    refine h2.congr fun m => ?_
    simp only [Function.comp_apply]; push_cast; ring
  have hGY : ∀ i, eval Y (map (toCompletion w) (G i)) = 0 := fun i =>
    eval_map_toCompletion_eq_zero_of_tendsto w x Y hY (G i) _ (fun m => by exact_mod_cast (hs m).1.2.2 i) hb0
  have hdet : ‖(jacobianMatrixCompletion w G Y).det‖ = r := norm_det_jacobianMatrixCompletion_of_tendsto w G x Y hY r (fun m => (hs m).1.2.1)
  have hlift : ∀ i, ∃ P : MvPolynomial (Fin n) E, map (algebraMap E Ω) P = G i := fun i =>
    (mem_range_map_iff_coeffs_subset).2 (by
      intro c hc
      obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, hGE i d⟩, rfl⟩)
  choose GE hGE' using hlift
  have hae : ∀ P : MvPolynomial (Fin n) E, aeval Y P = eval Y (map (toCompletion w) (map (algebraMap E Ω) P)) :=
    fun P => by rw [MvPolynomial.map_map, MvPolynomial.eval_map]; rfl
  have hsep : ∀ j, IsSeparable E (Y j) := by
    refine isSeparable_of_det_jacobian_ne_zero GE Y (fun i => ?_) ?_
    · rw [hae, hGE', hGY]
    · have : (Matrix.of fun i j => aeval Y (pderiv j (GE i))) = jacobianMatrixCompletion w G Y := by
        ext i j
        rw [Matrix.of_apply, hae, ← pderiv_map, ← pderiv_map, hGE']; rfl
      rw [this]
      intro h
      rw [h, norm_zero] at hdet
      exact hr0 (by exact_mod_cast hdet.symm)
  choose a ha using fun j => exists_toCompletion_eq_of_isSeparable w E (Y j) (hsep j)
  have hYa : (fun j => toCompletion w (a j)) = Y := funext fun j => (ha j).1
  have hrpos : 0 < r := pos_iff_ne_zero.2 hr0
  have hdist : ∀ m j, w (a j - x m j) ≤ r * t ^ (m + 1) := fun m j => by
    have h := hYb m j
    rw [← (ha j).1, ← map_sub, norm_toCompletion] at h
    exact_mod_cast h
  refine ⟨a, fun j => ?_, fun i => ?_, fun j => ?_⟩
  · have hmem : a j ∈ henselization w E := by
      refine ⟨(ha j).2, fun ε hε => ?_⟩
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (x := ε / r) (div_pos hε hrpos) ht
      refine ⟨x m j, newtonSeq_mem E.toSubfield G (fun i d => hGE i d) X₀ hX₀E m j, ?_⟩
      calc w (a j - x m j) ≤ r * t ^ (m + 1) := hdist m j
        _ ≤ r * t ^ m := mul_le_mul' le_rfl (pow_le_pow_of_le_one (by positivity) ht.le (by omega))
        _ < r * (ε / r) := by gcongr
        _ = ε := by field_simp
    rw [hE] at hmem; exact hmem
  · apply (toCompletion w).injective
    rw [map_zero, ← eval_map_ringHom, hYa, hGY]
  · simpa [hx, newtonSeq] using hdist 0 j

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.MultivariateHensel
