import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.AdditiveSystemClosure
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem gaussBound_normalizedParameter_topologicalClosure [CompleteSpace Ω] (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (P : MvPolynomial (Fin X.e) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations.topologicalClosure (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a)))
    (d : Fin X.e →₀ ℕ) :
    ‖((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations.topologicalClosure (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a)).val : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations.topologicalClosure (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) →+* Ω) (P.coeff d)‖ * ∏ i, ((Y.ru⁻¹ : ℝ≥0) : ℝ) ^ d i ≤
      ‖eval₂ ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations.topologicalClosure (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a)).val : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations.topologicalClosure (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) →+* Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y) P‖ := by
  have hG := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.isGaussTuple_normalizedParameter Y
  have h := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SurfaceSubstitution.norm_coeff_mul_le_norm_eval_of_isGaussTuple hG (fun _ => inv_pos.2 Y.ru_pos)
    (map ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations.topologicalClosure (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a)).val : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations.topologicalClosure (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) →+* Ω) P) (fun d => by rw [coeff_map]; exact (P.coeff d).2) d
  rw [coeff_map, eval_map] at h
  have hn : ∀ i, ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y i‖ = ((Y.ru⁻¹ : ℝ≥0) : ℝ) := fun i => by rw [← coe_nnnorm, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.nnnorm_normalizedParameter_eq_inv_radius]
  rw [norm_prod] at h
  simpa [norm_pow, hn] using h

theorem isGaussTuple_of_gaussBound {L E : IntermediateField k Ω} (ρ : L →ₐ[k] Ω) (hρ : ∀ x, ρ x ∈ E) {e : ℕ}
    {s : Fin e → Ω} {R : ℝ≥0} (hs : ∀ i, ‖s i‖ ≤ R)
    (hG : ∀ (P : MvPolynomial (Fin e) E) d,
      ‖(E.val : E →+* Ω) (P.coeff d)‖ * ∏ i, (R : ℝ) ^ d i ≤ ‖eval₂ (E.val : E →+* Ω) s P‖) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) ρ s (fun _ => R) := by
  have hsn : ∀ i, ‖s i‖ = R := fun i => by
    refine le_antisymm (hs i) ?_
    have h := hG (X i) (Finsupp.single i 1)
    have e1 : ∏ j, (R : ℝ) ^ (Finsupp.single i 1 : Fin e →₀ ℕ) j = R := by
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [Finsupp.single_apply, Ne.symm hj])
        (by simp)]
      simp
    rw [e1, coeff_X, if_pos rfl, eval₂_X, map_one, norm_one, one_mul] at h
    exact h
  refine Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.isGaussTuple_of_norm_le hsn fun P d => ?_
  obtain ⟨P', hP'⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding.exists_map_eq_of_coeff_mem (K := E) (map (ρ : L →+* Ω) P) (fun d => by rw [coeff_map]; exact hρ _)
  have h := hG P' d
  have e1 : (E.val : E →+* Ω) (P'.coeff d) = ρ (P.coeff d) := by
    have := congrArg (coeff d) hP'; rw [coeff_map, coeff_map] at this; exact this
  have e2 : eval₂ (E.val : E →+* Ω) s P' = eval₂ (ρ : L →+* Ω) s P := by
    rw [← eval_map, hP', eval_map]
  rw [e1, e2] at h
  rw [norm_prod]
  simpa [norm_pow, hsn] using h

theorem additiveSystemValue_eq_leading_add_lower (p D : ℕ) {e : ℕ} (ψ : Fin e ⊕ Fin e → Polynomial Ω) (hdeg : ∀ j, (ψ j).natDegree ≤ D)
    (c : Ω → Ω) (hc0 : c 0 = 0) (s s' : Fin e → Ω) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.additiveSystemValue p ψ c s s' = ∑ j, c ((ψ (Sum.inl j)).coeff D) * s j ^ p ^ D +
      ∑ j, c ((ψ (Sum.inr j)).coeff D) * s' j ^ p ^ D +
      ∑ j, ∑ i ∈ Finset.range D, c ((ψ j).coeff i) * Sum.elim s s' j ^ p ^ i := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.additiveSystemValue
  have h : ∀ j, (ψ j).sum (fun i z => c z * Sum.elim s s' j ^ p ^ i) =
      ∑ i ∈ Finset.range (D + 1), c ((ψ j).coeff i) * Sum.elim s s' j ^ p ^ i := fun j =>
    Polynomial.sum_over_range' _ (fun n => by simp [hc0]) (D + 1) (Nat.lt_succ_of_le (hdeg j))
  simp_rw [h, Finset.sum_range_succ, Finset.sum_add_distrib, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

theorem norm_lowerDegree_sum_lt {p D e : ℕ} (hp : 1 < p) {R : ℝ} (hR : 1 < R) (ψ : Fin e ⊕ Fin e → Polynomial Ω) (c : Ω → Ω)
    (hc : ∀ j i, ‖c ((ψ j).coeff i)‖ ≤ 1) (x : Fin e ⊕ Fin e → Ω) (hx : ∀ j, ‖x j‖ ≤ R) :
    ‖∑ j, ∑ i ∈ Finset.range D, c ((ψ j).coeff i) * x j ^ p ^ i‖ < R ^ p ^ D := by
  have hpos : 0 < R ^ p ^ D := pow_pos (by linarith) _
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_sum_lt_of_forall_norm_lt _ _ hpos fun j _ => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_sum_lt_of_forall_norm_lt _ _ hpos fun i hi => ?_
  rw [norm_mul, norm_pow]
  have h1 : ‖x j‖ ^ p ^ i ≤ R ^ p ^ i := pow_le_pow_left₀ (norm_nonneg _) (hx j) _
  have h2 : R ^ p ^ i < R ^ p ^ D :=
    pow_lt_pow_right₀ hR (Nat.pow_lt_pow_right hp (Finset.mem_range.1 hi))
  calc ‖c ((ψ j).coeff i)‖ * ‖x j‖ ^ p ^ i ≤ 1 * R ^ p ^ i :=
        mul_le_mul (hc j i) h1 (by positivity) zero_le_one
    _ < R ^ p ^ D := by rw [one_mul]; exact h2

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound
