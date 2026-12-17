import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.FiberSupNorm
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.BestApproximation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

namespace FiberTaylor

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M]

lemma mul_mem_span (K' : Subfield M) (c : K') {x : M} {S : Set M}
    (hx : x ∈ Submodule.span K' S) : (c : M) * x ∈ Submodule.span K' S := by
  have h := Submodule.smul_mem _ c hx
  rw [Algebra.smul_def] at h
  exact h

theorem isOrthogonal_basis (K' : Subfield M) (hK : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K') : ∀ (r : ℕ) (v : Fin r → M),
    ∃ (r₀ : ℕ) (σ : Fin r₀ → Fin r) (e : Fin r₀ → M), (∀ i, e i ≠ 0) ∧
      (∀ (μ : Fin r₀ → K') i, ‖(μ i : M)‖ * ‖e i‖ ≤ ‖∑ i', (μ i' : M) * e i'‖) ∧
      (∀ i, e i ∈ Submodule.span K' (Set.range (v ∘ σ))) ∧
      ∀ s, v s ∈ Submodule.span K' (Set.range e) := by
  intro r
  induction r with
  | zero =>
    intro v
    exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun _ i => i.elim0, fun i => i.elim0,
      fun s => s.elim0⟩
  | succ r ih =>
    intro v
    obtain ⟨r₀, σ, e, hne, horth, hspe, hspv⟩ := ih (fun s => v (Fin.castSucc s))
    obtain ⟨c, hc⟩ := bestApproximation M K' hK 1 r₀ (fun i _ => e i) (fun _ => v (Fin.last r))
    have hc' : ∀ c' : Fin r₀ → K', ‖v (Fin.last r) - ∑ i, (c i : M) * e i‖ ≤
        ‖v (Fin.last r) - ∑ i, (c' i : M) * e i‖ := by
      intro c'
      have h := hc c'
      have key : ∀ c'' : Fin r₀ → K', ((fun _ : Fin 1 => v (Fin.last r)) -
          ∑ i, (c'' i : M) • (fun _ : Fin 1 => e i)) =
            fun _ => v (Fin.last r) - ∑ i, (c'' i : M) * e i := by
        intro c''; funext x; simp [Finset.sum_apply]
      rw [key, key, pi_norm_const, pi_norm_const] at h
      exact h
    set e' := v (Fin.last r) - ∑ i, (c i : M) * e i with he'
    have hsum_mem : ∀ (T : Set M), (∀ i, e i ∈ Submodule.span K' T) →
        ∑ i, (c i : M) * e i ∈ Submodule.span K' T := fun T hT =>
      Submodule.sum_mem _ fun i _ => mul_mem_span K' (c i) (hT i)
    by_cases h0 : e' = 0
    · refine ⟨r₀, Fin.castSucc ∘ σ, e, hne, horth, fun i => hspe i, fun s => ?_⟩
      refine Fin.lastCases ?_ (fun s' => hspv s') s
      have hv : v (Fin.last r) = ∑ i, (c i : M) * e i := sub_eq_zero.1 h0
      rw [hv]
      exact hsum_mem _ fun i => Submodule.subset_span ⟨i, rfl⟩
    · let σ'' : Fin (r₀ + 1) → Fin (r + 1) := Fin.snoc (fun i => Fin.castSucc (σ i)) (Fin.last r)
      let e'' : Fin (r₀ + 1) → M := Fin.snoc e e'
      have hσc : ∀ i, σ'' (Fin.castSucc i) = Fin.castSucc (σ i) := fun i => by simp [σ'']
      have hσl : σ'' (Fin.last r₀) = Fin.last r := by simp [σ'']
      have hec : ∀ i, e'' (Fin.castSucc i) = e i := fun i => by simp [e'']
      have hel : e'' (Fin.last r₀) = e' := by simp [e'']
      have hmono : Submodule.span K' (Set.range ((fun s => v (Fin.castSucc s)) ∘ σ)) ≤
          Submodule.span K' (Set.range (v ∘ σ'')) := by
        refine Submodule.span_mono ?_
        rintro _ ⟨l, rfl⟩
        exact ⟨Fin.castSucc l, by simp [hσc]⟩
      have hmono2 : Submodule.span K' (Set.range e) ≤ Submodule.span K' (Set.range e'') := by
        refine Submodule.span_mono ?_
        rintro _ ⟨l, rfl⟩
        exact ⟨Fin.castSucc l, hec l⟩
      have he'mem : e' ∈ Submodule.span K' (Set.range (v ∘ σ'')) := by
        refine Submodule.sub_mem _ (Submodule.subset_span ⟨Fin.last r₀, by simp [hσl]⟩) ?_
        exact hsum_mem _ fun i => hmono (hspe i)
      refine ⟨r₀ + 1, σ'', e'', ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [hel]; exact h0
        · rw [hec]; exact hne i'
      · intro μ i
        have hsplit : ∑ i', (μ i' : M) * e'' i' =
            (∑ i', (μ (Fin.castSucc i') : M) * e i') + (μ (Fin.last r₀) : M) * e' := by
          rw [Fin.sum_univ_castSucc]; simp only [hec, hel]
        rw [hsplit]
        set S0 := ∑ i', (μ (Fin.castSucc i') : M) * e i' with hS0
        have ht : ‖(μ (Fin.last r₀) : M)‖ * ‖e'‖ ≤ ‖S0 + (μ (Fin.last r₀) : M) * e'‖ := by
          by_cases hμ : (μ (Fin.last r₀) : M) = 0
          · rw [hμ, norm_zero, zero_mul]; exact norm_nonneg _
          · let c' : Fin r₀ → K' := fun i => c i - μ (Fin.castSucc i) / μ (Fin.last r₀)
            have key : S0 + (μ (Fin.last r₀) : M) * e' =
                (μ (Fin.last r₀) : M) * (v (Fin.last r) - ∑ i, (c' i : M) * e i) := by
              have hh : ∀ i, (μ (Fin.last r₀) : M) * (((μ (Fin.castSucc i) : M) /
                  (μ (Fin.last r₀) : M)) * e i) = (μ (Fin.castSucc i) : M) * e i := fun i => by
                field_simp
              simp only [c', Subfield.coe_sub, Subfield.coe_div, sub_mul, Finset.sum_sub_distrib,
                mul_sub, he', hS0]
              rw [Finset.mul_sum (s := Finset.univ) (f := fun i => (μ (Fin.castSucc i) : M) /
                (μ (Fin.last r₀) : M) * e i)]
              simp only [hh]
              ring
            rw [key, norm_mul]
            exact mul_le_mul_of_nonneg_left (hc' c') (norm_nonneg _)
        have hS : ‖S0‖ ≤ ‖S0 + (μ (Fin.last r₀) : M) * e'‖ := by
          have hdec : S0 = (S0 + (μ (Fin.last r₀) : M) * e') + -((μ (Fin.last r₀) : M) * e') := by
            ring
          rw [hdec]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [← hdec]
          · rw [norm_neg, norm_mul, ← hdec]; exact ht
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [hel]; exact ht
        · rw [hec]; exact (horth (fun i => μ (Fin.castSucc i)) i').trans hS
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [hel]; exact he'mem
        · rw [hec]; exact hmono (hspe i')
      · intro s
        refine Fin.lastCases ?_ (fun s' => hmono2 (hspv s')) s
        have hv : v (Fin.last r) = e' + ∑ i, (c i : M) * e i := by rw [he']; ring
        rw [hv]
        refine Submodule.add_mem _ (Submodule.subset_span ⟨Fin.last r₀, hel⟩) ?_
        exact hsum_mem _ fun i => Submodule.subset_span ⟨Fin.castSucc i, hec i⟩
end

end FiberTaylor
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
