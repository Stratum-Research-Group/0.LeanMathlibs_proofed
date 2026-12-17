import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.Orthogonality
open Filter Topology
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E] (F : Subfield E)

theorem exists_orthogonal_decomposition (hF : IsComplete (F : Set E)) : ∀ (r : ℕ) (c : Fin r → E) (θ : ℝ), 0 < θ → θ < 1 →
    ∃ (m : ℕ) (π : Fin m → E) (x : Fin m → Fin r → E), (∀ k s, x k s ∈ F) ∧
      (∀ s, c s = ∑ k, π k * x k s) ∧ IsOrthogonal F θ π := by
  intro r
  induction r with
  | zero =>
    intro c θ _ _
    exact ⟨0, Fin.elim0, fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun s => Fin.elim0 s,
      fun _ _ k => Fin.elim0 k⟩
  | succ r ih =>
    intro c θ hθ0 hθ1
    set θ₁ := Real.sqrt θ with hθ₁
    have hθ₁0 : 0 < θ₁ := Real.sqrt_pos.2 hθ0
    have hθθ : θ₁ * θ₁ = θ := Real.mul_self_sqrt hθ0.le
    have hθ₁1 : θ₁ < 1 := by nlinarith
    obtain ⟨m, π, x, hxF, hc, ho⟩ := ih (fun s => c (Fin.castSucc s)) θ₁ hθ₁0 hθ₁1
    set v := c (Fin.last r) with hv
    let S := {l : Fin m → E // ∀ k, l k ∈ F}
    set D := ⨅ l : S, ‖v - ∑ k, π k * l.1 k‖ with hDdef
    have hbdd : BddBelow (Set.range fun l : S => ‖v - ∑ k, π k * l.1 k‖) :=
      ⟨0, by rintro _ ⟨l, rfl⟩; exact norm_nonneg _⟩
    haveI hne : Nonempty S := ⟨⟨0, fun k => F.zero_mem⟩⟩
    have hD0 : 0 ≤ D := le_ciInf fun l => norm_nonneg _
    have hDle : ∀ l : Fin m → E, (∀ k, l k ∈ F) → D ≤ ‖v - ∑ k, π k * l k‖ := fun l hl =>
      ciInf_le hbdd (⟨l, hl⟩ : S)
    rcases hD0.eq_or_lt with hD | hD
    · obtain ⟨μ, hμF, hμ⟩ := mem_span_of_dist_lt F hF hθ₁0 ho v (fun ε hε => by
        obtain ⟨l, hl⟩ := exists_lt_of_ciInf_lt (show D < ε by rw [← hD]; exact hε)
        exact ⟨l.1, l.2, hl⟩)
      refine ⟨m, π, fun k => Fin.lastCases (μ k) (fun s => x k s), fun k s => ?_, fun s => ?_,
        ho.mono F (by nlinarith)⟩
      · induction s using Fin.lastCases with
        | last => simpa using hμF k
        | cast s => simpa using hxF k s
      · induction s using Fin.lastCases with
        | last => simpa using hμ
        | cast s => simpa using hc s
    · obtain ⟨l, hl⟩ := exists_lt_of_ciInf_lt (show D < D / θ₁ by
        rw [lt_div_iff₀ hθ₁0]; nlinarith)
      set w := v - ∑ k, π k * l.1 k with hw
      refine ⟨m + 1, fun k => Fin.lastCases w π k,
        fun k s => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) s)
          (fun k₀ => Fin.lastCases (l.1 k₀) (fun s₀ => x k₀ s₀) s) k, fun k s => ?_, fun s => ?_, ?_⟩
      · induction k using Fin.lastCases with
        | last =>
          induction s using Fin.lastCases with
          | last => simpa using F.one_mem
          | cast s => simpa using F.zero_mem
        | cast k =>
          induction s using Fin.lastCases with
          | last => simpa using l.2 k
          | cast s => simpa using hxF k s
      · rw [Fin.sum_univ_castSucc]
        induction s using Fin.lastCases with
        | last => simp [hw, hv]
        | cast s => simpa using hc s
      · intro μ hμ k
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        set μL := μ (Fin.last m)
        set T := ∑ i : Fin m, π i * μ (Fin.castSucc i) + w * μL with hT
        have hA : ‖μL‖ * D ≤ ‖T‖ := by
          by_cases hz : μL = 0
          · rw [hz, norm_zero, zero_mul]; exact norm_nonneg _
          · set l₂ : Fin m → E := fun k => l.1 k - μ (Fin.castSucc k) / μL
            have hl₂ : ∀ k, l₂ k ∈ F := fun k =>
              F.sub_mem (l.2 k) (F.div_mem (hμ _) (hμ _))
            have e : T = μL * (v - ∑ k, π k * l₂ k) := by
              have e1 : ∑ k, π k * l₂ k = ∑ k, π k * l.1 k - (∑ k, π k * μ (Fin.castSucc k)) / μL := by
                rw [Finset.sum_div, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun k _ => by simp only [l₂]; ring
              rw [e1, hT, hw]
              field_simp
              ring
            rw [e, norm_mul]
            exact mul_le_mul_of_nonneg_left (hDle l₂ hl₂) (norm_nonneg _)
        have hwl : ‖w‖ ≤ D / θ₁ := hl.le
        have he : ‖w * μL‖ ≤ ‖T‖ / θ₁ := by
          rw [norm_mul, le_div_iff₀ hθ₁0]
          have := mul_le_mul_of_nonneg_right hwl (norm_nonneg μL)
          rw [div_mul_eq_mul_div, le_div_iff₀ hθ₁0] at this
          nlinarith [norm_nonneg μL, norm_nonneg w]
        have hT0 : 0 ≤ ‖T‖ := norm_nonneg _
        have hTd : ‖T‖ ≤ ‖T‖ / θ₁ := by rw [le_div_iff₀ hθ₁0]; nlinarith
        induction k using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last]
          have := mul_le_mul_of_nonneg_left he hθ₁0.le
          rw [mul_div_cancel₀ _ hθ₁0.ne'] at this
          rw [norm_mul] at this
          calc θ * (‖w‖ * ‖μL‖) = θ₁ * (θ₁ * (‖w‖ * ‖μL‖)) := by rw [← hθθ]; ring
            _ ≤ 1 * (θ₁ * (‖w‖ * ‖μL‖)) := by
                apply mul_le_mul_of_nonneg_right hθ₁1.le; positivity
            _ ≤ ‖T‖ := by rw [one_mul]; nlinarith [norm_nonneg w, norm_nonneg μL]
        | cast k =>
          simp only [Fin.lastCases_castSucc]
          have h1 := ho (fun i => μ (Fin.castSucc i)) (fun i => hμ _) k
          have hwT : ‖∑ i : Fin m, π i * μ (Fin.castSucc i)‖ ≤ ‖T‖ / θ₁ := by
            have e : ∑ i : Fin m, π i * μ (Fin.castSucc i) = T + -(w * μL) := by rw [hT]; ring
            rw [e]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hTd ?_)
            rw [norm_neg]; exact he
          have h2 := h1.trans hwT
          rw [le_div_iff₀ hθ₁0] at h2
          calc θ * (‖π k‖ * ‖μ (Fin.castSucc k)‖) = θ₁ * (‖π k‖ * ‖μ (Fin.castSucc k)‖) * θ₁ := by
                rw [← hθθ]; ring
            _ ≤ ‖T‖ := h2

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition
