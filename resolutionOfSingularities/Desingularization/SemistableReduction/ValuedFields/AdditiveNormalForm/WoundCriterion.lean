import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.IntegralTranslate
open Finset MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AnisotropicForm

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

theorem isWound_criterion {p : ℕ} [Fact p.Prime] (hBasicTower : basicTower.{u}) (hCharacterExtension : characterExtension.{u})
    (hSplitCharacter : splitCharacter.{u} p) : DimensionThree.ExistsFrame.{u} p := by
  intro κ _ _ j m u J hu hJ hW E _ _ _hroots φ₁ φ₂ e b hφ hob τ hτ hV
  let _ : Algebra κ E := φ₁.toAlgebra
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨hmo, hUT, hsub, hsubs, hext⟩ := hBasicTower
  obtain ⟨mo, hgood⟩ := hmo m
  have hφle : ∀ (ψ : κ →+* E) (hψ : ∀ x, x ≠ 0 → ‖ψ x‖ = 1) c, ‖ψ c‖ ≤ 1 := fun ψ hψ c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hψ c hc).le
  have hO : ∀ c, algebraMap κ E c ∈ ball E := hφle φ₁ (fun x hx => (hφ x hx).1)
  have claim : ∀ (n : ℕ) (T : Tower κ m n), ∀ g ∈ T.image E,
      integralBasis mo (ball E) ((extension (algebraMap κ E) J).map (substitution g).toLinearMap) →
      ∀ a l, g a l ∈ ball E := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro T g hg hI
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨x, hx⟩ := hg
      change T.S.map (aeval x) = g at hx
      have hx0 : x = 0 := Subsingleton.elim _ _
      rw [hx0, Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AnisotropicForm.range_zero] at hx
      rw [← hx]
      intro a l
      by_cases hal : a = l
      · simp [Matrix.one_apply, hal, (ball E).one_mem]
      · simp [Matrix.one_apply, hal, (ball E).zero_mem]
    obtain ⟨c, hcC, hcne, -, hcI⟩ := hCharacterExtension κ m n T J mo hgood hn hJ hW
    have hcg := hcI E (ball E) hO g hg hI
    obtain ⟨r, e', T', d, α, hr, hre, ha, hchar, hR⟩ := hSplitCharacter κ m n T c hcC hcne
    obtain ⟨hIm, hval⟩ := hR E
    set y : Fin r → E := fun l => aeval (entry g) (T'.ξ (Fin.castAdd e' l)) with hydef
    have hy : ∀ l, y l ∈ ball E := by
      refine integral_add_one hp1 d α (fun c => hO c) ?_ y ?_
      · exact anisotropicNorm_exists κ j r u d α hu ha E φ₁ e b (fun x hx => (hφ x hx).1) hob
      · rw [← hval g hg]; exact hcg
    set xx : Fin (r + e') → E := Fin.append y 0 with hxxdef
    have hxx : ∀ i, xx i ∈ ball E := by
      intro i
      refine Fin.addCases (fun l => ?_) (fun k => ?_) i
      · rw [hxxdef, Fin.append_left]; exact hy l
      · rw [hxxdef, Fin.append_right]; exact (ball E).zero_mem
    set σ := T'.S.map (aeval xx) with hσdef
    have hσO : ∀ a l, σ a l ∈ ball E := fun a l => aeval_mem _ hO xx hxx _
    have hσT : σ ∈ T.image E := hIm ▸ ⟨xx, rfl⟩
    obtain ⟨x', hx', -⟩ := T'.inv E xx
    set σ₂ := T'.S.map (aeval x') with hσ₂def
    have hσ₂T : σ₂ ∈ T.image E := hIm ▸ ⟨x', rfl⟩
    have hσ₂adj : σ₂ = σ.adjugate := by
      calc σ₂ = (σ.adjugate * σ) * σ₂ := by
            rw [Matrix.adjugate_mul, det_of_upperTriangular σ (range_upperTriangular T E σ hσT), one_smul, one_mul]
        _ = σ.adjugate := by rw [mul_assoc, hx', mul_one]
    have hσ₂O : ∀ a l, σ₂ a l ∈ ball E := hσ₂adj ▸ adjugate_mem _ σ hσO
    have hgT' : g ∈ T'.image E := hIm.symm ▸ hg
    obtain ⟨xg, hxg⟩ := hgT'
    change T'.S.map (aeval xg) = g at hxg
    obtain ⟨x'', hx'', -⟩ := T'.mul E xg x'
    have hg'T' : g * σ₂ ∈ T'.image E := ⟨x'', by
      show T'.S.map (aeval x'') = g * σ₂
      rw [← hx'', hxg]⟩
    have hξ : ∀ l, aeval (entry (g * σ₂)) (T'.ξ (Fin.castAdd e' l)) = 0 := by
      intro l
      have h1 := hchar l E g hg σ₂ hσ₂T
      have h2 := hchar l E σ hσT σ₂ hσ₂T
      rw [hx', charpoly_one T _ (hchar l) E] at h2
      have h3 : aeval (entry σ) (T'.ξ (Fin.castAdd e' l)) = y l := by
        rw [hσdef, entry_retraction T' E xx, hxxdef, Fin.append_left]
      rw [h1]
      rw [h3] at h2
      exact h2.symm
    obtain ⟨T'', hT''⟩ := hsub κ m r e' T'
    have hg'T'' : g * σ₂ ∈ T''.image E := by
      rw [hT'' E]; exact ⟨hg'T', hξ⟩
    have hI' : integralBasis mo (ball E) ((extension (algebraMap κ E) J).map (substitution (g * σ₂)).toLinearMap) := by
      rw [substitution_mul, AlgHom.comp_toLinearMap, Submodule.map_comp]
      exact hsubs m mo hgood E (ball E) _ σ₂ (range_upperTriangular T E σ₂ hσ₂T) hσ₂O hI
    have hg'O := ih e' (by omega) T'' (g * σ₂) hg'T'' hI'
    have hge : g = (g * σ₂) * σ := by rw [mul_assoc, mul_eq_one_comm.mp hx', mul_one]
    rw [hge]
    exact mul_mem _ _ _ hg'O hσO
  obtain ⟨n, T, hT⟩ := hUT κ m
  have hτT : τ ∈ T.image E := by rw [hT E]; exact hτ
  have hI : integralBasis mo (ball E) ((extension (algebraMap κ E) J).map (substitution τ).toLinearMap) := by
    change integralBasis mo (ball E) ((extension φ₁ J).map (substitution τ).toLinearMap)
    rw [hV]
    exact hext m mo κ E φ₂ (ball E) J hJ (hφle φ₂ (fun x hx => (hφ x hx).2))
  exact fun a l => claim n T τ hτT hI a l

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
