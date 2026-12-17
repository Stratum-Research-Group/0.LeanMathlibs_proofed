import Desingularization.SemistableReduction.AdditivePolynomials.AdditivePolynomialNormBound
open Finset MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.AnisotropicSystemDescent

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

theorem unitriangularNormLeOneOfWound_of_exists_characters {p : ℕ} [Fact p.Prime] (hUnitriangularTowers : UnitriangularTowersAndMonicTriangularBases.{u}) (hCharVanishingOnStab : ExistsCharacterVanishingOnStabilizer.{u})
    (hCharSplitting : ExistsCharacterSplitting.{u} p) : UnipotentFrames.UnitriangularNormLeOneOfWound.{u} p := by
  intro κ _ _ j m u J hu hJ hW E _ _ _hroots φ₁ φ₂ e b hφ hob τ hτ hV
  let _ : Algebra κ E := φ₁.toAlgebra
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨hmo, hUT, hsub, hsubs, hext⟩ := hUnitriangularTowers
  obtain ⟨mo, hgood⟩ := hmo m
  have hφle : ∀ (ψ : κ →+* E) (hψ : ∀ x, x ≠ 0 → ‖ψ x‖ = 1) c, ‖ψ c‖ ≤ 1 := fun ψ hψ c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hψ c hc).le
  have hO : ∀ c, algebraMap κ E c ∈ unitBall E := hφle φ₁ (fun x hx => (hφ x hx).1)
  have claim : ∀ (n : ℕ) (T : UnipotentTower κ m n), ∀ g ∈ T.points E,
      HasMonicTriangularBasisOver mo (unitBall E) ((spanMap (algebraMap κ E) J).map (linearSubst g).toLinearMap) →
      ∀ a l, g a l ∈ unitBall E := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro T g hg hI
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨x, hx⟩ := hg
      change T.S.map (aeval x) = g at hx
      have hx0 : x = 0 := Subsingleton.elim _ _
      rw [hx0, matrix_map_aeval_zero] at hx
      rw [← hx]
      intro a l
      by_cases hal : a = l
      · simp [Matrix.one_apply, hal, (unitBall E).one_mem]
      · simp [Matrix.one_apply, hal, (unitBall E).zero_mem]
    obtain ⟨c, hcC, hcne, -, hcI⟩ := hCharVanishingOnStab κ m n T J mo hgood hn hJ hW
    have hcg := hcI E (unitBall E) hO g hg hI
    obtain ⟨r, e', T', d, α, hr, hre, ha, hchar, hR⟩ := hCharSplitting κ m n T c hcC hcne
    obtain ⟨hIm, hval⟩ := hR E
    set y : Fin r → E := fun l => aeval (entries g) (T'.ξ (Fin.castAdd e' l)) with hydef
    have hy : ∀ l, y l ∈ unitBall E := by
      refine norm_le_one_of_norm_additivePolyEval_le_one hp1 d α (fun c => hO c) ?_ y ?_
      · exact anisotropicPrincipalPartNormPreserving_of_prime κ j r u d α hu ha E φ₁ e b (fun x hx => (hφ x hx).1) hob
      · rw [← hval g hg]; exact hcg
    set xx : Fin (r + e') → E := Fin.append y 0 with hxxdef
    have hxx : ∀ i, xx i ∈ unitBall E := by
      intro i
      refine Fin.addCases (fun l => ?_) (fun k => ?_) i
      · rw [hxxdef, Fin.append_left]; exact hy l
      · rw [hxxdef, Fin.append_right]; exact (unitBall E).zero_mem
    set σ := T'.S.map (aeval xx) with hσdef
    have hσO : ∀ a l, σ a l ∈ unitBall E := fun a l => aeval_mem_of_forall_mem _ hO xx hxx _
    have hσT : σ ∈ T.points E := hIm ▸ ⟨xx, rfl⟩
    obtain ⟨x', hx', -⟩ := T'.inv E xx
    set σ₂ := T'.S.map (aeval x') with hσ₂def
    have hσ₂T : σ₂ ∈ T.points E := hIm ▸ ⟨x', rfl⟩
    have hσ₂adj : σ₂ = σ.adjugate := by
      calc σ₂ = (σ.adjugate * σ) * σ₂ := by
            rw [Matrix.adjugate_mul, det_eq_one_of_isUnitriangular σ (isUnitriangular_of_mem_points T E σ hσT), one_smul, one_mul]
        _ = σ.adjugate := by rw [mul_assoc, hx', mul_one]
    have hσ₂O : ∀ a l, σ₂ a l ∈ unitBall E := hσ₂adj ▸ adjugate_mem_of_forall_mem _ σ hσO
    have hgT' : g ∈ T'.points E := hIm.symm ▸ hg
    obtain ⟨xg, hxg⟩ := hgT'
    change T'.S.map (aeval xg) = g at hxg
    obtain ⟨x'', hx'', -⟩ := T'.mul E xg x'
    have hg'T' : g * σ₂ ∈ T'.points E := ⟨x'', by
      show T'.S.map (aeval x'') = g * σ₂
      rw [← hx'', hxg]⟩
    have hξ : ∀ l, aeval (entries (g * σ₂)) (T'.ξ (Fin.castAdd e' l)) = 0 := by
      intro l
      have h1 := hchar l E g hg σ₂ hσ₂T
      have h2 := hchar l E σ hσT σ₂ hσ₂T
      rw [hx', aeval_entries_one_eq_zero_of_isCharacter T _ (hchar l) E] at h2
      have h3 : aeval (entries σ) (T'.ξ (Fin.castAdd e' l)) = y l := by
        rw [hσdef, aeval_coordinates_matrix_map_aeval T' E xx, hxxdef, Fin.append_left]
      rw [h1]
      rw [h3] at h2
      exact h2.symm
    obtain ⟨T'', hT''⟩ := hsub κ m r e' T'
    have hg'T'' : g * σ₂ ∈ T''.points E := by
      rw [hT'' E]; exact ⟨hg'T', hξ⟩
    have hI' : HasMonicTriangularBasisOver mo (unitBall E) ((spanMap (algebraMap κ E) J).map (linearSubst (g * σ₂)).toLinearMap) := by
      rw [linearSubst_mul, AlgHom.comp_toLinearMap, Submodule.map_comp]
      exact hsubs m mo hgood E (unitBall E) _ σ₂ (isUnitriangular_of_mem_points T E σ₂ hσ₂T) hσ₂O hI
    have hg'O := ih e' (by omega) T'' (g * σ₂) hg'T'' hI'
    have hge : g = (g * σ₂) * σ := by rw [mul_assoc, mul_eq_one_comm.mp hx', mul_one]
    rw [hge]
    exact mul_mem_of_forall_mem _ _ _ hg'O hσO
  obtain ⟨n, T, hT⟩ := hUT κ m
  have hτT : τ ∈ T.points E := by rw [hT E]; exact hτ
  have hI : HasMonicTriangularBasisOver mo (unitBall E) ((spanMap (algebraMap κ E) J).map (linearSubst τ).toLinearMap) := by
    change HasMonicTriangularBasisOver mo (unitBall E) ((spanMap φ₁ J).map (linearSubst τ).toLinearMap)
    rw [hV]
    exact hext m mo κ E φ₂ (unitBall E) J hJ (hφle φ₂ (fun x hx => (hφ x hx).2))
  exact fun a l => claim n T τ hτT hI a l

end Desingularization.SemistableReduction.AdditivePolynomials
