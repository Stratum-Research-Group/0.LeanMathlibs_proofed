import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ActionNearIdentity
open IntermediateField MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem mem_adjoinParams (K : IntermediateField k Ω) (a : Fin N → Ω) (i : Fin N) : a i ∈ adjoinParams K a :=
  (le_sup_right : adjoin k (Set.range a) ≤ adjoinParams K a) (subset_adjoin k _ ⟨i, rfl⟩)

theorem exists_extension_of_actsCloseToIdentity (hG : IsGaussTuple (normValuation Ω) K.val a 1) {e : ℕ} (ℓ : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e)
    (hℓ : ActsCloseToIdentity ℓ) (P : adjoinParams K a →ₐ[k] Ω) (s : Fin e → Ω)
    (h : IsIsometricPoint (restrictValuation (normValuation Ω) (adjoinParams K a)) P ∧ ∀ i, ‖s i‖ ≤ 1) :
    ∃ ψ : adjoinParams K a →ₐ[k] Ω, (∀ x : K, ψ (inclusion le_sup_left x) =
        ℓ.act (P.comp (inclusion (le_sup_left : K ≤ adjoinParams K a))) s x) ∧
      (∀ i, ψ ⟨a i, mem_adjoinParams K a i⟩ = P ⟨a i, mem_adjoinParams K a i⟩) ∧ ∀ x, ‖ψ x‖ = ‖(x : Ω)‖ := by
  set PK := P.comp (inclusion (le_sup_left : K ≤ adjoinParams K a))
  have hPK : IsIsometricPoint (restrictValuation (normValuation Ω) K) PK := fun x => h.1 (inclusion le_sup_left x)
  have hsg : HasSameLeadingTerms PK (ℓ.act PK s) := fun f hf => hℓ PK s hPK h.2 f hf
  have hφ : ∀ x, ‖ℓ.act PK s x‖ = ‖(x : Ω)‖ := fun x => (hsg.norm_eq x).trans (norm_apply_of_isIsometricPoint hPK x)
  have hGP := isGaussTuple_comp_of_isometry (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) hG P (norm_apply_of_isIsometricPoint h.1)
  have hGφ := isGaussTuple_of_hasSameLeadingTerms hsg hGP
  obtain ⟨ψ, h1, h2, h3⟩ := exists_isometric_extension_of_isGaussTuple (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) le_rfl
    (fun _ => one_pos) hG hφ hGφ
  exact ⟨ψ, h1, h2, h3⟩

open Classical in
noncomputable def extendedAct (hG : IsGaussTuple (normValuation Ω) K.val a 1) {e : ℕ} (ℓ : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e)
    (hℓ : ActsCloseToIdentity ℓ) (P : adjoinParams K a →ₐ[k] Ω) (s : Fin e → Ω) : adjoinParams K a →ₐ[k] Ω :=
  if h : IsIsometricPoint (restrictValuation (normValuation Ω) (adjoinParams K a)) P ∧ ∀ i, ‖s i‖ ≤ 1 then
    Classical.choose (exists_extension_of_actsCloseToIdentity hG ℓ hℓ P s h) else P

theorem extendedAct_spec (hG : IsGaussTuple (normValuation Ω) K.val a 1) {e : ℕ} (ℓ : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e)
    (hℓ : ActsCloseToIdentity ℓ) (P : adjoinParams K a →ₐ[k] Ω) (s : Fin e → Ω)
    (h : IsIsometricPoint (restrictValuation (normValuation Ω) (adjoinParams K a)) P ∧ ∀ i, ‖s i‖ ≤ 1) :
    (∀ x : K, extendedAct hG ℓ hℓ P s (inclusion le_sup_left x) =
        ℓ.act (P.comp (inclusion (le_sup_left : K ≤ adjoinParams K a))) s x) ∧
      (∀ i, extendedAct hG ℓ hℓ P s ⟨a i, mem_adjoinParams K a i⟩ = P ⟨a i, mem_adjoinParams K a i⟩) ∧
      ∀ x, ‖extendedAct hG ℓ hℓ P s x‖ = ‖(x : Ω)‖ := by
  rw [extendedAct, dif_pos h]
  exact Classical.choose_spec (exists_extension_of_actsCloseToIdentity hG ℓ hℓ P s h)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction
