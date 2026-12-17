import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LetterActionComposition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAlgClosed
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LetterEquivariantLipschitz
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
universe u
namespace LetterComposition
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [IsUltrametricDist F] [Algebra k F]

def IsInverseLetter {e : ℕ} (ℓ ℓi : EntireLetter k v F e) : Prop :=
  ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) → ℓi.act (ℓ.act P s) s = P ∧ ℓ.act (ℓi.act P s) s = P

noncomputable def idLetter [CompleteSpace F] (e : ℕ) : EntireLetter k v F e where
  act P _ := P
  hf _ _ := ⟨1, by simp, fun _ => 1, isHenselianFunctionWithResidue_one, fun P s _ _ => by simp⟩

noncomputable def compLetter [CompleteSpace F] {a b n : ℕ} (ℓA : EntireLetter k v F a) (ℓB : EntireLetter k v F b)
    (hA : PreservesLeadingTerms ℓA) (σA : Fin a → Fin n) (σB : Fin b → Fin n) : EntireLetter k v F n where
  act P s := ℓB.act (ℓA.act P (fun i => s (σA i))) (fun i => s (σB i))
  hf f hf := exists_act_act_eq_mul_of_preservesLeadingTerms ℓA ℓB hA σA σB f hf

theorem hasSameLeadingTerms_trans {P Q R : K →ₐ[k] F} (h1 : HasSameLeadingTerms P Q) (h2 : HasSameLeadingTerms Q R) : HasSameLeadingTerms P R := by
  intro f hf
  have hQ : ‖Q f‖ = ‖P f‖ := h1.norm_eq f
  have hQ0 : Q f ≠ 0 := by
    intro h0
    have : ‖P f‖ = 0 := by rw [← hQ, h0, norm_zero]
    have h3 := h1 f hf
    rw [this, h0, zero_sub, norm_neg] at h3
    exact absurd h3 (not_lt.2 (norm_nonneg _))
  have e : R f - P f = (R f - Q f) + (Q f - P f) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (h1 f hf))
  rw [← hQ]; exact h2 f (fun h0 => hQ0 (by rw [h0, map_zero]))

theorem preservesLeadingTerms_idLetter [CompleteSpace F] (e : ℕ) : PreservesLeadingTerms (idLetter (k := k) (v := v) (F := F) e) :=
  fun P _ _ _ => HasSameLeadingTerms.refl P

theorem preservesLeadingTerms_compLetter [CompleteSpace F] {a b n : ℕ} (ℓA : EntireLetter k v F a) (ℓB : EntireLetter k v F b)
    (hA : PreservesLeadingTerms ℓA) (hB : PreservesLeadingTerms ℓB) (σA : Fin a → Fin n) (σB : Fin b → Fin n) :
    PreservesLeadingTerms (compLetter ℓA ℓB hA σA σB) := by
  intro P s hP hs
  have h1 := hA P _ hP fun i => hs (σA i)
  exact hasSameLeadingTerms_trans h1 (hB _ _ (isIsometricPoint_of_hasSameLeadingTerms hP h1) fun i => hs (σB i))

theorem exists_word_letter_and_inverse [CompleteSpace F] : ∀ (e : ℕ) (ℓ ℓi : Fin e → EntireLetter k v F 1),
    (∀ i, PreservesLeadingTerms (ℓ i) ∧ PreservesLeadingTerms (ℓi i) ∧ IsInverseLetter (ℓ i) (ℓi i)) →
    ∃ Θ Θi : EntireLetter k v F e, PreservesLeadingTerms Θ ∧ PreservesLeadingTerms Θi ∧ IsInverseLetter Θ Θi ∧ ∀ P s,
      Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P ∧
      Θi.act P s = (List.finRange e).foldl (fun Q i => (ℓi i).act Q ![s i]) P := by
  intro e
  induction e with
  | zero =>
    intro ℓ ℓi _
    exact ⟨idLetter 0, idLetter 0, preservesLeadingTerms_idLetter 0, preservesLeadingTerms_idLetter 0, fun P s _ _ => ⟨rfl, rfl⟩, fun P s => by simp [idLetter]⟩
  | succ e ih =>
    intro ℓ ℓi hl
    obtain ⟨Θ', Θi', h1, h2, h3, h4⟩ := ih (fun i => ℓ i.succ) (fun i => ℓi i.succ) (fun i => hl i.succ)
    have hv : ∀ (s : Fin (e+1) → F), (fun _ : Fin 1 => s 0) = ![s 0] := fun s => by
      ext i; fin_cases i; rfl
    refine ⟨compLetter Θ' (ℓ 0) h1 Fin.succ (fun _ => 0), compLetter (ℓi 0) Θi' (hl 0).2.1 (fun _ => 0) Fin.succ,
      preservesLeadingTerms_compLetter _ _ h1 (hl 0).1 _ _, preservesLeadingTerms_compLetter _ _ (hl 0).2.1 h2 _ _, ?_, fun P s => ⟨?_, ?_⟩⟩
    · intro P s hP hs
      have hs1 : ∀ i : Fin 1, ‖(fun _ : Fin 1 => s 0) i‖ ≤ 1 := fun _ => hs 0
      have hst : ∀ i, ‖(fun i : Fin e => s i.succ) i‖ ≤ 1 := fun i => hs _
      constructor
      · show Θi'.act ((ℓi 0).act ((ℓ 0).act (Θ'.act P (fun i => s i.succ)) (fun _ => s 0))
          (fun _ => s 0)) (fun i => s i.succ) = P
        have hQ := isIsometricPoint_of_hasSameLeadingTerms hP (h1 P _ hP hst)
        rw [((hl 0).2.2 _ _ hQ hs1).1, (h3 P _ hP hst).1]
      · show (ℓ 0).act (Θ'.act (Θi'.act ((ℓi 0).act P (fun _ => s 0)) (fun i => s i.succ))
          (fun i => s i.succ)) (fun _ => s 0) = P
        have hQ := isIsometricPoint_of_hasSameLeadingTerms hP ((hl 0).2.1 P _ hP hs1)
        rw [(h3 _ _ hQ hst).2, ((hl 0).2.2 P _ hP hs1).2]
    · show (ℓ 0).act (Θ'.act P (fun i => s i.succ)) (fun _ => s 0) = _
      rw [(h4 P _).1, List.finRange_succ, List.foldr_cons, List.foldr_map, hv]
    · show Θi'.act ((ℓi 0).act P (fun _ => s 0)) (fun i => s i.succ) = _
      rw [(h4 _ _).2, List.finRange_succ, List.foldl_cons, List.foldl_map, hv]

end LetterComposition

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.LetterComposition in
theorem letterEquivariantLipschitzAnyAlgebra : LetterEquivariantLipschitzAnyAlgebra.{u} := by
  intro k K κ _ _ _ _ _ _ v
  have : CompleteSpace (AbsorbingWords.RealHahnSeriesField κ) := SphericallyComplete.completeSpace_of_sphericallyComplete (hahnField_sphericallyComplete κ)
  refine ⟨fun e ℓ => ⟨fun g hg P s hP hs => act_comp_isometric_algEquiv ℓ g hg P s hP hs,
    fun θ P Q s s' h0 h1 hP hQ hs hs' f => norm_act_sub_act_le ℓ θ P Q s s' h0 h1 hP hQ hs hs' f⟩,
    fun e ℓ ℓi hl => ?_⟩
  obtain ⟨Θ, Θi, a, b, c, d⟩ := exists_word_letter_and_inverse e ℓ ℓi hl
  exact ⟨Θ, Θi, a, b, c, fun P s _ _ => d P s⟩

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
