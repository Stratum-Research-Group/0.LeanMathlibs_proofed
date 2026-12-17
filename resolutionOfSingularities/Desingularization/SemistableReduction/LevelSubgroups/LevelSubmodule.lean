import Desingularization.SemistableReduction.LevelSubgroups.LevelOfAdjoin
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TruncatedExponential
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

variable {κ : Type u} [Field κ] {M : ℕ}

def levelSubmodule (r : ℕ) : Submodule κ (Matrix (Fin M) (Fin M) κ) where
  carrier := {x | IsOfLevel r x}
  add_mem' := fun hx hy => hx.add hy
  zero_mem' := zero_isOfLevel r
  smul_mem' := fun c _ hx => hx.smul c

lemma exists_adapted_basis_of_level (A : Submodule κ (Matrix (Fin M) (Fin M) κ)) (k : ℕ) :
    ∃ (d : ℕ) (b : Fin d → Matrix (Fin M) (Fin M) κ), (∀ j, b j ∈ A ∧ IsOfLevel (k + 1) (b j)) ∧
      (∀ x ∈ A, IsOfLevel (k + 1) x → ∃ c : Fin d → κ, x - ∑ j, c j • b j ∈ A ∧ IsOfLevel (k + 2) (x - ∑ j, c j • b j)) ∧
      (∀ c : Fin d → κ, IsOfLevel (k + 2) (∑ j, c j • b j) → c = 0) := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (A ⊓ levelSubmodule (k + 2))
  let W := (A ⊓ levelSubmodule (k + 1)) ⊓ C
  let bas := Module.finBasis κ W
  refine ⟨_, fun j => (bas j : Matrix (Fin M) (Fin M) κ), fun j => ⟨(bas j).2.1.1, (bas j).2.1.2⟩, ?_, ?_⟩
  · intro x hxA hx
    have htop : x ∈ (A ⊓ levelSubmodule (k + 2)) ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨y, hy, c, hc, rfl⟩ := Submodule.mem_sup.mp htop
    have hcA : c ∈ A ⊓ levelSubmodule (k + 1) := by
      have h1 : y + c ∈ A ⊓ levelSubmodule (k + 1) := ⟨hxA, hx⟩
      have h2 : y ∈ A ⊓ levelSubmodule (k + 1) := ⟨hy.1, (hy.2 : IsOfLevel (k + 2) y).of_le (by omega)⟩
      simpa using Submodule.sub_mem _ h1 h2
    refine ⟨bas.repr ⟨c, hcA, hc⟩, ?_⟩
    have e : ∑ j, (bas.repr ⟨c, hcA, hc⟩) j • (bas j : Matrix (Fin M) (Fin M) κ) = c := by
      have h := congrArg Subtype.val (bas.sum_repr ⟨c, hcA, hc⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      exact h
    rw [e, add_sub_cancel_right]
    exact ⟨hy.1, hy.2⟩
  · intro c hc
    have hW : (∑ j, c j • bas j : W) = 0 := by
      have hmem : ((∑ j, c j • bas j : W) : Matrix (Fin M) (Fin M) κ) ∈ (A ⊓ levelSubmodule (k + 2)) ⊓ C := by
        refine ⟨⟨(∑ j, c j • bas j : W).2.1.1, ?_⟩, (∑ j, c j • bas j : W).2.2⟩
        show IsOfLevel (k + 2) _
        simpa [Submodule.coe_sum] using hc
      rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Submodule.coe_eq_zero.mp hmem
    funext j
    exact Fintype.linearIndependent_iff.mp bas.linearIndependent c hW j

lemma infinite_separableClosure : Infinite (SeparableClosure κ) := by
  classical
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite (SeparableClosure κ)
  set q := Fintype.card (SeparableClosure κ)
  let P : Polynomial (SeparableClosure κ) := Polynomial.X ^ q - Polynomial.X - 1
  have hq0 : (q : SeparableClosure κ) = 0 := FiniteField.cast_card_eq_zero _
  have hq1 : 1 < q := Fintype.one_lt_card
  have hder : Polynomial.derivative P = -1 := by
    simp [P, Polynomial.derivative_X_pow, hq0]
  have hsep : P.Separable := by
    rw [Polynomial.separable_def, hder]
    exact isCoprime_one_right.neg_right
  have hdeg : P.degree ≠ 0 := by
    have : P.natDegree = q := by
      simp only [P]
      rw [sub_sub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · exact (Polynomial.natDegree_add_le _ _).trans_lt (by simpa using hq1)
    intro h
    rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0] at this; simp at this; omega), this] at h
    exact absurd (by exact_mod_cast h) (by omega : q ≠ 0)
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root P hdeg hsep
  simp only [P, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hx
  rw [FiniteField.pow_card] at hx
  simp at hx

end Desingularization.SemistableReduction.AnalyticFrames.TruncatedExponential
