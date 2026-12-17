import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ResidueIntermediateField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AutomorphismMovingCoefficient
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AlgebraicCoefficientClosure
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BasePointStabilizer Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u v

section
variable {k₀ k : Type u} {κ : Type v} {κ₀ : Type*} [Field k₀] [Field k] [Field κ₀] [Field κ] [Algebra κ₀ κ] [Algebra k (RealHahnSeriesField κ)]
  [Algebra k₀ κ] [Algebra k₀ k]

theorem exists_gradedTrivial_move_fixing_closure [Algebra k₀ κ₀] [IsScalarTower k₀ κ₀ κ] [hT : CoeffsInBaseField k₀ k κ]
    [IsAlgClosed κ] {S : Set κ} {b : RealHahnSeriesField κ} (h : ¬ ∀ γ, b.coeff γ ∈ (algebraicMatroid κ₀ κ).closure S) :
    ∃ γ, (∀ δ < γ, b.coeff δ ∈ (algebraicMatroid κ₀ κ).closure S) ∧
      ∀ b' : RealHahnSeriesField κ, (∀ δ ≤ γ, b'.coeff δ = b.coeff δ) → ∃ ρ ∈ gradedTrivial k (RealHahnSeriesField κ), ρ b = b' ∧
        ∀ c : RealHahnSeriesField κ, (∀ δ, c.coeff δ ∈ (algebraicMatroid κ₀ κ).closure S) → ρ c = c := by
  obtain ⟨γ, h1, h2⟩ := exists_coeff_not_mem_forall_lt_mem (by simpa using algebraMap_mem_closure S (0 : κ₀)) h
  refine ⟨γ, h2, fun b' hb' => ?_⟩
  rw [← coe_matroidClosureField] at h1 h2 ⊢
  have : IsAlgClosed ((matroidClosureField κ₀ S).restrictScalars k₀) := instIsAlgClosedMatroidClosureField S
  exact existsAutMovingCoeffTwoGrounds_of_extendsNearIdentity extendsNearIdentityEmbedding k₀ k κ hT ((matroidClosureField κ₀ S).restrictScalars k₀) b b' γ h1 h2 hb'

theorem coeff_mem_closure_of_isAlgebraic {K : Type*} [Field K] [Algebra k K] [Algebra k₀ κ₀]
    [IsScalarTower k₀ κ₀ κ] [CoeffsInBaseField k₀ k κ] [IsAlgClosed κ] {S : Set κ} {s : Set K} {f : K}
    (hf : IsAlgebraic (Algebra.adjoin k s) f) (Q : K →ₐ[k] RealHahnSeriesField κ)
    (hQ : ∀ t ∈ s, ∀ γ, (Q t).coeff γ ∈ (algebraicMatroid κ₀ κ).closure S) :
    ∀ γ, (Q f).coeff γ ∈ (algebraicMatroid κ₀ κ).closure S := by
  by_contra h
  obtain ⟨γ, -, hγ⟩ := exists_gradedTrivial_move_fixing_closure (k := k) h
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => Q f + RealHahnSeriesField.single (γ + 1 + n) 1) ?_ ?_ (finite_image_algHom_eqOn_of_isAlgebraic hf Q)
  · intro n m hnm
    by_contra hne
    have h1 : (RealHahnSeriesField.single (γ + 1 + n) (1 : κ)) = RealHahnSeriesField.single (γ + 1 + m) 1 := add_left_cancel hnm
    have h2 := RealHahnSeriesField.coeff_single_same (γ + 1 + n) (1 : κ)
    rw [h1, RealHahnSeriesField.coeff_single_of_ne (by simpa using hne)] at h2
    exact zero_ne_one h2
  · intro n
    obtain ⟨ρ, -, h1, h2⟩ := hγ (Q f + RealHahnSeriesField.single (γ + 1 + n) 1) fun δ hδ => by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [RealHahnSeriesField.coeff_add, RealHahnSeriesField.coeff_single_of_ne (by linarith : δ < γ + 1 + n).ne, add_zero]
    exact ⟨(ρ : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp Q, fun t ht => h2 _ (hQ t ht), h1⟩

end

section
variable {k₀ k : Type u} {K : Type*} {κ : Type v} [Field k₀] [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k (RealHahnSeriesField κ)]
  [Algebra k₀ κ] [Algebra k₀ k]

theorem exists_gradedTrivial_coeff_mem_closure_finite [CoeffsInBaseField k₀ k κ] [IsAlgClosed κ] {n : ℕ} (hn : Algebra.trdeg k K ≤ n) (P : K →ₐ[k] RealHahnSeriesField κ) :
    ∃ ρ ∈ gradedTrivial k (RealHahnSeriesField κ), ∃ S : Set κ, S.Finite ∧ ∀ f γ, (ρ (P f)).coeff γ ∈ (algebraicMatroid k₀ κ).closure S := by
  classical
  obtain ⟨s, -, halg⟩ := exists_finset_card_le_trdeg_isAlgebraic k K hn
  have key : ∀ s : Finset K, ∃ ρ ∈ gradedTrivial k (RealHahnSeriesField κ), ∃ S : Set κ, S.Finite ∧
      ∀ t ∈ s, ∀ γ, (ρ (P t)).coeff γ ∈ (algebraicMatroid k₀ κ).closure S := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, ∅, finite_empty, by simp⟩
    | insert a s ha ih =>
      obtain ⟨ρ₀, hρ₀, S, hS, ht⟩ := ih
      by_cases h : ∀ γ, (ρ₀ (P a)).coeff γ ∈ (algebraicMatroid k₀ κ).closure S
      · refine ⟨ρ₀, hρ₀, S, hS, fun t h' => ?_⟩
        rcases Finset.mem_insert.1 h' with rfl | h'
        exacts [h, ht t h']
      obtain ⟨γ, h1, h2⟩ := exists_gradedTrivial_move_fixing_closure (k := k) (κ₀ := k₀) h
      let b' : RealHahnSeriesField κ := RealHahnSeriesField.mk (fun δ => if δ ≤ γ then (ρ₀ (P a)).coeff δ else 0)
        ((ρ₀ (P a)).isWF_support.mono fun δ hδ e => hδ (by simp [e]))
      obtain ⟨ρ, hρ, h3, h4⟩ := h2 b' fun δ hδ => if_pos hδ
      have hsub : (algebraicMatroid k₀ κ).closure S ⊆ (algebraicMatroid k₀ κ).closure (insert ((ρ₀ (P a)).coeff γ) S) :=
        (algebraicMatroid k₀ κ).closure_subset_closure (subset_insert _ _)
      refine ⟨ρ * ρ₀, mul_mem hρ hρ₀, insert ((ρ₀ (P a)).coeff γ) S, hS.insert _,
        fun t h' δ => ?_⟩
      change (ρ (ρ₀ (P t))).coeff δ ∈ _
      rcases Finset.mem_insert.1 h' with rfl | h'
      · rw [h3]
        change (if δ ≤ γ then (ρ₀ (P t)).coeff δ else 0) ∈ _
        split_ifs with hδ
        · rcases hδ.lt_or_eq with hδ | rfl
          · exact hsub (h1 δ hδ)
          · exact (algebraicMatroid k₀ κ).subset_closure _ (subset_univ _) (mem_insert _ _)
        · simpa using algebraMap_mem_closure (insert ((ρ₀ (P t)).coeff γ) S) (0 : k₀)
      · rw [h4 _ (ht t h')]
        exact hsub (ht t h' δ)
  obtain ⟨ρ, hρ, S, hS, ht⟩ := key s
  exact ⟨ρ, hρ, S, hS, fun f => coeff_mem_closure_of_isAlgebraic (halg f) ((ρ : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp P) ht⟩

theorem isRkFinite_residueIntermediateField [hT : CoeffsInBaseField k₀ k κ] [IsAlgClosed κ] {n : ℕ} (hn : Algebra.trdeg k K ≤ n) (P : K →ₐ[k] RealHahnSeriesField κ) :
    (algebraicMatroid k₀ κ).IsRkFinite (hT.residueIntermediateField P) := by
  obtain ⟨ρ, hρ, S, hS, h⟩ := exists_gradedTrivial_coeff_mem_closure_finite hn P
  rw [hT.residueIntermediateField_eq_of_hasSameLeadingTerms (hasSameLeadingTerms_comp_of_mem_gradedTrivial P hρ)]
  refine ((algebraicMatroid k₀ κ).isRkFinite_of_finite hS).closure.subset ?_
  rintro _ ⟨f, -, rfl⟩
  exact h f 0

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.CoeffsInBaseField
