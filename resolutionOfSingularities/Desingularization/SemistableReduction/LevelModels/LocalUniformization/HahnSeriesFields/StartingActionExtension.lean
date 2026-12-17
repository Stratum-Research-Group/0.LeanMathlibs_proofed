import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ShiftLetter
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)]
  {K : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} {Ch : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : AbsorbingWords.RealHahnSeriesField κ} {N : ℕ} {a : Fin N → AbsorbingWords.RealHahnSeriesField κ}

theorem isGaussTuple_of_le {L M : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} (h : L ≤ M) {b : Fin N → AbsorbingWords.RealHahnSeriesField κ}
    {ρ : Fin N → ℝ≥0} (hG : IsGaussTuple (normValuation (AbsorbingWords.RealHahnSeriesField κ)) M.val b ρ) : IsGaussTuple (normValuation (AbsorbingWords.RealHahnSeriesField κ)) L.val b ρ := by
  refine ⟨hG.1, fun p d => ?_⟩
  have := hG.2 (p.map (IntermediateField.inclusion h)) d
  rw [coeff_map, eval₂_map] at this
  exact this

section
variable (K u a)
theorem le_adjoinParams : K ≤ adjoinParams K a := le_sup_left
theorem param_mem_adjoinParams (i : Fin N) : a i ∈ adjoinParams K a := (le_sup_right : adjoin k (range a) ≤ adjoinParams K a)
  (subset_adjoin k _ ⟨i, rfl⟩)
theorem adjoinParams_le_adjoinParams_sup : adjoinParams K a ≤ adjoinParams (K ⊔ k⟮u⟯) a := sup_le_sup_right (le_sup_adjoin_simple u) _
theorem sup_adjoin_le_adjoinParams : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) ≤ adjoinParams (K ⊔ k⟮u⟯) a := le_sup_left
theorem u_mem_adjoinParams_sup (i : Fin 1) : (![u] : Fin 1 → AbsorbingWords.RealHahnSeriesField κ) i ∈ adjoinParams (K ⊔ k⟮u⟯) a := sup_adjoin_le_adjoinParams K u a (mem_sup_adjoin_simple_of_fin_one u i)
theorem param_mem_adjoinParams_sup (i : Fin N) : a i ∈ adjoinParams (K ⊔ k⟮u⟯) a := adjoinParams_le_adjoinParams_sup K u a (param_mem_adjoinParams K a i)
theorem adjoinParams_sup_le_sup_adjoin : adjoinParams (K ⊔ k⟮u⟯) a ≤ adjoinParams K a ⊔ adjoin k (range (![u] : Fin 1 → AbsorbingWords.RealHahnSeriesField κ)) := by
  refine sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) (le_sup_right.trans le_sup_left)
  refine adjoin_le_iff.2 fun x hx => ?_
  rw [mem_singleton_iff.1 hx]
  exact (le_sup_right : adjoin k (range (![u] : Fin 1 → AbsorbingWords.RealHahnSeriesField κ)) ≤ _) (subset_adjoin k _ ⟨0, rfl⟩)
end

theorem hasSameLeadingTerms_comp_inclusion {M M' : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} (h : M ≤ M')
    {P Q : M' →ₐ[k] AbsorbingWords.RealHahnSeriesField κ} (hPQ : HasSameLeadingTerms P Q) :
    HasSameLeadingTerms (P.comp (IntermediateField.inclusion h)) (Q.comp (IntermediateField.inclusion h)) :=
  fun f hf => hPQ _ (fun h0 => hf (Subtype.ext (by simpa using congrArg Subtype.val h0)))

variable [IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ)]

theorem exists_extension_startingAction_fixing_params (H : StandingHypotheses Ch j r u) (ha : IsGaussTuple (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K.val a 1)
    (hu : IsGaussTuple (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (adjoinParams K a).val ![u] (fun _ => r)) {s : AbsorbingWords.RealHahnSeriesField κ} (hs : ‖s‖ ≤ 1) :
    ∃ ψ : adjoinParams (K ⊔ k⟮u⟯) a →ₐ[k] AbsorbingWords.RealHahnSeriesField κ,
      (∀ x, ψ (IntermediateField.inclusion (sup_adjoin_le_adjoinParams K u a) x) =
        startingAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val s x) ∧
      (∀ i, ψ ⟨a i, param_mem_adjoinParams_sup K u a i⟩ = a i) ∧ (∀ x, ‖ψ x‖ = ‖(x : AbsorbingWords.RealHahnSeriesField κ)‖) ∧
      HasSameLeadingTerms (adjoinParams (K ⊔ k⟮u⟯) a).val ψ := by
  set A := startingAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val s
  have hA := isStartingAction_startingAction (C := Ch) (j := j) (r := r) H isIsometricPoint_adjoinValuation_val hs
  let Q := A.comp (IntermediateField.inclusion (le_sup_adjoin_simple u))
  have hKv : ((K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val).comp
      (IntermediateField.inclusion (le_sup_adjoin_simple u)) = K.val := AlgHom.ext fun _ => rfl
  have hsgQ : HasSameLeadingTerms K.val Q := by
    have := hasSameLeadingTerms_comp_inclusion (le_sup_adjoin_simple u) hA.2
    rwa [hKv] at this
  have hQ : ∀ x, ‖Q x‖ = ‖(x : AbsorbingWords.RealHahnSeriesField κ)‖ := fun x => by rw [hsgQ.norm_eq]; rfl
  obtain ⟨τ, hτ1, hτ2, hτ3⟩ := exists_isometric_extension_of_isGaussTuple (le_adjoinParams K a) (param_mem_adjoinParams K a) le_rfl (fun _ => by simp) ha hQ
    (isGaussTuple_of_hasSameLeadingTerms hsgQ ha)
  have hτc : τ.comp (IntermediateField.inclusion (le_adjoinParams K a)) = Q := AlgHom.ext hτ1
  have hsgτ : HasSameLeadingTerms (adjoinParams K a).val τ := by
    refine hasSameLeadingTerms_of_isGaussTuple_of_eq_on_tuple (le_adjoinParams K a) (param_mem_adjoinParams K a) le_rfl ha (fun _ => rfl) ?_ fun i => (hτ2 i).symm
    rw [hτc]; exact hsgQ
  obtain ⟨σ, hσ1, hσ2, hσ3⟩ := exists_isometric_extension_of_isGaussTuple (adjoinParams_le_adjoinParams_sup K u a) (u_mem_adjoinParams_sup K u a) (adjoinParams_sup_le_sup_adjoin K u a) (fun _ => H.r0) hu
    hτ3 (isGaussTuple_of_hasSameLeadingTerms hsgτ hu)
  have hσc : σ.comp (IntermediateField.inclusion (adjoinParams_le_adjoinParams_sup K u a)) = τ := AlgHom.ext hσ1
  have hsgσ : HasSameLeadingTerms (adjoinParams (K ⊔ k⟮u⟯) a).val σ := by
    refine hasSameLeadingTerms_of_isGaussTuple_of_eq_on_tuple (adjoinParams_le_adjoinParams_sup K u a) (u_mem_adjoinParams_sup K u a) (adjoinParams_sup_le_sup_adjoin K u a) hu (fun _ => rfl) ?_
      fun i => (hσ2 i).symm
    rw [hσc]; exact hsgτ
  have hσK : ∀ x : K, σ (IntermediateField.inclusion (sup_adjoin_le_adjoinParams K u a)
      (IntermediateField.inclusion (le_sup_adjoin_simple u) x)) = Q x := fun x => by
    rw [← hτ1, ← hσ1]; rfl
  refine ⟨σ, fun x => ?_, fun i => ?_, hσ3, hsgσ⟩
  · have hspec : IsStartingAction Ch j (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val
        (σ.comp (IntermediateField.inclusion (sup_adjoin_le_adjoinParams K u a))) s := by
      have e1 : (σ.comp (IntermediateField.inclusion (sup_adjoin_le_adjoinParams K u a))).comp
          (IntermediateField.inclusion (le_sup_adjoin_simple u)) = Q := AlgHom.ext hσK
      refine ⟨?_, ?_⟩
      · rw [e1]; exact hA.1.1
      · exact (hσ2 0)
    have := eq_startingAction_of_isStartingAction H isIsometricPoint_adjoinValuation_val hs hspec
    exact congrArg (fun φ : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) →ₐ[k] AbsorbingWords.RealHahnSeriesField κ => φ x) this
  · have : σ ⟨a i, param_mem_adjoinParams_sup K u a i⟩ = τ ⟨a i, param_mem_adjoinParams K a i⟩ := hσ1 ⟨a i, param_mem_adjoinParams K a i⟩
    rw [this, hτ2]

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
