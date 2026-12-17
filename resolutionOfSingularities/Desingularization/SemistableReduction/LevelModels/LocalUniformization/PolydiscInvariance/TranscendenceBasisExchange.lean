import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AlgebraicIndependentExchange
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open Polynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem transcendenceBasisExchange : (TranscendenceBasisExchange (k := k)) := by
  intro L _ _ F σ _ e a v ha hv hsep
  classical
  have hva : ∀ j, IsAlgebraic (Algebra.adjoin F (Set.range a)) (v j) := fun j =>
    IntermediateField.isAlgebraic_adjoin_iff.mp (hsep j).isIntegral.isAlgebraic
  obtain ⟨I, J, h1, h2⟩ := SeparableExchange.exists_algebraicIndependent_exchange a v ha hv hva
  set K' := IntermediateField.adjoin k ((F : Set L) ∪ a '' I) with hK'
  set q := ringExpChar L with hq
  set E2 := IntermediateField.adjoin k ((K' : Set L) ∪ Set.range v) with hE2
  have hFK' : F ≤ K' := fun x hx => IntermediateField.subset_adjoin k _ (Or.inl hx)
  have hK'E2 : K' ≤ E2 := fun x hx => IntermediateField.subset_adjoin k _ (Or.inl hx)
  have halg : ∀ j, IsAlgebraic E2 (a (J j)) := by
    intro j
    refine SeparableExchange.isAlgebraic_of_algebraAdjoin_le (hFK'.trans hK'E2) ?_ (h2 (J j))
    rintro x (⟨j', rfl⟩ | hx)
    · exact IntermediateField.subset_adjoin k _ (Or.inr ⟨j', rfl⟩)
    · exact hK'E2 (IntermediateField.subset_adjoin k _ (Or.inr hx))
  choose n hn using fun j => SeparableExchange.exists_pow_isSeparable q (halg j)
  set N := Finset.univ.sup n with hN
  refine ⟨I, J, N, SeparableExchange.algebraicIndependent_adjoin_union_of_algebraAdjoin h1, fun j =>
    SeparableExchange.isSeparable_pow_of_le q (Finset.le_sup (Finset.mem_univ j)) (hn j), ?_⟩
  intro j
  set E3 := IntermediateField.adjoin k
    ((K' : Set L) ∪ Set.range fun j => a (J j) ^ (q ^ N)) with hE3
  have hK'E3 : K' ≤ E3 := fun x hx => IntermediateField.subset_adjoin k _ (Or.inl hx)
  let φ : L →+* L := iterateFrobenius L q N
  have hφ : ∀ x, φ x = x ^ q ^ N := fun x => iterateFrobenius_def (R := L) (p := q) N x
  have hmem : ∀ c ∈ IntermediateField.adjoin F (Set.range a), φ c ∈ E3 := by
    have : (IntermediateField.adjoin F (Set.range a)).toSubfield ≤ E3.toSubfield.comap φ := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro x (⟨c, rfl⟩ | ⟨i, rfl⟩)
      · show φ (c : L) ∈ E3
        rw [hφ]
        exact pow_mem (hK'E3 (hFK' c.2)) _
      · show φ (a i) ∈ E3
        rw [hφ]
        by_cases hi : i ∈ I
        · exact pow_mem (hK'E3 (IntermediateField.subset_adjoin k _ (Or.inr ⟨i, hi, rfl⟩))) _
        · refine IntermediateField.subset_adjoin k _ (Or.inr ⟨J.symm ⟨i, hi⟩, ?_⟩)
          simp
    exact fun c hc => this hc
  let ψ : IntermediateField.adjoin F (Set.range a) →+* E3 :=
    RingHom.codRestrict (φ.comp (algebraMap (IntermediateField.adjoin F (Set.range a)) L)) E3
      (fun c => hmem c c.2)
  have := SeparableExchange.isSeparable_map φ ψ (fun _ => rfl) (hsep j)
  rwa [hφ] at this

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
