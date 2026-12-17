import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.EmbeddingExtensionDefs

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem existsAlgebraicIndependentOver : ExistsAlgebraicIndependentOver.{u} := by
  intro κ _ k₁ κ₁ t hle halg hinf m
  let K := IntermediateField.adjoin k₁ (t : Set κ)
  have h1 : Algebra.trdeg k₁ K < Cardinal.aleph0 := by
    have : Algebra.EssFiniteType k₁ K :=
      IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_finset t)
    exact trdeg_lt_aleph0 k₁ K
  have h2 : Cardinal.aleph0 ≤ Algebra.trdeg k₁ κ := by
    rw [Cardinal.aleph0_le]
    intro n
    obtain ⟨a, ha⟩ := hinf n
    simpa using ha.lift_cardinalMk_le_trdeg
  have h3 : Cardinal.aleph0 ≤ Algebra.trdeg K κ := by
    by_contra hlt
    rw [not_le] at hlt
    have : FaithfulSMul k₁ K :=
      (faithfulSMul_iff_algebraMap_injective k₁ K).2 (algebraMap k₁ K).injective
    have : FaithfulSMul K κ :=
      (faithfulSMul_iff_algebraMap_injective K κ).2 (algebraMap K κ).injective
    have h4 := trdeg_add_eq k₁ K (A := κ)
    exact absurd h2 (not_le.2 (h4 ▸ Cardinal.add_lt_aleph0 h1 hlt))
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K κ
  have : Infinite s := Cardinal.infinite_iff.2 (hs.cardinalMk_eq_trdeg ▸ h3)
  have h5 : AlgebraicIndependent K
      (fun i : Fin m => ((Infinite.natEmbedding s (i : ℕ) : s) : κ)) :=
    hs.1.comp (fun i : Fin m => Infinite.natEmbedding s (i : ℕ))
      (fun i j h => Fin.ext ((Infinite.natEmbedding s).injective h))
  have h6 := h5.extendScalars (algebraicClosure K κ)
  let φ : κ₁ →+* algebraicClosure K κ :=
    κ₁.subtype.codRestrict (algebraicClosure K κ)
      (fun x => mem_algebraicClosure_iff.2 (halg x x.2))
  let : Algebra κ₁ (algebraicClosure K κ) := φ.toAlgebra
  have : IsScalarTower κ₁ (algebraicClosure K κ) κ :=
    IsScalarTower.of_algebraMap_eq (fun x => rfl)
  exact ⟨_, h6.restrictScalars φ.injective⟩

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
