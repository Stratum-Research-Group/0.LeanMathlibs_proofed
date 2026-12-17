import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.DerivationAdjoin
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelSubrings
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsJacobianWitness (R : Subalgebra k K) {c : ℕ} (f : Fin c → K) (D : Fin c → Derivation k K K) : Prop :=
  (∀ i, f i ∈ R) ∧ (∀ l, ∀ x ∈ R, D l x ∈ R) ∧ Desingularization.LogRegularModels.IsUnitIn R (Matrix.of fun i l => D l (f i)).det

theorem isOpenSubspace_setOf_isJacobianWitness (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {c : ℕ}
    (f : Fin c → K) (D : Fin c → Derivation k K K) : Desingularization.LogRegularModels.IsOpenSubspace {R | R ∈ W ∧ IsJacobianWitness R f D} W := by
  refine ⟨fun R h => h.1, ?_⟩
  rintro R ⟨hR, hf, hD, hU⟩
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  obtain ⟨s, hs⟩ := hA.1
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  have hsA : ∀ x ∈ s, x ∈ A := fun x hx => hs ▸ Algebra.subset_adjoin hx
  set δ : K := (Matrix.of fun i l => D l (f i)).det with hδ
  set T : Set K := Set.range f ∪ (⋃ l : Fin c, (fun x => D l x) '' (s : Set K)) ∪ {δ, δ⁻¹} with hT
  have hTf : T.Finite := ((Set.finite_range f).union (Set.finite_iUnion fun l => (s.finite_toSet).image _)).union
    ((Set.finite_singleton _).insert _)
  have hTR : T ⊆ R := by
    rintro x ((⟨i, rfl⟩ | hx) | hx)
    · exact hf i
    · obtain ⟨l, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
      exact hD l y (hAR (hsA y hy))
    · rcases hx with rfl | rfl
      · exact hU.1
      · exact hU.2.2
  obtain ⟨h, hhA, hUh, hTh⟩ := hB.spread hRA hTf hTR
  have hac := hB.away_chart hA hhA hUh.2.1
  have hAA' : A ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A h := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hinv : h⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A h := Algebra.subset_adjoin (Or.inr rfl)
  have h0 : ∀ l, ∀ r : k, D l (algebraMap k K r) = 0 := fun l => fun r => (D l).map_algebraMap r
  have hDA : ∀ l, ∀ x ∈ A, D l x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A h := by
    intro l x hx
    rw [← hs] at hx
    exact (DerivationAdjoin.mem_and_derivation_mem_of_mem_adjoin (D l) (h0 l) (B := Desingularization.SemistableReduction.BirationalAlgebra.away A h) (fun y hy => ⟨hAA' (hsA y hy),
      hTh (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨l, y, hy, rfl⟩)))⟩) x hx).2
  have hDA' : ∀ l, ∀ x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A h, D l x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A h := by
    intro l x hx
    refine (DerivationAdjoin.mem_and_derivation_mem_of_mem_adjoin (D l) (h0 l) (B := Desingularization.SemistableReduction.BirationalAlgebra.away A h) ?_ x hx).2
    rintro y (hy | hy)
    · exact ⟨hAA' hy, hDA l y hy⟩
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨hinv, DerivationAdjoin.derivation_inv_mem (D l) hinv (hDA l h hhA)⟩
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away A h, hac.1, by rw [hac.2]; exact ⟨hRA, hUh⟩, ?_⟩
  intro R' hR'
  have hR'A : R' ∈ Desingularization.LogRegularModels.spec A := by rw [hac.2] at hR'; exact hR'.1
  obtain ⟨-, hle, hfr⟩ := hB.spec_iff.1 hR'
  refine ⟨hAW hR'A, fun i => hle (hTh (Or.inl (Or.inl ⟨i, rfl⟩))), ?_, hle (hTh (Or.inr (Or.inl rfl))), hU.2.1,
    hle (hTh (Or.inr (Or.inr rfl)))⟩
  intro l x hx
  obtain ⟨a, ha, b, hb, hUb, rfl⟩ := hfr x hx
  exact DerivationAdjoin.derivation_div_mem (D l) (hle ha) hUb.2.2 (hle (hDA' l a ha)) (hle (hDA' l b hb))
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

def IsJacobianWitnessOverValuationRing (R : Subalgebra vk.integer K) {c : ℕ} (f : Fin c → K) (D : Fin c → Derivation k K K) : Prop :=
  (∀ i, f i ∈ R) ∧ (∀ l, ∀ x ∈ R, D l x ∈ R) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (Matrix.of fun i l => D l (f i)).det

theorem isOpenSubspace_setOf_isJacobianWitnessOverValuationRing (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties vk) {W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K} (hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety W) {c : ℕ}
    (f : Fin c → K) (D : Fin c → Derivation k K K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace {R | R ∈ W ∧ IsJacobianWitnessOverValuationRing R f D} W := by
  refine ⟨fun R h => h.1, ?_⟩
  rintro R ⟨hR, hf, hD, hU⟩
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  obtain ⟨s, hs⟩ := hA.1
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  have hsA : ∀ x ∈ s, x ∈ A := fun x hx => hs ▸ Algebra.subset_adjoin hx
  set δ : K := (Matrix.of fun i l => D l (f i)).det with hδ
  set T : Set K := Set.range f ∪ (⋃ l : Fin c, (fun x => D l x) '' (s : Set K)) ∪ {δ, δ⁻¹} with hT
  have hTf : T.Finite := ((Set.finite_range f).union (Set.finite_iUnion fun l => (s.finite_toSet).image _)).union
    ((Set.finite_singleton _).insert _)
  have hTR : T ⊆ R := by
    rintro x ((⟨i, rfl⟩ | hx) | hx)
    · exact hf i
    · obtain ⟨l, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
      exact hD l y (hAR (hsA y hy))
    · rcases hx with rfl | rfl
      · exact hU.1
      · exact hU.2.2
  obtain ⟨h, hhA, hUh, hTh⟩ := hB.spread hRA hTf hTR
  have hac := hB.away_chart hA hhA hUh.2.1
  have hAA' : A ≤ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A h := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hinv : h⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A h := Algebra.subset_adjoin (Or.inr rfl)
  have h0 : ∀ l, ∀ r : vk.integer, D l (algebraMap vk.integer K r) = 0 := fun l => fun r => by
    have : algebraMap vk.integer K r = algebraMap k K (r : k) := rfl
    rw [this]; exact (D l).map_algebraMap _
  have hDA : ∀ l, ∀ x ∈ A, D l x ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A h := by
    intro l x hx
    rw [← hs] at hx
    exact (DerivationAdjoin.mem_and_derivation_mem_of_mem_adjoin (D l) (h0 l) (B := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A h) (fun y hy => ⟨hAA' (hsA y hy),
      hTh (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨l, y, hy, rfl⟩)))⟩) x hx).2
  have hDA' : ∀ l, ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A h, D l x ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A h := by
    intro l x hx
    refine (DerivationAdjoin.mem_and_derivation_mem_of_mem_adjoin (D l) (h0 l) (B := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A h) ?_ x hx).2
    rintro y (hy | hy)
    · exact ⟨hAA' hy, hDA l y hy⟩
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨hinv, DerivationAdjoin.derivation_inv_mem (D l) hinv (hDA l h hhA)⟩
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A h, hac.1, by rw [hac.2]; exact ⟨hRA, hUh⟩, ?_⟩
  intro R' hR'
  have hR'A : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A := by rw [hac.2] at hR'; exact hR'.1
  obtain ⟨-, hle, hfr⟩ := hB.spec_iff.1 hR'
  refine ⟨hAW hR'A, fun i => hle (hTh (Or.inl (Or.inl ⟨i, rfl⟩))), ?_, hle (hTh (Or.inr (Or.inl rfl))), hU.2.1,
    hle (hTh (Or.inr (Or.inr rfl)))⟩
  intro l x hx
  obtain ⟨a, ha, b, hb, hUb, rfl⟩ := hfr x hx
  exact DerivationAdjoin.derivation_div_mem (D l) (hle ha) hUb.2.2 (hle (hDA' l a ha)) (hle (hDA' l b hb))
end

end Desingularization.SemistableReduction.LevelSubrings
