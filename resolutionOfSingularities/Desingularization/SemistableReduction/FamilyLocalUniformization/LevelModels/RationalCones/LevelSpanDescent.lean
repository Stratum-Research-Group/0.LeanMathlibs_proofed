import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.MaximalIdealLevelGenerated
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelFormCondition
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem nonunitsIn_subset_span_monomials_freeParameters (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) {πR : Set K}
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (he : ∀ i, (C.e i : K) ∈ Set.range L.incl) (ys : Fin C.c → L.formField)
    (hys : ∀ i, L.incl (ys i) = C.y i) (τ : Fin C.m → Fin C.r → ℤ)
    (hτ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ τ s i) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R
      (L.incl '' ({f | ∃ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ, a ≠ 0 ∧ f = ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ a i : L.formFieldˣ) : L.formField)} ∪ Set.range ys) ∪
        {x | ∃ c : g.Eb, g.vE c < 1 ∧ x = algebraMap g.Eb K c}) := by
  have s0 : Fin C.m := ⟨0, Nat.pos_of_ne_zero (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.numVertices_ne_zero_of_isVertical R C hV)⟩
  intro x hx
  rw [C.maxl] at hx
  refine (Submodule.span_le.mpr ?_) hx
  rintro f (⟨q, hq, hq0, hqn, rfl⟩ | ⟨i, rfl⟩)
  · obtain ⟨n, hn1, hnQ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_le_one_snoc_mem_levelMonoid L.toDiscretelyValuedSubfield C.t τ hτ s0 q.1 hq0 q.2 hq
    by_cases ha : (Fin.snoc (α := fun _ => ℤ) q.2 n : Fin (C.r + 1) → ℤ) = 0
    · have h2 : q.2 = 0 := by
        funext i
        have := congrFun ha (Fin.castSucc i)
        simpa using this
      have hn : n = 0 := by
        have := congrFun ha (Fin.last C.r)
        simpa using this
      subst hn
      have hlt : g.vE q.1 < 1 := by
        rw [zpow_zero, div_one] at hn1
        rcases hn1.lt_or_eq with h | h
        · exact h
        · exfalso
          apply hqn
          intro s
          simp only [h2, Pi.neg_apply, neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one,
            mul_one, map_inv₀, h, inv_one, le_refl]
      apply Submodule.subset_span
      right
      refine ⟨q.1, hlt, ?_⟩
      simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm, h2]
    · have hmem : L.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ (Fin.snoc (α := fun _ => ℤ) q.2 n : Fin (C.r + 1) → ℤ) i : L.formFieldˣ) : L.formField)
          ∈ (Submodule.span R (L.incl '' ({f | ∃ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ, a ≠ 0 ∧ f = ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ a i : L.formFieldˣ) : L.formField)} ∪
            Set.range ys) ∪ {x | ∃ c : g.Eb, g.vE c < 1 ∧ x = algebraMap g.Eb K c})) :=
        Submodule.subset_span (Or.inl ⟨_, Or.inl ⟨_, hnQ, ha, rfl⟩, rfl⟩)
      have hc : algebraMap g.Eb K (q.1 / L.ϖ ^ n) ∈ R := R.algebraMap_mem (⟨_, hn1⟩ : g.vE.integer)
      have := Submodule.smul_mem _ (⟨_, hc⟩ : R) hmem
      rw [Subalgebra.smul_def, smul_eq_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_levelCoordinates_zpow] at this
      rw [SetLike.mem_coe]
      convert this using 1
      simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm, Fin.snoc_last, Fin.snoc_castSucc]
      rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ (zpow_ne_zero _ L.ne)]
  · exact Submodule.subset_span (Or.inl ⟨ys i, Or.inr ⟨i, rfl⟩, hys i⟩)

theorem embedding_mem_nonunitsIn_of_mem_nonUnits (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {y : L.formField} (h : y ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R)) :
    L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R :=
  ⟨h.1, fun hu => h.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_isUnitIn_embedding L R hu)⟩

end

def LevelSpanDescends : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk)
    (K : Type u) [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K)
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R)) (he : ∀ i, (C.e i : K) ∈ Set.range L.incl)
    (ys : Fin C.c → L.formField) (_ : ∀ i, L.incl (ys i) = C.y i) (_ : ∀ i, C.W i ∈ Set.range L.incl)
    (τ : Fin C.m → Fin C.r → ℤ) (_ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ τ s i),
    Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K → Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R → ∀ x ∈ L.comapSubalgebra R,
    L.incl x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R
      (L.incl '' ({f | ∃ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ, a ≠ 0 ∧ f = ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ a i : L.formFieldˣ) : L.formField)} ∪ Set.range ys) ∪
        {x | ∃ c : g.Eb, g.vE c < 1 ∧ x = algebraMap g.Eb K c}) →
    x ∈ Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) ({f | ∃ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ, a ≠ 0 ∧ f = ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ a i : L.formFieldˣ) : L.formField)} ∪ Set.range ys)

theorem maximalIdealLevelGenerated_of_levelSpanDescends (hD : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelSpanDescends.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MaximalIdealLevelGenerated.{u} := by
  intro p _ kk _ _ _ g K _ _ L R C he ys hys hW τ hτ hF hV hP x hx
  exact hD p kk g K L R C he ys hys hW τ hτ hF hV hP x hx.1
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.nonunitsIn_subset_span_monomials_freeParameters L R hV C he ys hys τ hτ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_nonunitsIn_of_mem_nonUnits L R hx))

theorem levelFormGood_of_levelSpanDescends (hT : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TrdegLevelEqSucc.{u}) (hD : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelSpanDescends.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFormGood.{u} := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFormGood_of_maximalIdealLevelGenerated hT (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.maximalIdealLevelGenerated_of_levelSpanDescends hD)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
