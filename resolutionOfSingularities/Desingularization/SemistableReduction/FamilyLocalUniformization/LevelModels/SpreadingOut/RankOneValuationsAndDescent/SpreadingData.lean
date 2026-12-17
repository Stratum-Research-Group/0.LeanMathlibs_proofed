import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.AgreementLocus
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem le_away {F : Type u} [Field F] [Algebra kk F] (A : Subalgebra kk F) (f : F) : A ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A f :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits.away {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {A : Subalgebra g.vE.integer K} {A' : Subalgebra kk L.formField} (h : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra A) A') {t : L.formField}
    (hti : t⁻¹ ∈ L.subfieldIntegers) : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra A) (Desingularization.SemistableReduction.BirationalAlgebra.away A' t) := by
  have hO := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L A
  have hle : Desingularization.SemistableReduction.BirationalAlgebra.away A' t ≤ L.comapSubalgebra A := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact h.le hx
    · rw [Set.mem_singleton_iff.1 hx]
      exact hO hti
  intro x
  constructor
  · intro hx
    obtain ⟨a, ha, u, hu, hu1, hui, hxa⟩ := (h x).1 hx
    exact ⟨a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_away _ _ ha, u, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_away _ _ hu, hu1, hui, hxa⟩
  · rintro ⟨a, ha, u, _, _, hui, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (hle ha) (hO hui)
end

theorem spreadingDataExists_of_existsFGSubalgebraLocalizingToLevelRing (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsFGSubalgebraLocalizingToLevelRing.{u}) : Desingularization.SemistableReduction.LevelSubrings.SpreadingDataExists.{u} := by
  classical
  intro kk _ _ g K _ _ L X hX ⟨s, hfin, hch, hcov⟩
  have hB0 := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  obtain ⟨c⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.nonempty_pointedAffineCurve hC L
  have hsub : ∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X := fun A hA => by
    rw [hcov]
    exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA
  have h1 : ∀ A : Subalgebra g.vE.integer K, ∃ A' : Subalgebra kk L.formField, A ∈ s →
      (Desingularization.LogRegularModels.IsAffineChart A' ∧ c.Oc ≤ A' ∧ Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra A) A') := by
    intro A
    by_cases hA : A ∈ s
    · obtain ⟨A', h⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsModelChartOverCurve kk g K L c A (hch A hA).1 (hch A hA).2
      exact ⟨A', fun _ => h⟩
    · exact ⟨⊥, fun h => absurd h hA⟩
  choose m₀ hm₀ using h1
  have h2 : ∀ A B : Subalgebra g.vE.integer K, ∃ t : L.formField, A ∈ s → B ∈ s → (t ∈ c.Oc ∧ t ≠ 0 ∧ t⁻¹ ∈ L.subfieldIntegers ∧
      ∀ R ∈ Desingularization.LogRegularModels.spec (m₀ A), ∀ R' ∈ Desingularization.LogRegularModels.spec (m₀ B), ∀ O : Subalgebra kk L.formField,
      (∀ x : L.formField, x ∈ O ∨ x⁻¹ ∈ O) → Desingularization.LogRegularModels.Dominates O R → Desingularization.LogRegularModels.Dominates O R' → t⁻¹ ∈ O → R = R') := by
    intro A B
    by_cases hA : A ∈ s
    · by_cases hB : B ∈ s
      · obtain ⟨t, h⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_mem_coordinateRing_separating_charts L c hX (hch A hA).1.1 (hch A hA).2 (hsub A hA) (hch B hB).1.1 (hch B hB).2 (hsub B hB)
          (hm₀ A hA).1 (hm₀ B hB).1 (hm₀ A hA).2.2 (hm₀ B hB).2.2 (hm₀ A hA).2.1 (hm₀ B hB).2.1
        exact ⟨t, fun _ _ => ⟨h.1, h.2⟩⟩
      · exact ⟨0, fun _ h => absurd h hB⟩
    · exact ⟨0, fun h => absurd h hA⟩
  choose τ hτ using h2
  set I : Finset (Subalgebra g.vE.integer K × Subalgebra g.vE.integer K) := hfin.toFinset ×ˢ hfin.toFinset with hI
  have hImem : ∀ p ∈ I, p.1 ∈ s ∧ p.2 ∈ s := fun p hp => by
    rw [hI, Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hp
    exact hp
  set t : L.formField := ∏ p ∈ I, τ p.1 p.2 with ht
  have ht0 : t ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (hτ p.1 p.2 (hImem p hp).1 (hImem p hp).2).2.1
  have htO : t ∈ c.Oc := Subalgebra.prod_mem _ fun p hp => (hτ p.1 p.2 (hImem p hp).1 (hImem p hp).2).1
  have hti : t⁻¹ ∈ L.subfieldIntegers := by
    rw [ht, ← Finset.prod_inv_distrib]
    exact L.mem_adjoin_subfieldIntegers_iff.1 (Subalgebra.prod_mem _ fun p hp => L.mem_adjoin_subfieldIntegers_iff.2 (hτ p.1 p.2 (hImem p hp).1 (hImem p hp).2).2.2.1)
  have hne : s.Nonempty := by
    obtain ⟨⟨s', _, ⟨A₀, hA₀⟩, _, hX'⟩, _⟩ := hX
    have hmem : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A₀ ⊥ ∈ X := by
      rw [hX']
      exact Set.mem_biUnion hA₀ ⟨⊥, Ideal.isPrime_bot, rfl⟩
    rw [hcov] at hmem
    obtain ⟨A, hA, _⟩ := Set.mem_iUnion₂.1 hmem
    exact ⟨A, hA⟩
  refine ⟨{ c := c, s := s, fin := hfin, ne := hne, ch := hch, cov := hcov, m := fun A => Desingularization.SemistableReduction.BirationalAlgebra.away (m₀ A) t,
            mch := fun A hA => (hB0.away_chart (hm₀ A hA).1 ((hm₀ A hA).2.1 htO) ht0).1,
            mO := fun A hA => (hm₀ A hA).2.1.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_away _ _),
            mod := fun A hA => (hm₀ A hA).2.2.away hti, sep := ?_ }⟩
  intro A hA B hB R hR R' hR' O hO hd hd'
  rw [(hB0.away_chart (hm₀ A hA).1 ((hm₀ A hA).2.1 htO) ht0).2] at hR
  rw [(hB0.away_chart (hm₀ B hB).1 ((hm₀ B hB).2.1 htO) ht0).2] at hR'
  refine (hτ A B hA hB).2.2.2 R hR.1 R' hR'.1 O hO hd hd' ?_
  have hAB : (A, B) ∈ I := by
    rw [hI, Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    exact ⟨hA, hB⟩
  have he : (τ A B)⁻¹ = (∏ p ∈ I.erase (A, B), τ p.1 p.2) * t⁻¹ := by
    rw [ht, ← Finset.mul_prod_erase I (fun p => τ p.1 p.2) hAB]
    have h3 : (∏ p ∈ I.erase (A, B), τ p.1 p.2) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
      (hτ p.1 p.2 (hImem p (Finset.mem_of_mem_erase hp)).1 (hImem p (Finset.mem_of_mem_erase hp)).2).2.1
    have h4 : τ A B ≠ 0 := (hτ A B hA hB).2.1
    field_simp
  rw [he]
  refine mul_mem (hd.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hR.1 ((hm₀ A hA).2.1 ?_))) (hd.1 hR.2.2.2)
  exact Subalgebra.prod_mem _ fun p hp =>
    (hτ p.1 p.2 (hImem p (Finset.mem_of_mem_erase hp)).1 (hImem p (Finset.mem_of_mem_erase hp)).2).1

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
