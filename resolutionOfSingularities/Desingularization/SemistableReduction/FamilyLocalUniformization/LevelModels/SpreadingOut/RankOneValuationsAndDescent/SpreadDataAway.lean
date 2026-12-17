import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GradedModelChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadingData
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem isAffineChart_modelChart_of_eq_adjoin {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (c : L.PointedAffineCurve) {A : Subalgebra g.vE.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (T : Finset L.formField)
    (hs : A = Algebra.adjoin g.vE.integer (L.incl '' (T : Set L.formField))) :
    Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A ∧ Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (c.Oc ⊔ Algebra.adjoin kk (T : Set L.formField)) ∧ Desingularization.LogRegularModels.IsAffineChart (c.modelChart T) ∧ c.Oc ≤ c.modelChart T ∧
      Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra A) (c.modelChart T) := by
  have hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A := by rw [hs]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoin_finset_chart_definedOver kk g K L T).1
  have hl1 : L.comapSubalgebra A = Algebra.adjoin kk (L.subfieldIntegers ∪ (T : Set L.formField)) := by
    conv_lhs => rw [hs]
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoin_finset_chart_definedOver kk g K L T).2
  set adjoinedChart : Subalgebra kk L.formField := c.Oc ⊔ Algebra.adjoin kk (T : Set L.formField) with hA0
  have hO := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L A
  have hA0le : adjoinedChart ≤ L.comapSubalgebra A := by
    refine sup_le (fun x hx => hO (c.le hx)) ?_
    rw [hl1]; exact Algebra.adjoin_mono Set.subset_union_right
  have hfg : adjoinedChart.FG := c.fg.sup ⟨T, rfl⟩
  have hfrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField adjoinedChart := by
    intro x
    obtain ⟨α, hα, β, hβ, hβ0, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_comapSubalgebra L hch hA.2.1 x
    rw [hl1] at hα hβ
    obtain ⟨a, ha, u, hu, hu0, _, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_coordinateRing_of_mem_adjoin L c _ hα
    obtain ⟨b, hb, w, hw, hw0, _, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_coordinateRing_of_mem_adjoin L c _ hβ
    have hb0 : b ≠ 0 := by rintro rfl; simp at hβ0
    refine ⟨a * w, mul_mem ha (le_sup_left (a := c.Oc) hw), b * u, mul_mem hb (le_sup_left (a := c.Oc) hu), mul_ne_zero hb0 hu0, ?_⟩
    field_simp
  have hN := (Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite kk hfg hfrac).1
  have hA0N : adjoinedChart ≤ Desingularization.LogRegularModels.normalization adjoinedChart := fun x hx =>
    Algebra.subset_adjoin (show IsIntegral adjoinedChart x from isIntegral_algebraMap (R := adjoinedChart) (x := ⟨x, hx⟩))
  have hNle : Desingularization.LogRegularModels.normalization adjoinedChart ≤ L.comapSubalgebra A := by
    refine Algebra.adjoin_le fun x hx => ?_
    exact (Desingularization.SemistableReduction.LevelSubrings.normalChart_hasNormalReducedLevelForm kk g K L A hch hA.2.2).1 x (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isIntegral_of_subalgebra_le hA0le hx)
  refine ⟨hch, hfrac, hN, le_trans le_sup_left hA0N, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · rw [hl1] at hx
    obtain ⟨a, ha, u, hu, _, hui, hxa⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_coordinateRing_of_mem_adjoin L c _ hx
    exact ⟨a, hA0N ha, u, hA0N (le_sup_left (a := c.Oc) hu), c.le hu, hui, hxa⟩
  · rintro ⟨a, ha, u, _, _, hui, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (hNle ha) (hO hui)

theorem exists_spreadData_model_eq_away {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (c : L.PointedAffineCurve) (s : Set (Subalgebra g.vE.integer K)) (hfin : s.Finite)
    (hch : ∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (hcov : X = ⋃ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A)
    (m₀ : Subalgebra g.vE.integer K → Subalgebra kk L.formField)
    (hm₀ : ∀ A ∈ s, Desingularization.LogRegularModels.IsAffineChart (m₀ A) ∧ c.Oc ≤ m₀ A ∧ Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra A) (m₀ A))
    (t₁ : L.formField) (ht₁ : t₁ ∈ c.Oc) (ht₁0 : t₁ ≠ 0) (ht₁i : t₁⁻¹ ∈ L.subfieldIntegers) :
    ∃ (t t₂ : L.formField) (d : Desingularization.SemistableReduction.LevelSubrings.SpreadData L X), t ∈ c.Oc ∧ t ≠ 0 ∧ t₂ ∈ c.Oc ∧ t = t₁ * t₂ ∧ d.s = s ∧ ∀ A, d.m A = Desingularization.SemistableReduction.BirationalAlgebra.away (m₀ A) t := by
  classical
  have hB0 := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  have hsub : ∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X := fun A hA => by
    rw [hcov]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA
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
    rw [hI, Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hp; exact hp
  set t₂ : L.formField := ∏ p ∈ I, τ p.1 p.2 with ht₂
  have ht₂0 : t₂ ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (hτ p.1 p.2 (hImem p hp).1 (hImem p hp).2).2.1
  have ht₂O : t₂ ∈ c.Oc := Subalgebra.prod_mem _ fun p hp => (hτ p.1 p.2 (hImem p hp).1 (hImem p hp).2).1
  have ht₂i : t₂⁻¹ ∈ L.subfieldIntegers := by
    rw [ht₂, ← Finset.prod_inv_distrib]
    exact L.mem_adjoin_subfieldIntegers_iff.1 (Subalgebra.prod_mem _ fun p hp => L.mem_adjoin_subfieldIntegers_iff.2 (hτ p.1 p.2 (hImem p hp).1 (hImem p hp).2).2.2.1)
  set t : L.formField := t₁ * t₂ with ht
  have ht0 : t ≠ 0 := mul_ne_zero ht₁0 ht₂0
  have htO : t ∈ c.Oc := mul_mem ht₁ ht₂O
  have hti : t⁻¹ ∈ L.subfieldIntegers := by rw [ht, mul_inv]; exact L.mul_mem_subfieldIntegers ht₁i ht₂i
  have hne : s.Nonempty := by
    obtain ⟨⟨s', _, ⟨A₀, hA₀⟩, _, hX'⟩, _⟩ := hX
    have hmem : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A₀ ⊥ ∈ X := by
      rw [hX']; exact Set.mem_biUnion hA₀ ⟨⊥, Ideal.isPrime_bot, rfl⟩
    rw [hcov] at hmem
    obtain ⟨A, hA, _⟩ := Set.mem_iUnion₂.1 hmem
    exact ⟨A, hA⟩
  refine ⟨t, t₂, ⟨c, s, hfin, hne, hch, hcov, fun A => Desingularization.SemistableReduction.BirationalAlgebra.away (m₀ A) t,
    fun A hA => (hB0.away_chart (hm₀ A hA).1 ((hm₀ A hA).2.1 htO) ht0).1,
    fun A hA => (hm₀ A hA).2.1.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_away _ _),
    fun A hA => (hm₀ A hA).2.2.away hti, ?_⟩, htO, ht0, ht₂O, rfl, rfl, fun _ => rfl⟩
  intro A hA B hB R hR R' hR' O hO hd hd'
  rw [(hB0.away_chart (hm₀ A hA).1 ((hm₀ A hA).2.1 htO) ht0).2] at hR
  rw [(hB0.away_chart (hm₀ B hB).1 ((hm₀ B hB).2.1 htO) ht0).2] at hR'
  refine (hτ A B hA hB).2.2.2 R hR.1 R' hR'.1 O hO hd hd' ?_
  have hAB : (A, B) ∈ I := by
    rw [hI, Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]; exact ⟨hA, hB⟩
  have he : (τ A B)⁻¹ = t₁ * (∏ p ∈ I.erase (A, B), τ p.1 p.2) * t⁻¹ := by
    rw [ht, ht₂, ← Finset.mul_prod_erase I (fun p => τ p.1 p.2) hAB]
    have h3 : (∏ p ∈ I.erase (A, B), τ p.1 p.2) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
      (hτ p.1 p.2 (hImem p (Finset.mem_of_mem_erase hp)).1 (hImem p (Finset.mem_of_mem_erase hp)).2).2.1
    have h4 : τ A B ≠ 0 := (hτ A B hA hB).2.1
    field_simp
  rw [he]
  refine mul_mem (hd.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hR.1 ((hm₀ A hA).2.1 (mul_mem ht₁ ?_)))) (hd.1 hR.2.2.2)
  exact Subalgebra.prod_mem _ fun p hp =>
    (hτ p.1 p.2 (hImem p (Finset.mem_of_mem_erase hp)).1 (hImem p (Finset.mem_of_mem_erase hp)).2).1

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
