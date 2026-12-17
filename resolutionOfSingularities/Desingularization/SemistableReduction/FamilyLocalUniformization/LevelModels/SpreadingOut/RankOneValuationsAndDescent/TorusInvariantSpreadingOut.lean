import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GradedPieces
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadDataAway
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.CurveShrinking
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadOutAtLevel
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogBlowupOfToricResolution
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isUnitIn_left_of_isUnitIn_mul {F : Type u} [Field F] [Algebra kk F] {S : Subalgebra kk F} {a b : F} (ha : a ∈ S) (hb : b ∈ S)
    (h : Desingularization.LogRegularModels.IsUnitIn S (a * b)) : Desingularization.LogRegularModels.IsUnitIn S a := by
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h.2.1
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h.2.1
  refine ⟨ha, ha0, ?_⟩
  have hinv : a⁻¹ = b * (a * b)⁻¹ := by field_simp
  rw [hinv]
  exact mul_mem hb h.2.2

theorem isLogRegular_of_isUnitIn_coordinateRing [IsAlgClosed kk] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (c : L.PointedAffineCurve) {A : Subalgebra g.vE.integer K} (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A)
    {A' : Subalgebra kk L.formField} (hmod : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra A) A') (hO : c.Oc ≤ A') {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K}
    (hAX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X) (hH : ∀ R ∈ X, ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal (L.comapSubalgebra R)) :
    ∀ S ∈ Desingularization.LogRegularModels.spec A', (∀ w ∈ c.Oc, w ≠ 0 → Desingularization.LogRegularModels.IsUnitIn S w) → Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal S := by
  intro S hS hU
  have hOS : c.Oc ≤ S := le_trans hO (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hS)
  have hOst : L.subfieldIntegers ⊆ (S : Set L.formField) := by
    intro y hy
    obtain ⟨a, ha, u, hu, hu0, _, rfl⟩ := c.frac y hy
    rw [div_eq_mul_inv]
    exact mul_mem (hOS ha) (hU u hu hu0).2.2
  obtain ⟨q, hq, rfl⟩ := hmod.mem_spec_of_subfieldIntegers_subset hS hOst
  obtain ⟨p, hp, hpq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isPrime_comap_eq L hch hq
  have hdn : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = Desingularization.LogRegularModels.localizationAt (L.comapSubalgebra A) q := by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hch hp, hpq]
  rw [← hdn]
  refine hH _ (hAX ⟨p, hp, rfl⟩) ?_
  intro hV
  apply hV.2
  obtain ⟨y, hy⟩ := L.base g.π (L.le g.π_mem)
  have hyO : y ∈ L.subfieldIntegers := ⟨g.π, L.le g.π_mem, g.π_lt.le, hy⟩
  have hπ0 : algebraMap g.Eb K g.π ≠ 0 := (map_ne_zero _).2 g.π_ne
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy
    exact hπ0 hy.symm
  obtain ⟨a, ha, u, hu, hu0, _, hyau⟩ := c.frac y hyO
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_div] at hyau
    exact hy0 hyau
  have hyi : y⁻¹ ∈ Desingularization.LogRegularModels.localizationAt (L.comapSubalgebra A) q := by
    rw [hyau, inv_div, div_eq_mul_inv]
    exact mul_mem (hOS hu) (hU a ha ha0).2.2
  rw [← hdn] at hyi
  refine ⟨hV.1, hπ0, ?_⟩
  have h1 : L.incl y⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := hyi
  rwa [map_inv₀, hy] at h1

theorem prod_mem_subfieldIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {ι : Type*} (s : Finset ι) (f : ι → L.formField) (h : ∀ i ∈ s, f i ∈ L.subfieldIntegers) : ∏ i ∈ s, f i ∈ L.subfieldIntegers := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.one_mem_subfieldIntegers
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact L.mul_mem_subfieldIntegers (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end

theorem exists_spreadingOut_torusInvariantPair_of_isLogRegular {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {j : ℕ}
    (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (s : Set (Subalgebra g.vE.integer K)) (hfin : s.Finite)
    (hsch : ∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hcov : F.X = ⋃ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A)
    (T : Subalgebra g.vE.integer K → Finset L.formField)
    (hT : ∀ A ∈ s, A = Algebra.adjoin g.vE.integer (L.incl '' (T A : Set L.formField)))
    (hTh : ∀ A ∈ s, ∀ x ∈ T A, ∃ l, L.incl x ∈ F.G.pc l)
    (hH : ∀ R ∈ F.X, ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal (L.comapSubalgebra R)) :
    ∃ (sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L F.X) (F' : Desingularization.LogRegularModels.TorusInvariantPair kk L.formField j),
      sp.IsLogRegularOffSpecialFiber ∧ F'.X = sp.𝒳 ∧ F'.π = L.uniformizerIdeal ∧ ∀ l x, x ∈ F'.G.pc l ↔ L.incl x ∈ F.G.pc l := by
  classical
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  obtain ⟨c⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.nonempty_pointedAffineCurve Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsFGSubalgebraLocalizingToLevelRing L
  have hm := fun A (hA : A ∈ s) => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isAffineChart_modelChart_of_eq_adjoin L c (hsch A hA) (T A) (hT A hA)
  have hsub : ∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ F.X := fun A hA => by
    rw [hcov]
    exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA
  have hsh : ∀ A : Subalgebra g.vE.integer K, ∃ t : L.formField, A ∈ s → (t ∈ c.Oc ∧ t ≠ 0 ∧ t⁻¹ ∈ L.subfieldIntegers ∧
      ∀ S ∈ Desingularization.LogRegularModels.spec (c.modelChart (T A)), Desingularization.LogRegularModels.IsUnitIn S t → Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer → Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal S) := by
    intro A
    by_cases hA : A ∈ s
    · obtain ⟨hch, _, hc, hO, hmod⟩ := hm A hA
      obtain ⟨t, h1, h2, h3, h4⟩ :=
        Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsShrinkingOfCurveGood kk g K L c (c.modelChart (T A)) hc hO (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLogRegular_of_isUnitIn_coordinateRing L c hch hmod hO (hsub A hA) hH)
      exact ⟨t, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h hA⟩
  choose tt htt using hsh
  set t₁ : L.formField := ∏ A ∈ hfin.toFinset, tt A with ht₁
  have ht₁O : t₁ ∈ c.Oc := Subalgebra.prod_mem _ fun A hA => (htt A (hfin.mem_toFinset.1 hA)).1
  have ht₁0 : t₁ ≠ 0 := Finset.prod_ne_zero_iff.2 fun A hA => (htt A (hfin.mem_toFinset.1 hA)).2.1
  have ht₁i : t₁⁻¹ ∈ L.subfieldIntegers := by
    rw [ht₁, ← Finset.prod_inv_distrib]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_mem_subfieldIntegers L _ _ fun A hA => (htt A (hfin.mem_toFinset.1 hA)).2.2.1
  obtain ⟨t, t₂, d, htO, ht0, ht₂, htt₂, hds, hdm⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_spreadData_model_eq_away L F.var c s hfin (fun A hA => ⟨hsch A hA, (hm A hA).1⟩) hcov
      (fun A => c.modelChart (T A)) (fun A hA => ⟨(hm A hA).2.2.1, (hm A hA).2.2.2.1, (hm A hA).2.2.2.2⟩)
      t₁ ht₁O ht₁0 ht₁i
  let sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L F.X :=
    { 𝒳 := d.modelSpace, var := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.modelSpaceIsVariety kk g K L F.X d, pin := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizerMemModelSpacePoints kk g K L F.X d,
      sub := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFormsMemModelSpace kk g K L F.X d, lev := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalPointsHaveLevel kk g K L F.X d,
      cov := ⟨s, hfin, fun A hA => ⟨hsch A hA, (hm A hA).1⟩, hcov⟩,
      vert := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.nonUnitUniformizerPointsAreVertical kk g K L F.X d, loc := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.modelSpacePointsAreLevelForms kk g K L F.X d,
      chart := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsModelChartInModelSpace kk g K L F.X d }
  have hHor : sp.IsLogRegularOffSpecialFiber := by
    intro S hS hpi
    obtain ⟨A, hA, hSA⟩ := Set.mem_iUnion₂.1 hS
    rw [hds] at hA
    rw [hdm, (hB.away_chart (hm A hA).2.2.1 ((hm A hA).2.2.2.1 htO) ht0).2] at hSA
    obtain ⟨hSA, hUt⟩ := hSA
    have hOS : c.Oc ≤ S := le_trans (hm A hA).2.2.2.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hSA)
    refine (htt A hA).2.2.2 S hSA ?_ hpi
    have hsplit : t = tt A * ((∏ B ∈ hfin.toFinset.erase A, tt B) * t₂) := by
      rw [htt₂, ht₁, ← Finset.mul_prod_erase _ _ (hfin.mem_toFinset.2 hA), mul_assoc]
    rw [hsplit] at hUt
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_left_of_isUnitIn_mul (hOS (htt A hA).1) (hOS (mul_mem (Subalgebra.prod_mem _ fun B hB' => ?_) ht₂)) hUt
    exact (htt B (hfin.mem_toFinset.1 (Finset.mem_of_mem_erase hB'))).1
  obtain ⟨A₀, hA₀⟩ := d.ne
  rw [hds] at hA₀
  obtain ⟨G', hG'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.gradingDescendsToLevelField kk g K L j F.G A₀ (T A₀) (hsch A₀ hA₀) (hT A₀ hA₀) (hTh A₀ hA₀)
  have hpis0 : L.formUniformizer ∈ G'.pc 0 := by
    rw [hG']
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_gradedPiece_zero_of_mem_subfieldIntegers L F.G (c.le c.pis)
  refine ⟨sp, { X := d.modelSpace, G := G', π := L.uniformizerIdeal, var := sp.var, inv := ?_, idl := ?_, πinv := ?_, reg := ?_ },
    hHor, rfl, rfl, ?_⟩
  · intro R hR
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
    refine ⟨d.m A, d.mch A hA, ?_, hRA, Set.subset_biUnion_of_mem (u := fun A => Desingularization.LogRegularModels.spec (d.m A)) hA⟩
    rw [hds] at hA
    rw [hdm]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.modelChartAwayIsInvariant kk g K L j F.G G' hG' c (T A) (hTh A hA) (hm A hA).2.1 t htO
  · intro A _ hsubA
    exact ⟨{L.formUniformizer}, Set.finite_singleton _, Set.singleton_subset_iff.2 (sp.formUniformizer_mem_of_spec_subset_model hB hsubA),
      ⟨L.formUniformizer, rfl, L.formUniformizer_ne_zero_of_form⟩, fun _ _ => rfl⟩
  · intro A _ _ hsubA
    refine ⟨{L.formUniformizer}, Set.singleton_subset_iff.2 (sp.formUniformizer_mem_of_spec_subset_model hB hsubA), fun f hf => ⟨0, ?_⟩, fun _ _ => rfl⟩
    rw [Set.mem_singleton_iff.1 hf]
    exact hpis0
  · intro R hR h1
    exact hHor R hR (Desingularization.SemistableReduction.LevelSubrings.isUnitIn_formUniformizer_of_one_mem_uniformizerIdeal L (sp.pin R hR) h1)
  · intro l x
    show x ∈ G'.pc l ↔ _
    rw [hG']
    exact Iff.rfl

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
