import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.StratumIdealPrime
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable abbrev levelStratumLocalization (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Subalgebra kk L.formField :=
  Desingularization.LogRegularModels.localizationAt (L.comapSubalgebra R) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R)

theorem coe_ne_zero_of_not_mem {k F : Type u} [Field k] [Field F] [Algebra k F] {A : Subalgebra k F} {p : Ideal A} {s : A}
    (hs : s ∉ p) : (s : F) ≠ 0 := fun h => hs (by
  have : s = 0 := Subtype.ext h
  rw [this]; exact p.zero_mem)

theorem inv_mem_levelStratumLocalization (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {s : L.comapSubalgebra R} (hs : s ∉ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R) :
    (s : L.formField)⁻¹ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R :=
  Algebra.subset_adjoin (Set.mem_union_right _ ⟨s, hs, rfl⟩)

theorem comapSubalgebra_le_levelStratumLocalization (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : L.comapSubalgebra R ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_localizationAt _ _

theorem embedding_not_mem_stratumSpan_of_not_mem_levelStratumIdeal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R)
    {s : L.comapSubalgebra R} (hs : s ∉ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R) : L.incl s ∉ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R := fun h => hs (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelStratumIdeal_of_embedding_mem_stratumSpan L hV hP h)

theorem inv_mem_stratum_of_not_mem_stratumSpan (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hOM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialMemStratumSpan L R)
    {t : K} (htR : t ∈ R) (ht : t ∉ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R) : t⁻¹ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R :=
  Algebra.subset_adjoin (Set.mem_union_right _ ⟨⟨t, htR⟩, fun h => ht ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_stratumIdeal_iff_mem_stratumSpan L R hV hOM _).1 h), rfl⟩)

theorem self_le_stratum (R : Subalgebra g.vE.integer K) : R ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R :=
  fun _ hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem baseChangeSubalgebra_levelStratumLocalization_le_stratum (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R)
    (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) (hOM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialMemStratumSpan L R) : L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨a, s, hs, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_of_mem_localizationAt _ _ hLevelStratumIdealPrime hz
  rw [map_div₀, div_eq_mul_inv]
  exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R).mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.self_le_stratum R a.2) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.inv_mem_stratum_of_not_mem_stratumSpan L hV hOM s.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_not_mem_stratumSpan_of_not_mem_levelStratumIdeal L hV hP hs))

theorem coe_mem_nonUnits_levelStratumLocalization (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) {a : L.comapSubalgebra R}
    (ha : a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R) : (a : L.formField) ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) :=
  ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_le_levelStratumLocalization L R a.2, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.not_isUnitIn_localizationAt_of_mem _ _ hLevelStratumIdealPrime a ha⟩

theorem div_mem_nonUnits_levelStratumLocalization (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) {a s : L.comapSubalgebra R}
    (ha : a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R) (hs : s ∉ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R) : (a : L.formField) / s ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) := by
  have hs0 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_ne_zero_of_not_mem hs
  refine ⟨by rw [div_eq_mul_inv]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R).mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_le_levelStratumLocalization L R a.2) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.inv_mem_levelStratumLocalization L R hs), fun hu => ?_⟩
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.not_isUnitIn_localizationAt_of_mem _ _ hLevelStratumIdealPrime a ha ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_le_levelStratumLocalization L R a.2, fun h0 => hu.2.1 (by rw [h0, zero_div]), ?_⟩
  have e : (a : L.formField)⁻¹ = ((a : L.formField) / s)⁻¹ * (s : L.formField)⁻¹ := by
    have ha0 : (a : L.formField) ≠ 0 := fun h0 => hu.2.1 (by rw [h0, zero_div])
    field_simp
  rw [e]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R).mul_mem hu.2.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.inv_mem_levelStratumLocalization L R hs)

theorem exists_eq_div_of_mem_nonUnits_levelStratumLocalization (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) {y : L.formField}
    (hy : y ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) :
    ∃ a s : L.comapSubalgebra R, a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R ∧ s ∉ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R ∧ y = a / s := by
  obtain ⟨a, s, hs, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_of_mem_localizationAt _ _ hLevelStratumIdealPrime hy.1
  refine ⟨a, s, ?_, hs, rfl⟩
  by_contra ha
  have hs0 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_ne_zero_of_not_mem hs
  have ha0 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_ne_zero_of_not_mem ha
  refine hy.2 ⟨hy.1, div_ne_zero ha0 hs0, ?_⟩
  rw [inv_div, div_eq_mul_inv]
  exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R).mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_le_levelStratumLocalization L R s.2) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.inv_mem_levelStratumLocalization L R ha)

theorem add_mem_nonUnits_levelStratumLocalization (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) :
    ∀ a ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R), ∀ b ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R), a + b ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) := by
  intro y hy z hz
  obtain ⟨a, s, ha, hs, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_of_mem_nonUnits_levelStratumLocalization L hLevelStratumIdealPrime hy
  obtain ⟨b, t, hb, ht, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_of_mem_nonUnits_levelStratumLocalization L hLevelStratumIdealPrime hz
  have hst : s * t ∉ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R := fun h => (hLevelStratumIdealPrime.mem_or_mem h).elim hs ht
  have e : (a : L.formField) / s + b / t = ((a * t + b * s : L.comapSubalgebra R) : L.formField) / ((s * t : L.comapSubalgebra R) : L.formField) := by
    have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_ne_zero_of_not_mem hs; have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_ne_zero_of_not_mem ht
    push_cast; field_simp
  rw [e]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.div_mem_nonUnits_levelStratumLocalization L hLevelStratumIdealPrime ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R).add_mem ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R).mul_mem_right _ ha)
    ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R).mul_mem_right _ hb)) hst

theorem baseChangeSubalgebra_comapSubalgebra_le_localization (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : L.baseChangeSubalgebra (L.comapSubalgebra R) ≤ L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R) :=
  Algebra.adjoin_mono (Set.image_mono (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_le_levelStratumLocalization L R))

theorem exists_not_mem_levelStratumIdeal_mul_mem_baseChange (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) {b : K}
    (hb : b ∈ L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) : ∃ s : L.comapSubalgebra R, s ∉ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R ∧ b * L.incl s ∈ L.baseChangeSubalgebra (L.comapSubalgebra R) := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨a, s, hs, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_of_mem_localizationAt _ _ hLevelStratumIdealPrime hz
    refine ⟨s, hs, ?_⟩
    have hs0 : L.incl s ≠ 0 := (map_ne_zero _).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_ne_zero_of_not_mem hs)
    rw [map_div₀, div_mul_cancel₀ _ hs0]
    exact L.embedding_mem_baseChangeSubalgebra _ a.2
  | algebraMap r =>
    refine ⟨1, (Ideal.ne_top_iff_one _).1 hLevelStratumIdealPrime.ne_top, ?_⟩
    rw [OneMemClass.coe_one, map_one, mul_one]
    exact (L.baseChangeSubalgebra (L.comapSubalgebra R)).algebraMap_mem r
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, h1⟩ := hx
    obtain ⟨t, ht, h2⟩ := hy
    refine ⟨s * t, fun h => (hLevelStratumIdealPrime.mem_or_mem h).elim hs ht, ?_⟩
    have e : (x + y) * L.incl ((s * t : L.comapSubalgebra R) : L.formField) = x * L.incl s * L.incl t + y * L.incl t * L.incl s := by
      push_cast; rw [map_mul]; ring
    rw [e]
    exact (L.baseChangeSubalgebra _).add_mem ((L.baseChangeSubalgebra _).mul_mem h1 (L.embedding_mem_baseChangeSubalgebra _ t.2)) ((L.baseChangeSubalgebra _).mul_mem h2 (L.embedding_mem_baseChangeSubalgebra _ s.2))
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs, h1⟩ := hx
    obtain ⟨t, ht, h2⟩ := hy
    refine ⟨s * t, fun h => (hLevelStratumIdealPrime.mem_or_mem h).elim hs ht, ?_⟩
    have e : (x * y) * L.incl ((s * t : L.comapSubalgebra R) : L.formField) = (x * L.incl s) * (y * L.incl t) := by
      push_cast; rw [map_mul]; ring
    rw [e]; exact (L.baseChangeSubalgebra _).mul_mem h1 h2

theorem mem_span_stratumSpan_of_mem_extendedMaximalIdeal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R)
    (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) (hOM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialMemStratumSpan L R) {x : L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)} (hx : x ∈ L.extendedMaximalIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) :
    (x : K) ∈ Submodule.span (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R : Set K) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨y, hy, hxy⟩ | ⟨c, hc, hxc⟩
    · obtain ⟨a, s, ha, hs, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_of_mem_nonUnits_levelStratumLocalization L hLevelStratumIdealPrime hy
      rw [← hxy, map_div₀, div_eq_mul_inv, mul_comm]
      have h1 : (L.incl s)⁻¹ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.inv_mem_stratum_of_not_mem_stratumSpan L hV hOM s.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_not_mem_stratumSpan_of_not_mem_levelStratumIdeal L hV hP hs)
      have : (L.incl s)⁻¹ * L.incl a = (⟨_, h1⟩ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) • L.incl a := rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_stratumSpan_of_mem_levelStratumIdeal L ha))
    · rw [hxc]; exact Submodule.subset_span (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_stratumSpan_of_valuation_lt_one L hc)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : ((a • x : L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) : K) = (⟨a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeSubalgebra_levelStratumLocalization_le_stratum L hV hP hLevelStratumIdealPrime hOM a.2⟩ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) • (x : K) := by
      simp [Subalgebra.smul_def]
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem mem_stratumSpan_of_mem_extendedMaximalIdeal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R)
    (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) (hOM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialMemStratumSpan L R) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R)
    {x : L.baseChangeSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)} (hx : x ∈ L.extendedMaximalIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumLocalization L R)) (hxR : (x : K) ∈ R) : (x : K) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_stratumSpan_of_mem_span_localizationAt L hV hP hLevelStratumIdealPrime hOM hI (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_span_stratumSpan_of_mem_extendedMaximalIdeal L hV hP hLevelStratumIdealPrime hOM hx) hxR

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
