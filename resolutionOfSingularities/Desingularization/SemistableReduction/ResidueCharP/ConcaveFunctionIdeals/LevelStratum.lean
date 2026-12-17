import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StratumIdealPrime
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable abbrev levelStratum (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Subalgebra L.valuation.integer L.FormField :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra R) (levelStratumIdeal L R)

theorem subalgebra_coe_ne_zero_of_not_mem_ideal {k F : Type u} [CommRing k] [Field F] [Algebra k F] {A : Subalgebra k F} {p : Ideal A} {s : A}
    (hs : s ∉ p) : (s : F) ≠ 0 := by
  intro h
  apply hs
  have e : s = 0 := Subtype.ext h
  rw [e]
  exact p.zero_mem

theorem inv_mem_levelStratum (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {s : L.restrictSubalgebra R} (hs : s ∉ levelStratumIdeal L R) :
    (s : L.FormField)⁻¹ ∈ levelStratum L R :=
  Algebra.subset_adjoin (Set.mem_union_right _ ⟨s, hs, rfl⟩)

theorem restrictSubalgebra_le_levelStratum (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : L.restrictSubalgebra R ≤ levelStratum L R := le_localizationAt _ _

theorem inclusion_not_mem_stratumDescentSubmodule (hLv : LevelDescentHypotheses.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K}
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R)
    {s : L.restrictSubalgebra R} (hs : s ∉ levelStratumIdeal L R) : L.incl s ∉ stratumDescentSubmodule L R :=
  fun h => hs (mem_levelStratumIdeal_of_inclusion_mem_descentSubmodule hLv L hI hV hP h)

theorem inv_mem_stratum_of_not_mem_stratumDescentSubmodule (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : IsVertical g R) (hOM : NonUnitMonomialMemSpan L R)
    {t : K} (htR : t ∈ R) (ht : t ∉ stratumDescentSubmodule L R) : t⁻¹ ∈ stratum g R :=
  Algebra.subset_adjoin (Set.mem_union_right _ ⟨⟨t, htR⟩, fun h => ht ((mem_stratumIdeal_iff_mem_stratumDescentSubmodule L R hV hOM _).1 h), rfl⟩)

theorem self_le_stratum (R : Subalgebra g.vE.integer K) : R ≤ stratum g R :=
  fun _ hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem baseChangeSubalgebra_levelStratum_le_stratum (hLv : LevelDescentHypotheses.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K}
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R)
    (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) (hOM : NonUnitMonomialMemSpan L R) : L.baseChangeSubalgebra (levelStratum L R) ≤ stratum g R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨a, s, hs, rfl⟩ := exists_eq_div_of_mem_localizationAt_of_isPrime _ _ hLevelStratumIdealIsPrime hz
  rw [map_div₀, div_eq_mul_inv]
  exact (stratum g R).mul_mem (self_le_stratum R a.2) (inv_mem_stratum_of_not_mem_stratumDescentSubmodule L hV hOM s.2 (inclusion_not_mem_stratumDescentSubmodule hLv L hI hV hP hs))

theorem mem_nonunitsIn_levelStratum_of_mem_levelStratumIdeal (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) {a : L.restrictSubalgebra R}
    (ha : a ∈ levelStratumIdeal L R) : (a : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (levelStratum L R) :=
  ⟨restrictSubalgebra_le_levelStratum L R a.2, not_isUnitIn_localizationAt_of_mem _ _ hLevelStratumIdealIsPrime a ha⟩

theorem div_mem_nonunitsIn_levelStratum (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) {a s : L.restrictSubalgebra R}
    (ha : a ∈ levelStratumIdeal L R) (hs : s ∉ levelStratumIdeal L R) : (a : L.FormField) / s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (levelStratum L R) := by
  have hs0 := subalgebra_coe_ne_zero_of_not_mem_ideal hs
  refine ⟨by rw [div_eq_mul_inv]; exact (levelStratum L R).mul_mem (restrictSubalgebra_le_levelStratum L R a.2) (inv_mem_levelStratum L R hs), fun hu => ?_⟩
  refine not_isUnitIn_localizationAt_of_mem _ _ hLevelStratumIdealIsPrime a ha ⟨restrictSubalgebra_le_levelStratum L R a.2, fun h0 => hu.2.1 (by rw [h0, zero_div]), ?_⟩
  have e : (a : L.FormField)⁻¹ = ((a : L.FormField) / s)⁻¹ * (s : L.FormField)⁻¹ := by
    have ha0 : (a : L.FormField) ≠ 0 := fun h0 => hu.2.1 (by rw [h0, zero_div])
    field_simp
  rw [e]
  exact (levelStratum L R).mul_mem hu.2.2 (inv_mem_levelStratum L R hs)

theorem exists_eq_div_of_mem_nonunitsIn_levelStratum (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) {y : L.FormField}
    (hy : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (levelStratum L R)) :
    ∃ a s : L.restrictSubalgebra R, a ∈ levelStratumIdeal L R ∧ s ∉ levelStratumIdeal L R ∧ y = a / s := by
  obtain ⟨a, s, hs, rfl⟩ := exists_eq_div_of_mem_localizationAt_of_isPrime _ _ hLevelStratumIdealIsPrime hy.1
  refine ⟨a, s, ?_, hs, rfl⟩
  by_contra ha
  have hs0 := subalgebra_coe_ne_zero_of_not_mem_ideal hs
  have ha0 := subalgebra_coe_ne_zero_of_not_mem_ideal ha
  refine hy.2 ⟨hy.1, div_ne_zero ha0 hs0, ?_⟩
  rw [inv_div, div_eq_mul_inv]
  exact (levelStratum L R).mul_mem (restrictSubalgebra_le_levelStratum L R s.2) (inv_mem_levelStratum L R ha)

theorem add_mem_nonunitsIn_levelStratum (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) :
    ∀ a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (levelStratum L R), ∀ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (levelStratum L R), a + b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (levelStratum L R) := by
  intro y hy z hz
  obtain ⟨a, s, ha, hs, rfl⟩ := exists_eq_div_of_mem_nonunitsIn_levelStratum L hLevelStratumIdealIsPrime hy
  obtain ⟨b, t, hb, ht, rfl⟩ := exists_eq_div_of_mem_nonunitsIn_levelStratum L hLevelStratumIdealIsPrime hz
  have hst : s * t ∉ levelStratumIdeal L R := fun h => (hLevelStratumIdealIsPrime.mem_or_mem h).elim hs ht
  have e : (a : L.FormField) / s + b / t = ((a * t + b * s : L.restrictSubalgebra R) : L.FormField) / ((s * t : L.restrictSubalgebra R) : L.FormField) := by
    have := subalgebra_coe_ne_zero_of_not_mem_ideal hs
    have := subalgebra_coe_ne_zero_of_not_mem_ideal ht
    push_cast
    field_simp
  rw [e]
  exact div_mem_nonunitsIn_levelStratum L hLevelStratumIdealIsPrime ((levelStratumIdeal L R).add_mem ((levelStratumIdeal L R).mul_mem_right _ ha)
    ((levelStratumIdeal L R).mul_mem_right _ hb)) hst

theorem baseChangeSubalgebra_le_baseChangeSubalgebra_levelStratum (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : L.baseChangeSubalgebra (L.restrictSubalgebra R) ≤ L.baseChangeSubalgebra (levelStratum L R) :=
  Algebra.adjoin_mono (Set.image_mono (restrictSubalgebra_le_levelStratum L R))

theorem exists_not_mem_levelStratumIdeal_mul_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) {b : K}
    (hb : b ∈ L.baseChangeSubalgebra (levelStratum L R)) : ∃ s : L.restrictSubalgebra R, s ∉ levelStratumIdeal L R ∧ b * L.incl s ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R) := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨a, s, hs, rfl⟩ := exists_eq_div_of_mem_localizationAt_of_isPrime _ _ hLevelStratumIdealIsPrime hz
    refine ⟨s, hs, ?_⟩
    have hs0 : L.incl s ≠ 0 := (map_ne_zero _).2 (subalgebra_coe_ne_zero_of_not_mem_ideal hs)
    rw [map_div₀, div_mul_cancel₀ _ hs0]
    exact inclusion_mem_extendSubalgebra L _ a.2
  | algebraMap r =>
    refine ⟨1, (Ideal.ne_top_iff_one _).1 hLevelStratumIdealIsPrime.ne_top, ?_⟩
    rw [OneMemClass.coe_one, map_one, mul_one]
    exact (L.baseChangeSubalgebra (L.restrictSubalgebra R)).algebraMap_mem r
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, h1⟩ := hx
    obtain ⟨t, ht, h2⟩ := hy
    refine ⟨s * t, fun h => (hLevelStratumIdealIsPrime.mem_or_mem h).elim hs ht, ?_⟩
    have e : (x + y) * L.incl ((s * t : L.restrictSubalgebra R) : L.FormField) = x * L.incl s * L.incl t + y * L.incl t * L.incl s := by
      push_cast
      rw [map_mul]
      ring
    rw [e]
    exact (L.baseChangeSubalgebra _).add_mem ((L.baseChangeSubalgebra _).mul_mem h1 (inclusion_mem_extendSubalgebra L _ t.2))
      ((L.baseChangeSubalgebra _).mul_mem h2 (inclusion_mem_extendSubalgebra L _ s.2))
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs, h1⟩ := hx
    obtain ⟨t, ht, h2⟩ := hy
    refine ⟨s * t, fun h => (hLevelStratumIdealIsPrime.mem_or_mem h).elim hs ht, ?_⟩
    have e : (x * y) * L.incl ((s * t : L.restrictSubalgebra R) : L.FormField) = (x * L.incl s) * (y * L.incl t) := by
      push_cast
      rw [map_mul]
      ring
    rw [e]
    exact (L.baseChangeSubalgebra _).mul_mem h1 h2

theorem mem_span_stratumDescentSubmodule_of_mem_extendedMaxIdeal (hLv : LevelDescentHypotheses.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K}
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R)
    (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) (hOM : NonUnitMonomialMemSpan L R) {x : L.baseChangeSubalgebra (levelStratum L R)} (hx : x ∈ L.extendedMaxIdeal (levelStratum L R)) :
    (x : K) ∈ Submodule.span (stratum g R) (stratumDescentSubmodule L R : Set K) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨y, hy, hxy⟩ | ⟨c, hc, hxc⟩
    · obtain ⟨a, s, ha, hs, rfl⟩ := exists_eq_div_of_mem_nonunitsIn_levelStratum L hLevelStratumIdealIsPrime hy
      rw [← hxy, map_div₀, div_eq_mul_inv, mul_comm]
      have h1 : (L.incl s)⁻¹ ∈ stratum g R := inv_mem_stratum_of_not_mem_stratumDescentSubmodule L hV hOM s.2 (inclusion_not_mem_stratumDescentSubmodule hLv L hI hV hP hs)
      have : (L.incl s)⁻¹ * L.incl a = (⟨_, h1⟩ : stratum g R) • L.incl a := rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (inclusion_mem_stratumDescentSubmodule L ha))
    · rw [hxc]
      exact Submodule.subset_span (algebraMap_mem_stratumDescentSubmodule_of_valuation_lt_one L hc)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : ((a • x : L.baseChangeSubalgebra (levelStratum L R)) : K) =
        (⟨a, baseChangeSubalgebra_levelStratum_le_stratum hLv L hI hV hP hLevelStratumIdealIsPrime hOM a.2⟩ : stratum g R) • (x : K) := by
      simp [Subalgebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ hx

theorem mem_stratumDescentSubmodule_of_mem_extendedMaxIdeal (hLv : LevelDescentHypotheses.{u}) (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R)
    (hLevelStratumIdealIsPrime : LevelStratumIdealIsPrime L R) (hOM : NonUnitMonomialMemSpan L R) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R)
    {x : L.baseChangeSubalgebra (levelStratum L R)} (hx : x ∈ L.extendedMaxIdeal (levelStratum L R)) (hxR : (x : K) ∈ R) : (x : K) ∈ stratumDescentSubmodule L R :=
  mem_stratumDescentSubmodule_of_mem_span_localizationAt hLv L hV hP hLevelStratumIdealIsPrime hOM hI (mem_span_stratumDescentSubmodule_of_mem_extendedMaxIdeal hLv L hI hV hP hLevelStratumIdealIsPrime hOM hx) hxR

end
end Desingularization.SemistableReduction.LevelIdeals
