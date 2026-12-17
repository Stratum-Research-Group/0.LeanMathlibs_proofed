import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ArchimedeanSubalgebra
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadDataAway
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadOutAtLevel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationPowerOnFormField
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.RankOneValuation
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LevelIdeal
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogBlowupOfToricResolution
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isUnitIn_comapSubalgebra_iff_isUnitIn_embedding (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (W : Subalgebra g.vE.integer K) (z : L.formField) :
    Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra W) z ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn W (L.incl z) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (map_ne_zero L.incl).2 h2, ?_⟩
    have : L.incl z⁻¹ ∈ W := h3
    rwa [map_inv₀] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (map_ne_zero L.incl).1 h2, ?_⟩
    show L.incl z⁻¹ ∈ W
    rwa [map_inv₀]

theorem mem_nonUnits_comapSubalgebra_iff_embedding_mem_nonunitsIn (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (W : Subalgebra g.vE.integer K) (z : L.formField) :
    z ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra W) ↔ L.incl z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn W :=
  ⟨fun h => ⟨h.1, fun hU => h.2 ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_iff_isUnitIn_embedding L W z).2 hU)⟩,
    fun h => ⟨h.1, fun hU => h.2 ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_iff_isUnitIn_embedding L W z).1 hU)⟩⟩

theorem isArchimedeanSubalgebra_of_comapSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (W : Subalgebra g.vE.integer K) (hV : ∀ x : K, x ∈ W ∨ x⁻¹ ∈ W) (h : Desingularization.SemistableReduction.LevelSubrings.IsArchimedeanSubalgebra (L.comapSubalgebra W)) :
    Desingularization.SemistableReduction.LevelSubrings.IsArchimedeanSubalgebra W := by
  intro x hx y
  by_cases hy0 : y = 0
  · exact ⟨0, by rw [hy0, zero_div]; exact W.zero_mem⟩
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ W.zero_mem)
  set V := (Desingularization.SemistableReduction.LevelSubrings.RankOneValuation.toValuationSubring W hV).valuation with hVdef
  have hmem : ∀ z : K, V z ≤ 1 ↔ z ∈ W := Desingularization.SemistableReduction.LevelSubrings.RankOneValuation.valuation_le_one_iff W hV
  have hVx : 1 < V x := not_le.1 fun hle => hx ((hmem x).1 hle)
  obtain ⟨t, ht, y₁, _, h1⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_pow_valuation_eq_formField L V x hx0
  obtain ⟨s, hs, y₂, _, h2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_pow_valuation_eq_formField L V y hy0
  have hy₁ : y₁ ∉ L.comapSubalgebra W := by
    intro hm
    have : V (L.incl y₁) ≤ 1 := (hmem _).2 hm
    rw [← h1] at this
    exact absurd this (not_le.2 (one_lt_pow₀ hVx ht.ne'))
  obtain ⟨n, hn⟩ := h y₁ hy₁ y₂
  have hn' : V (L.incl (y₂ / y₁ ^ n)) ≤ 1 := (hmem _).2 hn
  have hpos : ∀ m : ℕ, 0 < V x ^ m := fun m => pow_pos (lt_trans zero_lt_one hVx) m
  rw [map_div₀, map_pow, map_div₀, map_pow, ← h1, ← h2, ← pow_mul, div_le_one₀ (hpos _)] at hn'
  refine ⟨t * n, (hmem _).1 ?_⟩
  rw [map_div₀, map_pow, div_le_one₀ (hpos _)]
  by_contra hcon
  have h3 : (V x ^ (t * n)) ^ s < V y ^ s := pow_lt_pow_left₀ (not_le.1 hcon) zero_le hs.ne'
  have h4 : V x ^ (t * n) ≤ (V x ^ (t * n)) ^ s := le_self_pow₀ (one_le_pow₀ hVx.le) hs.ne'
  exact absurd hn' (not_le.2 (lt_of_le_of_lt h4 h3))

theorem exists_isArchimedeanSubalgebra_dominating_of_isVertical_formField [IsAlgClosed kk] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {A : Subalgebra g.vE.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) {p : Ideal A}
    (hp : p.IsPrime) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) {O : Subalgebra g.vE.integer K} (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O)
    (hdom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (T Ss : Finset L.formField)
    (hT : A = Algebra.adjoin g.vE.integer (L.incl '' (T : Set L.formField))) (hSs : ∀ z ∈ Ss, L.incl z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn O) :
    ∃ W : Subalgebra g.vE.integer K, (∀ x : K, x ∈ W ∨ x⁻¹ ∈ W) ∧ W ≠ ⊤ ∧ Desingularization.SemistableReduction.LevelSubrings.IsArchimedeanSubalgebra W ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∧ ∀ z ∈ Ss, L.incl z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn W := by
  classical
  obtain ⟨c⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.nonempty_pointedAffineCurve Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsFGSubalgebraLocalizingToLevelRing L
  obtain ⟨hch, hfr, -, -, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isAffineChart_modelChart_of_eq_adjoin L c hA T hT
  have hl1 : L.comapSubalgebra A = Algebra.adjoin kk (L.subfieldIntegers ∪ (T : Set L.formField)) := by
    conv_lhs => rw [hT]
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoin_finset_chart_definedOver kk g K L T).2
  set A₀ : Subalgebra kk L.formField := c.Oc ⊔ Algebra.adjoin kk ((T ∪ Ss : Finset L.formField) : Set L.formField) with hA₀
  have hfg : A₀.FG := c.fg.sup (Subalgebra.fg_adjoin_finset _)
  have hmono : c.Oc ⊔ Algebra.adjoin kk (T : Set L.formField) ≤ A₀ :=
    sup_le_sup_left (Algebra.adjoin_mono (Finset.coe_subset.2 Finset.subset_union_left)) _
  have hfr₀ : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A₀ := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr x
    exact ⟨a, hmono ha, b, hmono hb, hb0, rfl⟩
  have hOs : Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra (L.comapSubalgebra O) := fun x => (hO (L.incl x)).imp id (fun h => by
    show L.incl x⁻¹ ∈ O
    rwa [map_inv₀])
  have hOst : ∀ W : Subalgebra g.vE.integer K, L.subfieldIntegers ⊆ (L.comapSubalgebra W : Set L.formField) := by
    rintro W y ⟨x, _, hx1, hy⟩
    show L.incl y ∈ W
    rw [hy]; exact Desingularization.SemistableReduction.LevelSubrings.algebraMap_mem_subalgebra_of_valuation_le_one W hx1
  have hAR : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hTA : ∀ z ∈ T, L.incl z ∈ A := fun z hz => by
    rw [hT]; exact Algebra.subset_adjoin ⟨z, hz, rfl⟩
  have hle : A₀ ≤ L.comapSubalgebra O := by
    refine sup_le (fun x hx => hOst O (c.le hx)) (Algebra.adjoin_le ?_)
    intro z hz
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hz) with hz | hz
    · exact hdom.1 (hAR (hTA z hz))
    · exact (hSs z hz).1
  have hpis : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra O) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_mem_nonUnits_of_isVertical L (R := O) (hdom.2 hV)
  obtain ⟨R₀, O', hA₀R, hloc, hdomR₀, hV', hdom', -, harch⟩ :=
    Desingularization.SemistableReduction.LevelSubrings.exists_isArchimedeanSubalgebra_dominating_isLocalSubalgebra (L.comapSubalgebra O) A₀ hOs hfg hfr₀ hle L.formUniformizer (le_sup_left (a := c.Oc) c.pis) L.formUniformizer_ne_zero_of_form hpis
  have hnon : ∀ z ∈ R₀, z ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra O) → z ∈ Desingularization.LogRegularModels.nonUnits R₀ := fun z hz hzO =>
    ⟨hz, fun hU => hzO.2 ⟨hzO.1, hU.2.1, hdomR₀.1 hU.2.2⟩⟩
  have hunit : ∀ z ∈ R₀, Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra O) z → Desingularization.LogRegularModels.IsUnitIn R₀ z := fun z hz hU => by
    by_contra hcon
    exact (hdomR₀.2 ⟨hz, hcon⟩).2 hU
  have hpisR₀ : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits R₀ := hnon _ (hA₀R (le_sup_left (a := c.Oc) c.pis)) hpis
  have hOstR₀ : L.subfieldIntegers ⊆ (R₀ : Set L.formField) := c.subfieldIntegers_subset_of_formUniformizer_mem_nonUnits hloc (le_trans le_sup_left hA₀R) hpisR₀
  obtain ⟨W, hWV, hWdn, hWc, hWdom⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuationSubring_extending_formField kk g K L O' hV' (fun y hy => hdom'.1 (hOstR₀ hy)) (hdom'.2 hpisR₀)
  have hdnA : L.comapSubalgebra A ≤ R₀ := by
    rw [hl1]
    refine Algebra.adjoin_le ?_
    rintro z (hz | hz)
    · exact hOstR₀ hz
    · exact hA₀R (le_sup_right (a := c.Oc)
        (Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_left _ hz))))
  have hdnR : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ≤ R₀ := by
    intro x hx
    obtain ⟨a, d, had, ha, hd, hxd⟩ := L.exists_mul_eq_of_mem_comapSubalgebra_localizationAt A hch hp hx
    have hd0 : d ≠ 0 := fun h => hd (by
      rw [show (⟨L.incl d, had⟩ : A) = 0 from Subtype.ext (by show L.incl d = 0; rw [h, map_zero])]
      exact p.zero_mem)
    have hdU : Desingularization.LogRegularModels.IsUnitIn R₀ d := by
      refine hunit d (hdnA had) ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_iff_isUnitIn_embedding L O d).2 ⟨hdom.1 (hAR had), (map_ne_zero L.incl).2 hd0, hdom.1 ?_⟩)
      exact Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal hd
    have hx' : x = a * d⁻¹ := by rw [← hxd, mul_inv_cancel_right₀ hd0]
    rw [hx']
    exact mul_mem (hdnA ha) hdU.2.2
  have hdomR : Desingularization.LogRegularModels.Dominates R₀ (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) :=
    ⟨hdnR, fun x hx => hnon x (hdnR hx.1) ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_comapSubalgebra_iff_embedding_mem_nonunitsIn L O x).2 (hdom.2 ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_comapSubalgebra_iff_embedding_mem_nonunitsIn L _ x).1 hx)))⟩
  have hdomO' : Desingularization.LogRegularModels.Dominates O' (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) :=
    ⟨le_trans hdomR.1 hdom'.1, fun x hx => hdom'.2 (hdomR.2 hx)⟩
  have hPt : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := (Desingularization.SemistableReduction.LevelSubrings.verticalLocalizationPointDefinedOver_of_linearDisjointSymm Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm kk g K L A p hp hch hV).1
  have hWR := hWdom _ hdomO'
  rw [← hPt] at hWR
  refine ⟨W, hWV, ?_, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isArchimedeanSubalgebra_of_comapSubalgebra L W hWV (hWdn ▸ harch), hWR, ?_⟩
  · intro htop
    exact (hWc g.π g.π_lt).2 ⟨htop ▸ Algebra.mem_top, (map_ne_zero _).2 g.π_ne, htop ▸ Algebra.mem_top⟩
  · intro z hz
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_comapSubalgebra_iff_embedding_mem_nonunitsIn, hWdn]
    refine hdom'.2 (hnon z (hA₀R (le_sup_right (a := c.Oc)
      (Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ hz))))) ?_)
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_comapSubalgebra_iff_embedding_mem_nonunitsIn L O z).2 (hSs z hz)
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
