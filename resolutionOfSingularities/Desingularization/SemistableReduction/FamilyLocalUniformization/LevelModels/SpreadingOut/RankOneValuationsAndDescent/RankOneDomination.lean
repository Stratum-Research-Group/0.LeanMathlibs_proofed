import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ArchimedeanDominationVertical
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExistsForm
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EssFiniteTypeOfFGFractionField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RankOneValuationDefs
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem algebraMap_carrier_mem_of_isUnitIn_uniformizer {R : Subalgebra g.vE.integer K} (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π)) (e : g.Eb) :
    algebraMap g.Eb K e ∈ R := by
  by_cases he : e = 0
  · rw [he, map_zero]; exact R.zero_mem
  have hve : 0 < (g.vE e)⁻¹ := inv_pos.2 (zero_lt_iff.2 ((g.vE.ne_zero_iff).2 he))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hve g.π_lt
  have h1 : g.vE (e * g.π ^ n) ≤ 1 := by
    rw [map_mul, map_pow]
    have := mul_le_mul_of_nonneg_left hn.le (zero_le (a := g.vE e))
    rwa [mul_inv_cancel₀ ((g.vE.ne_zero_iff).2 he)] at this
  have h2 : algebraMap g.Eb K e = algebraMap g.Eb K (e * g.π ^ n) * ((algebraMap g.Eb K g.π)⁻¹) ^ n := by
    rw [map_mul, map_pow, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hU.2.1), mul_one]
  rw [h2]
  exact mul_mem (Desingularization.SemistableReduction.LevelSubrings.algebraMap_mem_subalgebra_of_valuation_le_one R h1) (pow_mem hU.2.2 n)

theorem exists_isArchimedeanSubalgebra_dominating_of_not_isVertical {A : Subalgebra g.vE.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) {p : Ideal A}
    (hp : p.IsPrime) (hH : ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (hne : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p ≠ ⊤) {O : Subalgebra g.vE.integer K}
    (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (hdom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (S : Finset K)
    (hS : ∀ z ∈ S, z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn O) :
    ∃ W : Subalgebra g.vE.integer K, (∀ x : K, x ∈ W ∨ x⁻¹ ∈ W) ∧ W ≠ ⊤ ∧ Desingularization.SemistableReduction.LevelSubrings.IsArchimedeanSubalgebra W ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∧ ∀ z ∈ S, z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn W := by
  classical
  have : IsAlgClosed g.Eb := g.ground.1
  have hAR : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (algebraMap g.Eb K g.π) := by
    by_contra h
    exact hH ⟨Desingularization.SemistableReduction.LevelSubrings.algebraMap_mem_subalgebra_of_valuation_le_one _ g.π_lt.le, h⟩
  have hUO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn O (algebraMap g.Eb K g.π) := ⟨hdom.1 hU.1, hU.2.1, hdom.1 hU.2.2⟩
  let OE : Subalgebra g.Eb K := { O.toSubsemiring with algebraMap_mem' := fun e => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_carrier_mem_of_isUnitIn_uniformizer hUO e }
  have hOE : ∀ x, x ∈ OE ↔ x ∈ O := fun _ => Iff.rfl
  obtain ⟨t, ht⟩ := hA.1
  set A₀ : Subalgebra g.Eb K := Algebra.adjoin g.Eb ((t ∪ S : Finset K) : Set K) with hA₀
  have hAA₀ : ∀ x ∈ A, x ∈ A₀ := by
    intro x hx
    rw [← ht] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_left _ hx))
    | algebraMap r => exact A₀.algebraMap_mem (r : g.Eb)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hfr₀ : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A₀ := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
    exact ⟨a, hAA₀ a ha, b, hAA₀ b hb, hb0, rfl⟩
  have hle : A₀ ≤ OE := by
    refine Algebra.adjoin_le ?_
    intro z hz
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hz) with hz | hz
    · exact hdom.1 (hAR (ht ▸ Algebra.subset_adjoin hz))
    · exact (hS z hz).1
  obtain ⟨b, hbA, hb0, hbN⟩ : ∃ b ∈ A, b ≠ 0 ∧ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := by
    obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hne)
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
    refine ⟨b, hb, hb0, hAR hb, fun hbU => hx ?_⟩
    rw [div_eq_mul_inv]
    exact mul_mem (hAR ha) hbU.2.2
  have hbO : b ∈ Desingularization.LogRegularModels.nonUnits OE := ⟨(hdom.2 hbN).1, fun h => (hdom.2 hbN).2 ⟨h.1, h.2.1, h.2.2⟩⟩
  obtain ⟨R₀, O', hA₀R, -, hdomR₀, hV', hdom', hne', harch⟩ :=
    Desingularization.SemistableReduction.LevelSubrings.exists_isArchimedeanSubalgebra_dominating_isLocalSubalgebra OE A₀ hO (Subalgebra.fg_adjoin_finset _) hfr₀ hle b (hAA₀ b hbA) hb0 hbO
  have hnon : ∀ z ∈ R₀, z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn O → z ∈ Desingularization.LogRegularModels.nonUnits R₀ := fun z hz hzO =>
    ⟨hz, fun hU => hzO.2 ⟨hzO.1, hU.2.1, hdomR₀.1 hU.2.2⟩⟩
  have hunit : ∀ z ∈ R₀, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn O z → Desingularization.LogRegularModels.IsUnitIn R₀ z := fun z hz hU => by
    by_contra hcon
    exact (hdomR₀.2 ⟨hz, hcon⟩).2 ⟨hU.1, hU.2.1, hU.2.2⟩
  have hRR₀ : ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p, x ∈ R₀ := by
    intro x hx
    obtain ⟨a, d, hd, hxd⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt_of_isPrime hp hx
    have hd0 : (d : K) ≠ 0 := fun h => hd (by rw [show d = 0 from Subtype.ext h]; exact p.zero_mem)
    have hdU : Desingularization.LogRegularModels.IsUnitIn R₀ (d : K) :=
      hunit _ (hA₀R (hAA₀ _ d.2)) ⟨hdom.1 (hAR d.2), hd0, hdom.1 (Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal hd)⟩
    have hx' : x = a * (d : K)⁻¹ := by rw [← hxd, mul_inv_cancel_right₀ hd0]
    rw [hx']
    exact mul_mem (hA₀R (hAA₀ _ a.2)) hdU.2.2
  refine ⟨O'.restrictScalars g.vE.integer, hV', ?_, harch, ⟨fun x hx => hdom'.1 (hRR₀ x hx), ?_⟩, ?_⟩
  · intro htop
    apply hne'
    rw [eq_top_iff]
    intro x _
    have : x ∈ O'.restrictScalars g.vE.integer := htop ▸ Algebra.mem_top
    exact this
  · intro x hx
    have h1 := hdom'.2 (hnon x (hRR₀ x hx.1) (hdom.2 hx))
    exact ⟨h1.1, fun h => h1.2 ⟨h.1, h.2.1, h.2.2⟩⟩
  · intro z hz
    have h1 := hdom'.2 (hnon z (hA₀R (Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ hz)))) (hS z hz))
    exact ⟨h1.1, fun h => h1.2 ⟨h.1, h.2.1, h.2.2⟩⟩

theorem exists_isArchimedeanSubalgebra_dominating_of_isVertical [IsAlgClosed kk] {A : Subalgebra g.vE.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) {p : Ideal A}
    (hp : p.IsPrime) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) {O : Subalgebra g.vE.integer K} (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O)
    (hdom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (S : Finset K) (hS : ∀ z ∈ S, z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn O) :
    ∃ W : Subalgebra g.vE.integer K, (∀ x : K, x ∈ W ∨ x⁻¹ ∈ W) ∧ W ≠ ⊤ ∧ Desingularization.SemistableReduction.LevelSubrings.IsArchimedeanSubalgebra W ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∧ ∀ z ∈ S, z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn W := by
  classical
  obtain ⟨L₀⟩ := Desingularization.SemistableReduction.LevelSubrings.existsForm kk g K (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.essFiniteTypeOfFGFractionField kk g K A hA.1 hA.2.1)
  obtain ⟨t, ht⟩ := hA.1
  obtain ⟨L, -, hL⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding Desingularization.SemistableReduction.LevelSubrings.formsDirected L₀ (t ∪ S)
  have hpre : ∀ x : K, ∃ y : L.formField, x ∈ t ∪ S → L.incl y = x := by
    intro x
    by_cases hx : x ∈ t ∪ S
    · obtain ⟨y, hy⟩ := hL x hx; exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose pre hpre using hpre
  have himg : L.incl '' ((t.image pre : Finset L.formField) : Set L.formField) = (t : Set K) := by
    rw [Finset.coe_image, Set.image_image]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      show L.incl (pre y) ∈ _
      rw [hpre y (Finset.mem_union_left _ hy)]; exact hy
    · intro hx
      exact ⟨x, hx, hpre x (Finset.mem_union_left _ hx)⟩
  obtain ⟨W, h1, h2, h3, h4, h5⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isArchimedeanSubalgebra_dominating_of_isVertical_formField L hA hp hV hO hdom (t.image pre) (S.image pre) (by rw [himg, ht]) (by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
    rw [hpre s (Finset.mem_union_right _ hs)]
    exact hS s hs)
  refine ⟨W, h1, h2, h3, h4, fun z hz => ?_⟩
  have := h5 (pre z) (Finset.mem_image_of_mem _ hz)
  rwa [hpre z (Finset.mem_union_right _ hz)] at this
end

theorem dominatedByRankOneValuation_valuedGround {kk : Type u} [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.DominatedByRankOneValuation g.vE := by
  classical
  intro K _ _ R O S hR hne hO hdom hSf hS
  obtain ⟨A, hA, p, hp, rfl⟩ := hR
  have key : ∃ W : Subalgebra g.vE.integer K, (∀ x : K, x ∈ W ∨ x⁻¹ ∈ W) ∧ W ≠ ⊤ ∧ Desingularization.SemistableReduction.LevelSubrings.IsArchimedeanSubalgebra W ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∧ ∀ z ∈ hSf.toFinset, z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn W := by
    by_cases hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isArchimedeanSubalgebra_dominating_of_isVertical hA hp hV hO hdom _ fun z hz => hS (hSf.mem_toFinset.1 hz)
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isArchimedeanSubalgebra_dominating_of_not_isVertical hA hp hV hne hO hdom _ fun z hz => hS (hSf.mem_toFinset.1 hz)
  obtain ⟨W, h1, h2, h3, h4, h5⟩ := key
  exact ⟨W, h1, ⟨h1, h2, fun O' _ hle => h3.eq_or_eq_top_of_le O' hle⟩, h4, fun z hz => h5 z (hSf.mem_toFinset.2 hz)⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
