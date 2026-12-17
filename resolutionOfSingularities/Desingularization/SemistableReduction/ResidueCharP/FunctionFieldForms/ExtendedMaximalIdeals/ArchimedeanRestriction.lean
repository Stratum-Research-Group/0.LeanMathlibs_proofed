import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ArchimedeanSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ValuationPowerDescent
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.RankOneValuationSubring
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocallyGeneratedIdeal
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.RestrictedSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ValuationRingExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.VerticalLocalizationForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.HorizontalLocalizationForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegersSplit
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LinearIndependenceOverFieldForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.AdjoinForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.Noetherian
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.RankOneValuationDomination
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullPropertiesAtPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.PropertiesAtAllLevels

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isUnitIn_restrictSubalgebra_iff_isUnitIn_inclusion (L : FunctionFieldForm g K) (W : Subalgebra g.vE.integer K) (z : L.FormField) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra W) z ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn W (L.incl z) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (map_ne_zero L.incl).2 h2, ?_⟩
    have : L.incl z⁻¹ ∈ W := h3
    rwa [map_inv₀] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (map_ne_zero L.incl).1 h2, ?_⟩
    show L.incl z⁻¹ ∈ W
    rwa [map_inv₀]

theorem mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem (L : FunctionFieldForm g K) (W : Subalgebra g.vE.integer K) (z : L.FormField) :
    z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra W) ↔ L.incl z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn W :=
  ⟨fun h => ⟨h.1, fun hU => h.2 ((isUnitIn_restrictSubalgebra_iff_isUnitIn_inclusion L W z).2 hU)⟩,
    fun h => ⟨h.1, fun hU => h.2 ((isUnitIn_restrictSubalgebra_iff_isUnitIn_inclusion L W z).1 hU)⟩⟩

theorem isArchimedeanSubalgebra_of_restrictSubalgebra (L : FunctionFieldForm g K) (W : Subalgebra g.vE.integer K) (hV : ∀ x : K, x ∈ W ∨ x⁻¹ ∈ W) (h : IsArchimedeanSubalgebra (L.restrictSubalgebra W)) :
    IsArchimedeanSubalgebra W := by
  intro x hx y
  by_cases hy0 : y = 0
  · exact ⟨0, by rw [hy0, zero_div]; exact W.zero_mem⟩
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ W.zero_mem)
  set V := (RankOneValuation.toValuationSubring W hV).valuation with hVdef
  have hmem : ∀ z : K, V z ≤ 1 ↔ z ∈ W := RankOneValuation.valuation_le_one_iff W hV
  have hVx : 1 < V x := not_le.1 fun hle => hx ((hmem x).1 hle)
  obtain ⟨t, ht, y₁, _, h1⟩ := exists_pow_valuation_eq_inclusion L V x hx0
  obtain ⟨s, hs, y₂, _, h2⟩ := exists_pow_valuation_eq_inclusion L V y hy0
  have hy₁ : y₁ ∉ L.restrictSubalgebra W := by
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

theorem isAffineChart_restrictSubalgebra (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hch : IsChartDefinedOverForm L A) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (L.restrictSubalgebra A) := by
  refine ⟨?_, fun z => ?_, fun x hx => ?_⟩
  · obtain ⟨s, hs⟩ := exists_finset_eq_adjoin_inclusion L A hA.1 hch
    rw [hs, (adjoinHasForm kk g K L s).2]
    exact Subalgebra.fg_adjoin_finset s
  · have := HeightOneLocalization.isFractionRing_restrictSubalgebra L A A hA hch le_rfl
    obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := L.restrictSubalgebra A) z
    exact ⟨a, a.2, b, b.2, fun h => nonZeroDivisors.ne_zero hb (by ext; simpa using h), e.symm⟩
  · have h : IsIntegral A (L.incl x) := hx.map_of_comp_eq (L.restrictSubalgebraHom A) L.incl (by ext y; rfl)
    exact hA.2.2 _ h

theorem exists_isArchimedeanSubalgebra_dominates_nonunitsIn_of_isVertical [CharZero g.Eb] (L : FunctionFieldForm g K) {A : Subalgebra g.vE.integer K}
    (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hch : IsChartDefinedOverForm L A) {p : Ideal A} (hp : p.IsPrime) (hV : IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p))
    {O : Subalgebra g.vE.integer K} (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (hdom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p))
    (Ss : Finset L.FormField) (hSs : ∀ z ∈ Ss, L.incl z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn O) :
    ∃ W : Subalgebra g.vE.integer K, (∀ x : K, x ∈ W ∨ x⁻¹ ∈ W) ∧ W ≠ ⊤ ∧ IsArchimedeanSubalgebra W ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∧ ∀ z ∈ Ss, L.incl z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn W := by
  classical
  haveI := hp
  have hD : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.DominatedByRankOneValuation L.valuation := dominatedByRankOneValuation_of_normalizationFinite (fun _ _ _ A hA => (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver).isNoetherianRing_of_fg A hA)
    (normalizationFinite_discreteSubfieldOver kk g g.E₀ L.toDiscreteSubfieldOver) (localizationHeightLeOneIsRankOne_atAllLevels kk g g.E₀ L.toDiscreteSubfieldOver) (principalIdealTheoremAtPoint_atAllLevels kk g g.E₀ L.toDiscreteSubfieldOver)
  have hPt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) :=
    ⟨L.restrictSubalgebra A, isAffineChart_restrictSubalgebra L A hA hch, p.comap (L.restrictSubalgebraHom A), Ideal.comap_isPrime _ _, restrictSubalgebra_localizationAt_eq L hch hp⟩
  have hpisR : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := LevelIdeal.uniformizerForm_mem_nonunitsIn_of_isVertical L hV
  have hne : L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ≠ ⊤ := by
    intro h
    rw [h] at hpisR
    exact hpisR.2 ⟨Algebra.mem_top, LevelIdeal.uniformizerForm_ne_zero L, Algebra.mem_top⟩
  have hOs : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsValuationSubalgebra (L.restrictSubalgebra O) := fun x => (hO (L.incl x)).imp id (fun h => by
    show L.incl x⁻¹ ∈ O
    rwa [map_inv₀])
  have hdomS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (L.restrictSubalgebra O) (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) :=
    ⟨fun x hx => hdom.1 hx, fun x hx => (mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem L O x).2 (hdom.2 ((mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem L _ x).1 hx))⟩
  obtain ⟨O', hV', hR1, hdom', hS'⟩ := hD hPt hne hOs hdomS (S := (Ss : Set L.FormField)) Ss.finite_toSet
    (fun z hz => (mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem L O z).2 (hSs z hz))
  obtain ⟨W, hWV, hWdn, hWc, hWdom⟩ := valuationRingExtendsFromForm kk g K L O' hV' (hdom'.2 hpisR)
  have hPtL : IsPointDefinedOverForm L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := (formOfVerticalLocalization_of_split_of_linearIndep integersSplitOverLevelIntegers linearIndepOverFieldFormOfLevelField kk g K L A p hp hch hV).1
  have hWR := hWdom _ hdom'
  rw [← hPtL] at hWR
  have harch : IsArchimedeanSubalgebra O' := by
    intro x hx y
    have hxi : x⁻¹ ∈ O' := (hV' x).resolve_left hx
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O'.zero_mem)
    obtain ⟨n, hn⟩ := RankOneValuation.exists_pow_mul_mem O' hV' hR1.2.2 hxi (inv_ne_zero hx0) (by rwa [inv_inv]) y
    refine ⟨n, ?_⟩
    rwa [div_eq_mul_inv, ← inv_pow, mul_comm]
  refine ⟨W, hWV, ?_, isArchimedeanSubalgebra_of_restrictSubalgebra L W hWV (by rw [hWdn]; exact harch), hWR, ?_⟩
  · intro htop
    exact (hWc g.π g.π_lt).2 ⟨htop ▸ Algebra.mem_top, (map_ne_zero _).2 g.π_ne, htop ▸ Algebra.mem_top⟩
  · intro z hz
    rw [← mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem, hWdn]
    exact hS' (Finset.mem_coe.2 hz)
end

end Desingularization.SemistableReduction.LevelIdeals
