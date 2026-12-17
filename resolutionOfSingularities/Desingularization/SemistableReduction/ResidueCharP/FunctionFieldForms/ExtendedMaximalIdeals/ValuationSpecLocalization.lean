import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ModelsOfFormCharts
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocalizationRestrictSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.VerticalLocalizationForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.BaseChangeSubalgebraMonotone
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ExtendedSubmoduleForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.DominatedPointUniqueness
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoherenceAtChartsAndPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IdealSheafPullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationFromCoherence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.GradedCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.VarietyProperties
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace LevelIdeal

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {F : Type u} [Field F] [Algebra k F]

theorem isUnitIn_mul {R : Subalgebra vk.integer F} {a b : F} (ha : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R a) (hb : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R b) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_mono {R S : Subalgebra vk.integer F} (h : R ≤ S) {a : F} (ha : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R a) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem algebraMap_mem_of_valuation_le_one (R : Subalgebra g.vE.integer K) (e : g.Eb) (he : g.vE e ≤ 1) : algebraMap g.Eb K e ∈ R :=
  R.algebraMap_mem (⟨e, he⟩ : g.vE.integer)

theorem exists_uniformizer_pow_eq_uniformizer_mul (L : FunctionFieldForm g K) : ∃ (N : ℕ) (e : g.Eb), g.vE e ≤ 1 ∧ L.ϖ ^ N = g.π * e := by
  have hpos : 0 < g.vE g.π := pos_iff_ne_zero.mpr ((map_ne_zero g.vE).mpr g.π_ne)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos L.lt
  refine ⟨N, L.ϖ ^ N / g.π, ?_, ?_⟩
  · rw [map_div₀, map_pow]; exact (div_le_one hpos).mpr hN.le
  · rw [mul_div_cancel₀ _ g.π_ne]

theorem specLocalization_valuation (L : FunctionFieldForm g K) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.specLocalizationProperties_of_isCoherentAtChartsAndPoints L.E (isCoherentAtChartsAndPoints_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver))

theorem restrictSubalgebra_localizationAt (L : FunctionFieldForm g K) {A : Subalgebra g.vE.integer K} (hch : IsChartDefinedOverForm L A) {p : Ideal A} (hp : p.IsPrime) :
    L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, d, had, ha, hd, hxd⟩ := L.exists_mul_eq_of_mem_restrictSubalgebra_localizationAt A hch hp hx
    have hd0 : d ≠ 0 := fun h => hd (by
      rw [show (⟨L.incl d, had⟩ : A) = 0 from Subtype.ext (by show L.incl d = 0; rw [h, map_zero])]; exact p.zero_mem)
    have hx' : x = a * d⁻¹ := by rw [← hxd, mul_inv_cancel_right₀ hd0]
    rw [hx']
    exact mul_mem (Algebra.subset_adjoin (Or.inl ha))
      (Algebra.subset_adjoin (Or.inr ⟨(⟨d, had⟩ : L.restrictSubalgebra A), hd, rfl⟩))
  · exact fun s hs => L.inclusion_mem_localizationAt_of_mem_localizationAt_restrict hp hs

theorem restrictSubalgebra_localizationAt_mem_spec {L : FunctionFieldForm g K} {A : Subalgebra g.vE.integer K} (hch : IsChartDefinedOverForm L A) {p : Ideal A} (hp : p.IsPrime) :
    L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A) := by
  rw [restrictSubalgebra_localizationAt L hch hp]
  exact ⟨_, hp.comap _, rfl⟩

theorem extendIdeal_span (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (T : Set L.FormField) :
    L.extendIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) T) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' T) := by
  apply subset_antisymm
  · show (Submodule.span R (L.incl '' _) : Set K) ⊆ (Submodule.span R (L.incl '' T) : Set K)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    show L.incl y ∈ Submodule.span R (L.incl '' T)
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      have hr : L.incl (r : L.FormField) ∈ R := r.2
      have : L.incl (r • x) = (⟨L.incl r, hr⟩ : R) • L.incl x := by
        show L.incl ((r : L.FormField) * x) = L.incl (r : L.FormField) * L.incl x
        rw [map_mul]
      rw [this]; exact Submodule.smul_mem _ _ hx
  · show (Submodule.span R (L.incl '' T) : Set K) ⊆ (Submodule.span R (L.incl '' _) : Set K)
    rw [SetLike.coe_subset_coe]
    exact Submodule.span_mono (Set.image_mono (Submodule.subset_span))
end

end LevelIdeal
end Desingularization.SemistableReduction.LevelIdeals
