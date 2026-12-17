import Desingularization.SemistableReduction.GoodModels.GoodModelOfScheme
import Desingularization.SemistableReduction.GoodModels.GluedChartSchemes.GluedModel

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory Limits Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
open scoped NNReal

noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
universe u

@[instance_reducible]
def discretelyValuedBaseSubfieldOfRingEquiv {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {O : Type u} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (κ : O ≃+* vk.integer) : Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk := by
  have hex := IsDiscreteValuationRing.exists_irreducible O
  let ϖ := Classical.choose hex
  have hϖ : Irreducible ϖ := Classical.choose_spec hex
  have hunit : ∀ y : vk.integer, vk (y : k) = 1 → IsUnit y := fun y hy =>
    (Valuation.integer.integers vk).isUnit_iff_valuation_eq_one.2 hy
  have hκ0 : κ ϖ ≠ 0 := fun h => hϖ.ne_zero (κ.injective (h.trans (map_zero κ).symm))
  exact
    { E₀ := ⊤
      alg := fun x => isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : Subfield k))
      ϖ₀ := ((κ ϖ : vk.integer) : k)
      mem := trivial
      ne := fun h => hκ0 (Subtype.ext h)
      lt := by
        refine lt_of_le_of_ne (κ ϖ).2 fun h => hϖ.not_isUnit ?_
        have := (hunit _ h).map κ.symm.toRingHom
        simpa using this
      unif := by
        intro x _ hx
        let y0 : vk.integer := ⟨x, (Valuation.mem_integer_iff _ _).2 hx.le⟩
        have hy0 : ¬ IsUnit y0 := fun hu =>
          (ne_of_lt hx) ((Valuation.integer.integers vk).isUnit_iff_valuation_eq_one.1 hu)
        have hmem : κ.symm y0 ∈ IsLocalRing.maximalIdeal O := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu; exact hy0 (by simpa using hu.map κ.toRingHom)
        rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.mem_span_singleton] at hmem
        obtain ⟨z, hz⟩ := hmem
        refine ⟨((κ z : vk.integer) : k), trivial, (κ z).2, ?_⟩
        have : y0 = κ ϖ * κ z := by rw [← map_mul, ← hz, RingEquiv.apply_symm_apply]
        exact congrArg Subtype.val this }

theorem exists_flat_separated_model_of_charts : ExistsFlatSchemeOfVariety.{u} := by
  intro k _ vk O _ _ _ κ Ks _ _ 𝒳 hV
  letI : Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk := discretelyValuedBaseSubfieldOfRingEquiv κ
  obtain ⟨⟨s, hfin, hne, hch, hW⟩, hsep⟩ := hV
  subst hW
  let D : GluedCharts.Charts vk Ks := ⟨s, hfin, hne, hch, hsep⟩
  exact ⟨GluedCharts.gluedScheme D, inferInstance, GluedCharts.GluedSchemeToSpecBase κ.toRingHom, (GluedCharts.gluedSeparatedModel D).toValuedFunctionFieldModel, GluedCharts.modelSpace_eq_iUnion_spec,
    fun y => GluedCharts.functionFieldEquiv_germ_toSpecBase_appTop κ.toRingHom y, GluedCharts.isSeparated_toSpecBase _, GluedCharts.locallyOfFiniteType_toSpecBase _ κ.surjective, GluedCharts.quasiCompact_toSpecBase _,
    GluedCharts.flat_toSpecBase _ κ.bijective⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
end
