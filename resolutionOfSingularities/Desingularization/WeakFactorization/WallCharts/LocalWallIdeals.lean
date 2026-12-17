import Desingularization.WeakFactorization.WallCharts.LocalWallIdealProperty
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem span_span_of_le {x R : Subalgebra k K} (h : x ≤ R) (G : Set K) : _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn x G) = _root_.Desingularization.LogRegularModels.spanIn R G := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  have key : ∀ y ∈ (Submodule.span x G : Set K), y ∈ (Submodule.span R G : Set K) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span hz
    | zero => exact (Submodule.span R G).zero_mem
    | add a b _ _ ha hb => exact (Submodule.span R G).add_mem ha hb
    | smul c a _ ha =>
      have hc : c • a = (⟨(c : K), h c.2⟩ : R) • a := rfl
      rw [hc]
      exact (Submodule.span R G).smul_mem _ ha
  apply Set.Subset.antisymm
  · exact SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr key)
  · exact SetLike.coe_subset_coe.mpr (Submodule.span_mono Submodule.subset_span)
end

private theorem exists_valuation_dominating {k K : Type u} [Field k] [Field K] [Algebra k K]
    {R : Subalgebra k K} (hR : SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) :
    ∃ O : Subalgebra k K, (∀ z : K, z ∈ O ∨ z⁻¹ ∈ O) ∧ LogRegularModels.Dominates O R := by
  unfold SemistableReduction.BirationalAlgebra.IsLocalSubalgebra at hR
  have unit_of : ∀ a : R.toSubring, LogRegularModels.IsUnitIn R (a : K) → IsUnit a := by
    intro a ha
    obtain ⟨-, h0, hinv⟩ := ha
    exact IsUnit.of_mul_eq_one (⟨(a : K)⁻¹, hinv⟩ : R.toSubring) (Subtype.ext (mul_inv_cancel₀ h0))
  haveI : IsLocalRing R.toSubring := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases hR a a.2 with h | h
    · exact Or.inl (unit_of a h)
    · exact Or.inr (unit_of (1 - a) h)
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.mk R.toSubring)
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  refine ⟨{ B.toSubring with algebraMap_mem' := fun c => hle (R.algebraMap_mem c) }, ?_, ?_⟩
  · intro z
    exact B.mem_or_inv_mem z
  unfold LogRegularModels.Dominates
  refine ⟨fun z hz => hle hz, ?_⟩
  intro z hz
  obtain ⟨hzR, hzn⟩ := hz
  refine ⟨hle hzR, fun hu => hzn ?_⟩
  obtain ⟨-, h0, hinv⟩ := hu
  have hunit : IsUnit (Subring.inclusion hle ⟨z, hzR⟩) :=
    IsUnit.of_mul_eq_one (⟨z⁻¹, hinv⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ h0))
  obtain ⟨v, hv⟩ := isUnit_of_map_unit (Subring.inclusion hle) _ hunit
  have h1 : (z : K) * (((v⁻¹ : (R.toSubring)ˣ) : R.toSubring) : K) = 1 := by
    have := congrArg Subtype.val v.mul_inv
    rw [hv] at this
    exact this
  have hmem : (((v⁻¹ : (R.toSubring)ˣ) : R.toSubring) : K) = z⁻¹ := eq_inv_of_mul_eq_one_right h1
  exact ⟨hzR, h0, hmem ▸ ((v⁻¹ : (R.toSubring)ˣ) : R.toSubring).2⟩

private theorem eq_of_dominates_of_local {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : LogRegularModels.Model k K} (hX : LogRegularModels.IsNormalVariety X)
    {R R₁ R₂ : Subalgebra k K} (h₁ : R₁ ∈ X) (h₂ : R₂ ∈ X)
    (hR : SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R)
    (d₁ : LogRegularModels.Dominates R R₁) (d₂ : LogRegularModels.Dominates R R₂) : R₁ = R₂ := by
  unfold LogRegularModels.IsNormalVariety at hX
  obtain ⟨O, hO, dO⟩ := exists_valuation_dominating hR
  unfold LogRegularModels.Dominates at d₁ d₂ dO
  exact hX.2 R₁ h₁ R₂ h₂ O hO ⟨le_trans d₁.1 dO.1, d₁.2.trans dO.2⟩ ⟨le_trans d₂.1 dO.1, d₂.2.trans dO.2⟩

theorem wall_ideal_local (k : Type u) [Field k] [PerfectField k] : WallIdealLocal k := by
  intro K L _ _ _ _ S hS x hx R hR hd l
  have hN := S.wallSpace.isVariety_space
  unfold WallSideData.Admissible at hS
  have hc := (hS.2.2.2.1 x hx).1
  unfold ToricChart.IsChartAt at hc
  have hw := hc.2.1
  unfold ToricChart.SpansWeightIdeals at hw
  unfold WallSideData.weightIdeal chartWeightIdeal LogRegularModels.pullback
  have hset : {f | ∃ R₁ ∈ S.wallSpace.space, LogRegularModels.Dominates R R₁ ∧
      f ∈ weightIdeal S.fieldMap S.wallSpace.charts l R₁} =
      LogRegularModels.spanIn x
        ((S.chamberIndex x).monomial '' {m | m ∈ (S.chamberIndex x).exponentCone ∧ (S.chamberIndex x).weight m = l}) := by
    rw [← hw l]
    ext f
    constructor
    · rintro ⟨R₁, h₁, d₁, hf⟩
      rwa [eq_of_dominates_of_local hN h₁ hx hR d₁ hd] at hf
    · intro hf
      exact ⟨x, hx, hd, hf⟩
  rw [hset]
  unfold LogRegularModels.Dominates at hd
  exact span_span_of_le hd.1 _

theorem wall_ideal_local_toric (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.WeightIdealLocal' k := by
  exact wall_ideal_local k

end Desingularization.WeakFactorization.WallCharts
