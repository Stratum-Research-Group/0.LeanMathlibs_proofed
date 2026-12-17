import Desingularization.WeakFactorization.ToricTowers.WeightIdeal.SingletonSpans
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.TorusChart.CenterTransversality SpanUnit MonomialSpan WeightIdeal

universe u

namespace WeightIdeal
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

noncomputable def baseWeightIdeal (S : WallSideData k K L) (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (w : ℕ) : _root_.Desingularization.LogRegularModels.IdealSheaf k K := fun R =>
  _root_.Desingularization.LogRegularModels.spanIn R {b | ∃ x ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates R x ∧ ∃ a, anchorOf S T r x R = some a ∧
    b = (S.chamberIndex x).monomial ((S.bound : ℤ) • a.characterFamily.coefficient w - (w : ℤ) • a.toric.weightMap)}

theorem baseWeightIdeal_eq (S : WallSideData k K L) (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (w : ℕ) {x R : Subalgebra k K}
    (hRl : IsLocalRing R) (hx : x ∈ S.wallSpace.space) (hd : _root_.Desingularization.LogRegularModels.Dominates R x) {a : ToricAnchor S T r x R}
    (ha : anchorOf S T r x R = some a) :
    baseWeightIdeal S T r w R = _root_.Desingularization.LogRegularModels.spanIn R {(S.chamberIndex x).monomial ((S.bound : ℤ) • a.characterFamily.coefficient w - (w : ℤ) • a.toric.weightMap)} := by
  have huniq : ∀ x' ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates R x' → x' = x :=
    fun x' hx' hd' => eq_of_dominated_by_common S.wallSpace.9 hx' hx hRl hd' hd
  show _root_.Desingularization.LogRegularModels.spanIn R _ = _
  congr 1
  ext b
  constructor
  · rintro ⟨x', hx', hd', a', ha', rfl⟩
    obtain rfl := huniq x' hx' hd'
    rw [ha, Option.some_inj] at ha'
    subst ha'
    rfl
  · intro hb
    rw [Set.mem_singleton_iff] at hb
    exact ⟨x, hx, hd, a, ha, hb⟩

theorem exists_anchor [PerfectField k] (hC : GoodChartOfIsChartAt k) (S : WallSideData k K L) (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor)
    (r : ℕ) (hH : TowerHypotheses S T r) {x R : Subalgebra k K} (hx : x ∈ S.wallSpace.space) (hR : R ∈ T.last)
    (hd : _root_.Desingularization.LogRegularModels.Dominates R x) : ∃ a, anchorOf S T r x R = some a := by
  obtain ⟨hsg, -, -, hchart, -⟩ := hH.side_ok
  have hG : GoodChart (S.chamberIndex x) :=
    hC K L S.fieldMap S.baseSpace S.centerIdeal S.wallSpace x (S.chamberIndex x) hx (hchart x hx).1
  obtain ⟨W, hW⟩ := hH.all_weight_hypothesis_last x hx R hR hd
  obtain ⟨χ, hχ⟩ := hG.1
  have hN : 0 < S.bound := S.wallSpace.weightBound_pos
  let cf : CoefficientFamily W :=
    ⟨fun l => WeightedMonomials.shiftedCharacter W χ l, fun l => WeightedMonomials.weight_shiftedCharacter W χ hχ l,
      fun l => WeightedMonomials.marked_shiftedCharacter W χ l,
      fun l i => CharacterFamily.rationalExponent_nonneg W hN χ hχ l i,
      fun l i => CharacterFamily.rationalExponent_periodic W hN χ hχ l i⟩
  have hne : Nonempty (ToricAnchor S T r x R) :=
    ⟨⟨W, hW, cf, fun l i => CharacterFamily.rationalExponent_lt_one W hN χ hχ l i,
      fun Sg w => CharacterFamily.graded_ideal_eq_chart_ideal _ Sg w
        (CharacterFamily.twist_ideal_eq_span_monomial W hG hN hsg χ hχ)
        (CharacterFamily.monomial_generator_mem W hG hN χ hχ w)⟩⟩
  refine ⟨Classical.choice hne, ?_⟩
  unfold anchorOf
  exact dif_pos hne

theorem isLocal_of_mem_tower_last [PerfectField k] (S : WallSideData k K L) (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (hH : TowerHypotheses S T r)
    {R : Subalgebra k K} (hR : R ∈ T.last) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  exact SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_iff_isLocalRing.mpr
    (tower_point_isLocalRing T hH.regular_variety_stages (q := Fin.last T.length) hR)

theorem baseWeightIdeal_eq_of_twist_generators [PerfectField k] (hC : GoodChartOfIsChartAt k) (S : WallSideData k K L) (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor)
    (r : ℕ) (hH : TowerHypotheses S T r) (w : ℕ) {R : Subalgebra k K} (hR : R ∈ T.last) {β₁ β₂ : K}
    (h1 : weightedSections (S.weightIdeal (S.sign * S.bound)) S.bound S.sign w R = _root_.Desingularization.LogRegularModels.spanIn R {β₁})
    (h2 : weightedSections (S.weightIdeal (S.sign * S.bound)) S.bound S.sign (-(S.bound : ℤ)) R = _root_.Desingularization.LogRegularModels.spanIn R {β₂}) :
    baseWeightIdeal S T r w R = _root_.Desingularization.LogRegularModels.spanIn R {β₁ ^ S.bound * β₂ ^ w} ∧ β₁ ^ S.bound * β₂ ^ w ∈ R := by
  have hRl : IsLocalRing R := tower_point_isLocalRing T hH.regular_variety_stages (q := Fin.last T.length) hR
  have hRloc := isLocal_of_mem_tower_last S T r hH hR
  obtain ⟨x, hx, hd⟩ := hH.over_last R hR
  obtain ⟨a, ha⟩ := exists_anchor hC S T r hH hx hR hd
  rw [baseWeightIdeal_eq S T r w hRl hx hd ha]
  have hA := hH.side_ok
  obtain ⟨hsg, -, -, hchart, -⟩ := hA
  have hG : GoodChart (S.chamberIndex x) :=
    hC K L S.fieldMap S.baseSpace S.centerIdeal S.wallSpace x (S.chamberIndex x) hx (hchart x hx).1
  obtain ⟨χ, hχ⟩ := hG.1
  have hN : 0 < S.bound := S.wallSpace.weightBound_pos
  have hcb : ∀ (v : ℤ) (i : Fin a.toric.numCoords),
      0 ≤ a.toric.coordShifted i ((S.bound : ℤ) • a.characterFamily.coefficient v - v • a.toric.weightMap) ∧
        a.toric.coordShifted i ((S.bound : ℤ) • a.characterFamily.coefficient v - v • a.toric.weightMap) < S.bound := by
    intro v i
    have e1 := a.characterFamily.4 v i
    have e2 := a.rationalExponent_lt_one v i
    unfold ToricChartData.coordinateExponent at e1 e2
    rw [a.characterFamily.2 v] at e1 e2
    exact ⟨int_nonneg_of_div_nonneg hN e1, int_lt_of_div_lt_one hN e2⟩
  have hsc : ∀ v : ℤ, _root_.Desingularization.LogRegularModels.spanIn R {(S.chamberIndex x).monomial (WeightedMonomials.shiftedCharacter a.toric χ v)} =
      _root_.Desingularization.LogRegularModels.spanIn R {(S.chamberIndex x).monomial (a.characterFamily.coefficient v)} := fun v =>
    span_character_eq_of_same_weight a.toric hG hN (WeightedMonomials.weight_shiftedCharacter _ χ hχ v) (a.characterFamily.2 v)
      (WeightedMonomials.marked_shiftedCharacter _ χ v) (a.characterFamily.3 v)
      (fun i => CharacterFamily.coordinate_bounds _ hN χ v i) (fun i => hcb v i)
  have hws : ∀ v : ℤ, weightedSections (S.weightIdeal (S.sign * S.bound)) S.bound S.sign v R =
      weightedSections (chartWeightIdeal (S.chamberIndex x) (S.sign * S.bound)) S.bound S.sign v R := by
    intro v
    unfold weightedSections
    rw [WallCharts.wall_ideal_local_toric k K L S hH.side_ok x hx R hRloc hd]
  have h1' : _root_.Desingularization.LogRegularModels.spanIn R {β₁} =
      _root_.Desingularization.LogRegularModels.spanIn R {(S.chamberIndex x).monomial (a.characterFamily.coefficient w)} := by
    rw [← h1, hws, CharacterFamily.twist_ideal_eq_span_monomial a.toric hG hN hsg χ hχ, hsc]
  have h2' : _root_.Desingularization.LogRegularModels.spanIn R {β₂} =
      _root_.Desingularization.LogRegularModels.spanIn R {(S.chamberIndex x).monomial (-a.toric.weightMap)} := by
    rw [← h2, hws, CharacterFamily.twist_ideal_eq_span_monomial a.toric hG hN hsg χ hχ, hsc]
    exact span_monomial_neg_index_eq_kappa a.toric hG hN a.characterFamily a.rationalExponent_lt_one
  have hM : (S.chamberIndex x).monomial ((S.bound : ℤ) • a.characterFamily.coefficient w - (w : ℤ) • a.toric.weightMap) =
      (S.chamberIndex x).monomial (a.characterFamily.coefficient w) ^ S.bound * (S.chamberIndex x).monomial (-a.toric.weightMap) ^ w := by
    rw [sub_eq_add_neg, ← smul_neg, monomial_add, monomial_nsmul, monomial_nsmul]
  have hspan : _root_.Desingularization.LogRegularModels.spanIn R
      {(S.chamberIndex x).monomial ((S.bound : ℤ) • a.characterFamily.coefficient w - (w : ℤ) • a.toric.weightMap)} =
      _root_.Desingularization.LogRegularModels.spanIn R {β₁ ^ S.bound * β₂ ^ w} := by
    rw [hM]
    exact span_singleton_mul_eq (span_singleton_pow_eq h1'.symm _) (span_singleton_pow_eq h2'.symm _)
  refine ⟨hspan, ?_⟩
  have hwt0 : (S.chamberIndex x).weight ((S.bound : ℤ) • a.characterFamily.coefficient w - (w : ℤ) • a.toric.weightMap) = 0 := by
    rw [weight_sub, weight_smul, weight_smul, a.characterFamily.2, a.toric.weightMap_spec]
    ring
  have hmR : (S.chamberIndex x).monomial ((S.bound : ℤ) • a.characterFamily.coefficient w - (w : ℤ) • a.toric.weightMap) ∈ R := by
    rw [monomial_mem_iff a.toric hG hwt0]
    refine ⟨fun i => (hcb w i).1, fun j => ?_⟩
    rw [a.toric.unit_exponent j _ hwt0]
    simp [a.characterFamily.3 w j j.2, a.toric.weightMap_finite j j.2]
  have hmem : β₁ ^ S.bound * β₂ ^ w ∈ _root_.Desingularization.LogRegularModels.spanIn R
      {(S.chamberIndex x).monomial ((S.bound : ℤ) • a.characterFamily.coefficient w - (w : ℤ) • a.toric.weightMap)} := by
    rw [hspan]
    exact mem_span_singleton_of_span_eq rfl
  exact CharacterFamily.span_subset R _ (Set.singleton_subset_iff.mpr hmR) hmem

end WeightIdeal
end Desingularization.WeakFactorization.ToricTowers
