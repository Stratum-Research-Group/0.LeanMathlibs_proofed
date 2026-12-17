import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ExponentTransform
import Desingularization.WeakFactorization.LogChartChanges.PermissibleBlowupSnc
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem card_hull_indices {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) :
    Fintype.card {j : Fin P.coefficient' // _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) = monomialHull π II R} = Nat.card (hullIndices P) := by
  rw [← Nat.card_eq_fintype_card]
  rfl

theorem rhoGe_iff_card_active {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {n : ℕ} :
    OrderAtLeast π II R n ↔ ∀ P : LogMonomialPresentation π II R, n ≤ Nat.card (hullIndices P) := by
  unfold OrderAtLeast
  exact forall_congr' fun P => by rw [card_hull_indices]

theorem card_active_le_of_map {π II π' II' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R' : Subalgebra k K} (P : LogMonomialPresentation π II R) (P' : LogMonomialPresentation π' II' R')
    (ι : Fin P'.coefficient' ≃ Fin P.coefficient') (h : ∀ j, j ∈ hullIndices P → ι.symm j ∈ hullIndices P') :
    Nat.card (hullIndices P) ≤ Nat.card (hullIndices P') := by
  exact Nat.card_le_card_of_injective
    (fun x : hullIndices P => (⟨ι.symm x.1, h x.1 x.2⟩ : hullIndices P'))
    (fun a b hab => Subtype.ext (ι.symm.injective (congrArg Subtype.val hab)))

theorem active_iff_of_map {π II π' II' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R' : Subalgebra k K} (P : LogMonomialPresentation π II R) (P' : LogMonomialPresentation π' II' R')
    (ι : Fin P'.coefficient' ≃ Fin P.coefficient') (h : ∀ j, j ∈ hullIndices P → ι.symm j ∈ hullIndices P')
    (hc : Nat.card (hullIndices P') ≤ Nat.card (hullIndices P)) (m : Fin P'.coefficient') : m ∈ hullIndices P' ↔ ι m ∈ hullIndices P := by
  constructor
  · intro hm
    let f : hullIndices P → hullIndices P' := fun x => ⟨ι.symm x.1, h x.1 x.2⟩
    have hf : Function.Injective f :=
      fun a b hab => Subtype.ext (ι.symm.injective (congrArg Subtype.val hab))
    obtain ⟨x, hx⟩ := (hf.bijective_of_nat_card_le hc).2 ⟨m, hm⟩
    have hxm : ι.symm x.1 = m := congrArg Subtype.val hx
    rw [← hxm, Equiv.apply_symm_apply]
    exact x.2
  · intro hm
    simpa using h (ι m) hm

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

theorem allExponents_transform {π II π' II' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R' : Subalgebra k K} (P : LogMonomialPresentation π II R) (P' : LogMonomialPresentation π' II' R')
    (ι : Fin P'.coefficient' ≃ Fin P.coefficient') (hn0 : P'.initialSize = exponentTransform P.coordinates P'.coordinates P.initialSize)
    (hn : ∀ m, P'.size m = exponentTransform P.coordinates P'.coordinates (P.size (ι m))) :
    P'.initialSize ∪ ⋃ m, P'.size m = exponentTransform P.coordinates P'.coordinates (P.initialSize ∪ ⋃ j, P.size j) := by
  rw [exponentTransform_union, exponentTransform_iUnion, hn0]
  congr 1
  simp_rw [hn]
  exact ι.surjective.iUnion_comp (fun j => exponentTransform P.coordinates P'.coordinates (P.size j))

private theorem spanIn_spanIn_of_le_aux {R R' : Subalgebra k K} (hle : R ≤ R') (S : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.spanIn R' S := by
  have h1 : (Submodule.span R S : Set K) ⊆ Submodule.span R' S := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span R' S)
      (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun r y _ hy => ?_) hx
    have : (r • y : K) = ((⟨(r : K), hle r.2⟩ : R') • y) := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hy
  show ((Submodule.span R' (Submodule.span R S : Set K) : Submodule R' K) : Set K) = Submodule.span R' S
  congr 1
  exact le_antisymm (Submodule.span_le.mpr h1) (Submodule.span_mono Submodule.subset_span)

private theorem exists_valuation_dominates_aux {R' : Subalgebra k K}
    (hR' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') :
    ∃ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ _root_.Desingularization.LogRegularModels.Dominates O R' := by
  haveI : IsLocalRing R'.toSubring := by
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro a
    rcases hR' a.1 a.2 with h | h
    · left
      obtain ⟨-, h0, hinv⟩ := h
      exact IsUnit.of_mul_eq_one (a := a) ⟨a.1⁻¹, hinv⟩ (Subtype.ext (mul_inv_cancel₀ h0))
    · right
      obtain ⟨-, h0, hinv⟩ := h
      exact IsUnit.of_mul_eq_one (a := 1 - a) ⟨(1 - a.1)⁻¹, hinv⟩ (Subtype.ext (by
        show (1 - a.1) * (1 - a.1)⁻¹ = 1
        exact mul_inv_cancel₀ h0))
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.mk R'.toSubring)
  rw [LocalSubring.le_def] at hB
  obtain ⟨hle, hloc⟩ := hB
  refine ⟨{ B.toSubring with algebraMap_mem' := fun c => hle (R'.algebraMap_mem c) },
    fun x => B.mem_or_inv_mem x, fun x hx => hle hx, ?_⟩
  rintro f ⟨hf, hnu⟩
  refine ⟨hle hf, fun hu => hnu ?_⟩
  obtain ⟨-, h0, hinv⟩ := hu
  have hunit : IsUnit (Subring.inclusion hle (⟨f, hf⟩ : R'.toSubring)) :=
    IsUnit.of_mul_eq_one (a := Subring.inclusion hle (⟨f, hf⟩ : R'.toSubring)) ⟨f⁻¹, hinv⟩ (Subtype.ext (mul_inv_cancel₀ h0))
  have hu' : IsUnit (⟨f, hf⟩ : R'.toSubring) := IsUnit.of_map _ _ hunit
  obtain ⟨v, hv⟩ := hu'.exists_right_inv
  have hfv : f * v.1 = 1 := congrArg Subtype.val hv
  refine ⟨hf, h0, ?_⟩
  rw [inv_eq_of_mul_eq_one_right hfv]
  exact v.2

theorem transform_over_center {X : _root_.Desingularization.LogRegularModels.Model k K} {π C II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hC : IsPermissibleCenter X π C)
    {R R' : Subalgebra k K} (hR : R ∈ X) (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C) (hd : _root_.Desingularization.LogRegularModels.Dominates R' R)
    (P : LogMonomialPresentation π II R) (P' : LogMonomialPresentation (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R') (ι : Fin P'.coefficient' ≃ Fin P.coefficient')
    (htot : ∀ a, ∃ b, ExponentTransformRel P.coordinates P'.coordinates a b) (hn0 : P'.initialSize = exponentTransform P.coordinates P'.coordinates P.initialSize)
    (hn : ∀ m, P'.size m = exponentTransform P.coordinates P'.coordinates (P.size (ι m))) :
    monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' = _root_.Desingularization.LogRegularModels.spanIn R' (monomialHull π II R) ∧
    _root_.Desingularization.LogRegularModels.pullback X II R' = _root_.Desingularization.LogRegularModels.spanIn R' (II R) ∧
    (∀ j, j ∈ hullIndices P → ι.symm j ∈ hullIndices P') := by
  have hv : _root_.Desingularization.LogRegularModels.IsNormalVariety X := by
    obtain ⟨hv, -, -, -⟩ := hX
    exact hv
  have hloc := (Desingularization.WeakFactorization.MonomialTowers.TowerComposition.isLocal_and_dominates_of_mem_normalizedBlowup hR').1
  have hle : R ≤ R' := hd.1
  obtain ⟨hS', -⟩ := Desingularization.WeakFactorization.LogChartChanges.snc_normalizedBlowup_of_permissible k K X π C hX hC
  have hM := Desingularization.WeakFactorization.MonomialTowers.TowerComposition.monomialHull_eq_span_presentation (k := k)
  have e1 := hM K X π II R P hX hR
  have e2 := hM K _ _ _ R' P' hS' hR'
  have ha : monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' = _root_.Desingularization.LogRegularModels.spanIn R' (monomialHull π II R) := by
    rw [e2, e1, spanIn_spanIn_of_le_aux hle, allExponents_transform P P' ι hn0 hn,
      spanIn_exponentTransform _ _ htot]
  refine ⟨ha, ?_, ?_⟩
  · show _root_.Desingularization.LogRegularModels.spanIn R' _ = _
    congr 1
    ext f
    constructor
    · rintro ⟨R₁, h1, d1, hf⟩
      obtain ⟨O, hO, dO⟩ := exists_valuation_dominates_aux hloc
      have hR₁ : R₁ = R := hv.2 R₁ h1 R hR O hO ⟨d1.1.trans dO.1, d1.2.trans dO.2⟩ ⟨hd.1.trans dO.1, hd.2.trans dO.2⟩
      rw [hR₁] at hf
      exact hf
    · intro hf
      exact ⟨R, hR, hd, hf⟩
  · intro j hj
    change _root_.Desingularization.LogRegularModels.spanIn R' (monomial P'.coordinates '' P'.size (ι.symm j)) = _
    change _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) = monomialHull π II R at hj
    rw [hn, Equiv.apply_symm_apply, spanIn_exponentTransform _ _ htot, ha, ← hj, spanIn_spanIn_of_le_aux hle]

theorem residualExponents_transform {π II π' II' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R' : Subalgebra k K} (P : LogMonomialPresentation π II R) (P' : LogMonomialPresentation π' II' R')
    (ι : Fin P'.coefficient' ≃ Fin P.coefficient') (hn0 : P'.initialSize = exponentTransform P.coordinates P'.coordinates P.initialSize)
    (hn : ∀ m, P'.size m = exponentTransform P.coordinates P'.coordinates (P.size (ι m))) (hA : ∀ m, m ∈ hullIndices P' ↔ ι m ∈ hullIndices P) :
    residualExponents P' = exponentTransform P.coordinates P'.coordinates (residualExponents P) := by
  unfold residualExponents
  rw [exponentTransform_union, exponentTransform_iUnion, hn0]
  simp_rw [exponentTransform_iUnion]
  congr 1
  ext b
  simp only [Set.mem_iUnion, hn, hA]
  constructor
  · rintro ⟨m, hm, hb⟩
    exact ⟨ι m, hm, hb⟩
  · rintro ⟨j, hj, hb⟩
    exact ⟨ι.symm j, by simpa using hj, by simpa using hb⟩

end

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
