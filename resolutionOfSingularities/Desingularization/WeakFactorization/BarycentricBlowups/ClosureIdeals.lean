import Desingularization.WeakFactorization.BarycentricBlowups.FacesAndComponents
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BarycentricBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k) {K : Type u} [Field K] [Algebra k K]
include F

theorem closureIdeal_at {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V) {η : Subalgebra k K}
    (hηV : η ∈ V) (hη : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) η) {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η)
    (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (_root_.Desingularization.LogRegularModels.pullback X π₀ R)) (hCd : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd) :
    ∃ T : Finset (Fin Cd.r), T.card = (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard ∧
      Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R = _root_.Desingularization.LogRegularModels.spanIn R ((fun i => (Cd.e i : K)) '' (T : Set (Fin Cd.r))) ∧
      ∀ i, i ∈ T ↔ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn η (Cd.e i : K) := by
  have hA : components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η ⊆
      components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R := by
    rintro ξ ⟨hξV, hηξ, hξb⟩
    exact ⟨hξV, hRη.trans hηξ, hξb⟩
  obtain ⟨Z, hZV, hRZ, hZs, hZc, T, hT, hcl, hun⟩ := face_at_point F hG hR Cd hCd _ hA
  have hZη : Z = η :=
    F.local_toric_structure.uniq K X π₀ V hG R hR Z hZV η hηV hRZ hRη hZs hη hZc
  subst hZη
  refine ⟨T, hT, hcl, fun i => ⟨fun hi hu => ?_, fun hnu => ?_⟩⟩
  · have hmem : (Cd.e i : K) ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal Z R := by
      rw [hcl]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    exact (hmem.2 hRZ).2 hu
  · by_contra hi
    exact hnu (hun i hi)

theorem one_mem_closureIdeal_of_not_le {η R : Subalgebra k K} (h : ¬ R ≤ η) : (1 : K) ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R := by
  simp only [Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal, Set.mem_setOf_eq]
  exact ⟨R.one_mem, fun h' => (h h').elim⟩

theorem closureIdeal_isIdeal {V : _root_.Desingularization.LogRegularModels.Model k K} (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V) {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {η : Subalgebra k K} (hηV : η ∈ V)
    (h2 : 2 ≤ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π η).ncard) : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η) := by
  have hne : η ≠ ⊤ := by
    rintro rfl
    have hsub : components V π ⊤ ⊆ ({⊤} : Set (Subalgebra k K)) := by
      rintro ξ ⟨-, hξ, -⟩
      exact top_le_iff.1 hξ
    have hle := Set.ncard_le_ncard hsub (Set.finite_singleton _)
    rw [Set.ncard_singleton] at hle
    omega
  exact (F.coherent_ideals.closure hV hηV hne).1

theorem closure_coordinates {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V)
    (hsnc : ∀ R ∈ V, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X π₀) R) {η : Subalgebra k K} (hηV : η ∈ V) (hη : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) η)
    (h2 : 2 ≤ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard) :
    Desingularization.WeakFactorization.ToroidalFans.CoordinateCenter k V (_root_.Desingularization.LogRegularModels.pullback X π₀) (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η) := by
  refine ⟨closureIdeal_isIdeal F hG.2.2.1 hηV h2, fun R hR => ⟨fun f hf => hf.1, ?_⟩⟩
  by_cases hRη : R ≤ η
  · right
    obtain ⟨Cd, hCd⟩ := hsnc R hR
    obtain ⟨T, hT, hcl, -⟩ := closureIdeal_at F hG hηV hη hR hRη Cd hCd
    exact ⟨Cd, hCd, T, by rw [hT]; exact h2, hcl⟩
  · left
    exact one_mem_closureIdeal_of_not_le F hRη

private theorem mem_span_iff_coe_mem_spanIn {R : Subalgebra k K} (s : Set R) (x : R) :
    x ∈ Ideal.span s ↔ (x : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R (((↑) : R → K) '' s) := by
  have h := Submodule.span_image (R := R) (s := s) (Algebra.linearMap R K)
  have hf : (⇑(Algebra.linearMap R K) : R → K) = ((↑) : R → K) := by
    funext y
    rfl
  rw [hf] at h
  change x ∈ Submodule.span R s ↔ (x : K) ∈ Submodule.span R (((↑) : R → K) '' s)
  rw [h, Submodule.mem_map]
  constructor
  · intro hx
    exact ⟨x, hx, by rw [hf]⟩
  · rintro ⟨y, hy, hyx⟩
    have hyx' : y = x := Subtype.ext (by rw [← hyx, hf])
    exact hyx' ▸ hy

theorem closureIdeal_regular {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V)
    (hsnc : ∀ R ∈ V, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X π₀) R) {η : Subalgebra k K} (hηV : η ∈ V) (hη : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) η)
    (h2 : 2 ≤ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard) :
    Desingularization.WeakFactorization.IsRegularCenter V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η) := by
  classical
  have hV := hG.2.2.1
  refine ⟨closureIdeal_isIdeal F hV hηV h2, fun R hR => ⟨fun f hf => hf.1, ?_⟩⟩
  by_cases hRη : R ≤ η
  swap
  · exact Or.inl (one_mem_closureIdeal_of_not_le F hRη)
  right
  obtain ⟨Cd, hCd⟩ := hsnc R hR
  obtain ⟨T, -, hcl, -⟩ := closureIdeal_at F hG hηV hη hR hRη Cd hCd
  obtain ⟨A, hAc, hRA, -⟩ := F.normal_variety.pt hV hR
  have hPt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := ⟨A, hAc, hRA⟩
  have hpt := F.subalgebra_spectrum.pt hPt
  have : IsLocalRing R := F.subalgebra_spectrum.loc_iff.1 hpt.1
  have : IsNoetherianRing R := hpt.2.2.2.1
  have hEFT : Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R :=
    ⟨A, hAc.1, hAc.2.1, hRA⟩
  obtain ⟨he, hy, -, hmax, -⟩ := F.snc_log_coordinates.mem Cd hEFT hCd
  have hdim :=
    Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.ringKrullDim_eq_latticeRank_add_numFreeParams
      F.dimension_formula Cd hPt
  let z : Fin (Cd.r + Cd.c) → R :=
    Fin.append (fun i => ⟨(Cd.e i : K), (he i).1⟩) (fun l => ⟨Cd.y l, (hy l).1⟩)
  have hz : ((↑) : R → K) '' Set.range z = (Set.range fun i => (Cd.e i : K)) ∪ Set.range Cd.y := by
    ext x
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      induction j using Fin.addCases with
      | left i => exact Or.inl ⟨i, by simp [z]⟩
      | right l => exact Or.inr ⟨l, by simp [z]⟩
    · rintro (⟨i, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨z (Fin.castAdd Cd.c i), ⟨_, rfl⟩, by simp [z]⟩
      · exact ⟨z (Fin.natAdd Cd.r l), ⟨_, rfl⟩, by simp [z]⟩
  have hspan : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R := by
    ext x
    rw [mem_span_iff_coe_mem_spanIn F, hz, ← hmax, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      ← F.subalgebra_spectrum.isU_iff x]
    exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  let S : Finset (Fin (Cd.r + Cd.c)) := T.image (Fin.castAdd Cd.c)
  have hS : ((↑) : R → K) '' (z '' (S : Set (Fin (Cd.r + Cd.c)))) =
      (fun i => (Cd.e i : K)) '' (T : Set (Fin Cd.r)) := by
    rw [Finset.coe_image, Set.image_image, Set.image_image]
    congr 1
    funext i
    simp [z]
  have hideal : Desingularization.WeakFactorization.idealAt R (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η) =
      Ideal.span (z '' (S : Set (Fin (Cd.r + Cd.c)))) := by
    have hset : {x : R | (x : K) ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R} = (Ideal.span (z '' (S : Set (Fin (Cd.r + Cd.c)))) : Set R) := by
      ext x
      rw [Set.mem_setOf_eq, SetLike.mem_coe, mem_span_iff_coe_mem_spanIn F, hS, hcl]
    unfold Desingularization.WeakFactorization.idealAt
    rw [hset, Ideal.span_eq]
  have hreg :=
    Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.isRegularLocalRing_quotient_span_subset
      hspan hdim S
  rw [hideal]
  exact ⟨(Ideal.Quotient.isDomain_iff_prime _).1
    (Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _), hreg⟩

end
end Desingularization.WeakFactorization.BarycentricBlowups
