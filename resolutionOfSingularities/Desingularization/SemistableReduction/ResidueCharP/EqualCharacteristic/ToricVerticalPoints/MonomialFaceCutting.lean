import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.MonomialUnitDivision
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.OrderAlongComponents
open scoped BigOperators
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.ComponentOrder
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata Desingularization.SemistableReduction.LevelIdeals
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem le_component_of_isUnitIn_terms (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hVr : VarietyProperties vk) (hTermMemMonomialsNonUnit : LogCharts.TermMemMonomialsAndNonUnitIff vk) (hFP : FaceRadicalPrime vk)
    {K : Type u} [Field K] [Algebra k K] {X V : ModelSpace vk K} {π₀ : IdealSheaf vk K} (h : IsGoodAtVerticalPoints X π₀ V)
    {R R' : Subalgebra vk.integer K} (hR : R ∈ V) (hR' : R' ∈ V) (hle : R ≤ R') (C : LogCoordinates R (pullback X π₀ R))
    {ξ : Subalgebra vk.integer K} (hξ : ξ ∈ componentsThrough V (pullback X π₀) R)
    (hup : ∀ b ∈ C.monoid, b.1 ≠ 0 → IsUnitIn R' (monomialTerm C.e b) → IsUnitIn ξ (monomialTerm C.e b)) : R' ≤ ξ := by
  obtain ⟨hξV, hRξ, hc⟩ := hξ
  have hV := h.2.2.1
  have hπ := isCoherentIdealSheaf_pullback hI hVr h
  have hpt := isPoint_of_mem_of_isSeparatedVariety hVr hV hR
  have hπR : pullback X π₀ R ⊆ R := (hI.at_pt (isOpenSubspace_self hVr hV) hπ hR).1
  have hMQ' := fun a (ha : a ∈ C.monoid) (h0 : a.1 ≠ 0) => hTermMemMonomialsNonUnit K (pullback X π₀) R hpt hπR C a ha h0
  have hmemR : ∀ a ∈ C.monoid, a.1 ≠ 0 → monomialTerm C.e a ∈ R := fun a ha h0 => (hMQ' a ha h0).1.1
  have hpξ := isPoint_of_mem_of_isSeparatedVariety hVr hV hξV
  let F : Set (k × (Fin C.r → ℤ)) := {b | b ∈ C.monoid ∧ b.1 ≠ 0 ∧ IsUnitIn ξ (monomialTerm C.e b)}
  have hFQ : F ⊆ C.monoid := fun b hb => hb.1
  have h1 : ((1 : k), (0 : Fin C.r → ℤ)) ∈ F :=
    ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, one_ne_zero, by rw [LogCharts.LogChartsNearGoodPoints.monomialTerm_const, map_one]; exact isUnitIn_one ξ⟩
  have hmul : ∀ a ∈ F, ∀ b ∈ F, (a.1 * b.1, a.2 + b.2) ∈ F := fun a ha b hb =>
    ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [LogCharts.LogChartsNearGoodPoints.monomialTerm_mul]; exact isUnitIn_mul ha.2.2 hb.2.2⟩
  have hface : ∀ a ∈ C.monoid, ∀ b ∈ C.monoid, (a.1 * b.1, a.2 + b.2) ∈ F → a ∈ F := fun a ha b hb hab =>
    ⟨ha, left_ne_zero_of_mul hab.2.1, isUnitIn_left_of_isUnitIn_mul (hRξ (hmemR a ha (left_ne_zero_of_mul hab.2.1)))
      (hRξ (hmemR b hb (right_ne_zero_of_mul hab.2.1))) (by rw [← LogCharts.LogChartsNearGoodPoints.monomialTerm_mul]; exact hab.2.2)⟩
  obtain ⟨η, hηR, hη⟩ := hFP K (pullback X π₀) R hpt C F hFQ h1 hmul hface
  have hξR : ξ ∈ spec R := (hVr.gen hV hR).2 ⟨hξV, hRξ⟩
  have hR'R : R' ∈ spec R := (hVr.gen hV hR).2 ⟨hR', hle⟩
  have hξη : ξ ≤ η := (hη ξ hξR).1 (fun b hb hb0 hbF hu => hbF ⟨hb, hb0, hu⟩)
  have hR'η : R' ≤ η := (hη R' hR'R).1 (fun b hb hb0 hbF hu => hbF ⟨hb, hb0, hup b hb hb0 hu⟩)
  obtain ⟨g, hg⟩ := exists_isMonomialGenerator_of_isBoundaryComponent hc
  have hlocξ := (hB.pt hpξ).1
  have hηξ : η ∈ spec ξ := hB.mid hηR hRξ hξη
  obtain ⟨ϖ, hϖ0, hϖlt, hrad⟩ := C.bdry
  have ha₀Q : (ϖ, (0 : Fin C.r → ℤ)) ∈ C.monoid := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hϖlt.le
  have hm0R : monomialTerm C.e (ϖ, (0 : Fin C.r → ℤ)) ∈ radical R (pullback X π₀ R) := by
    rw [hrad, LogCharts.LogChartsNearGoodPoints.monomialTerm_const]
    have := hmemR _ ha₀Q hϖ0
    rw [LogCharts.LogChartsNearGoodPoints.monomialTerm_const] at this
    exact subset_radical (Set.singleton_subset_iff.2 this) (Set.mem_singleton _)
  obtain ⟨_, N, hN⟩ := hm0R
  have hNξ : monomialTerm C.e (ϖ, (0 : Fin C.r → ℤ)) ^ N ∈ nonunitsIn ξ := by
    apply subset_nonunitsIn_of_isBoundaryComponent hc
    rw [hI.gen hV hπ hR hξV hRξ]; exact span_subset_of_le hRξ _ hN
  have ha₀F : (ϖ, (0 : Fin C.r → ℤ)) ∉ F := fun hF => hNξ.2 (isUnitIn_pow hF.2.2 N)
  have hηa₀ : ¬ IsUnitIn η (monomialTerm C.e (ϖ, (0 : Fin C.r → ℤ))) := (hη η hηR).2 le_rfl _ ha₀Q hϖ0 ha₀F
  have hgη : ¬ IsUnitIn η g := fun hgu =>
    hηa₀ (isUnitIn_of_isMonomialGenerator hg (mem_monomials_of_le hI hV hπ hR hξV hRξ (hMQ' _ ha₀Q hϖ0).1) hξη hgu)
  have := eq_of_mem_spec_of_not_isUnitIn_generator hB hlocξ hc hg hηξ hgη
  rw [← this]; exact hR'η

theorem exists_monomial_isUnitIn_and_le_iff_ord_eq_zero (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hVr : VarietyProperties vk) (hK : KrullDomainProperty vk) (hGC : LogCharts.LogChartNearGoodPoint vk) (hCG : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.LogChartGoodAtVerticalPoints vk)
    (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk) (hTermMemMonomialsNonUnit : LogCharts.TermMemMonomialsAndNonUnitIff vk) (hFP : FaceRadicalPrime vk) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodAtVerticalPoints X π₀ V →
    ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' →
      (∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' m ∧ ∀ ξ ∈ componentsThrough V (pullback X π₀) R, (R' ≤ ξ ↔ ord (pullback X π₀) ξ m = 0)) ∧
      ∀ m' ∈ monomials (pullback X π₀) R', ∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' (m' / m) := by
  intro K _ _ X π₀ V h R hR R' hR' hle
  refine ⟨?_, fun m' hm' => Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.ComponentOrder.exists_monomial_isUnitIn_div_of_le hB hI hVr hGC hCG hMonomialEqUnitMulTerm hTermMemMonomialsNonUnit h hR hR' hle hm'⟩
  classical
  have hV := h.2.2.1
  have hπ := isCoherentIdealSheaf_pullback hI hVr h
  have hpt := isPoint_of_mem_of_isSeparatedVariety hVr hV hR
  have hπR : pullback X π₀ R ⊆ R := (hI.at_pt (isOpenSubspace_self hVr hV) hπ hR).1
  by_cases hv : IsVertical R
  swap
  · refine ⟨1, one_mem_monomials hπR, isUnitIn_one R', ?_⟩
    rw [componentsThrough_eq_empty_of_not_isVertical h hv]; intro ξ hξ; exact absurd hξ (Set.notMem_empty ξ)
  obtain ⟨C⟩ := h.2.2.2.2.1 R hR hv
  have hMQ' := fun a (ha : a ∈ C.monoid) (h0 : a.1 ≠ 0) => hTermMemMonomialsNonUnit K (pullback X π₀) R hpt hπR C a ha h0
  have hfin := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.ComponentOrder.componentsThrough_finite hB hI hVr hK K X π₀ V h R hR
  have hch : ∀ ξ : Subalgebra vk.integer K, ∃ b : k × (Fin C.r → ℤ), ξ ∈ componentsThrough V (pullback X π₀) R → ¬ R' ≤ ξ →
      b ∈ C.monoid ∧ b.1 ≠ 0 ∧ IsUnitIn R' (monomialTerm C.e b) ∧ ¬ IsUnitIn ξ (monomialTerm C.e b) := by
    intro ξ
    by_cases hξ : ξ ∈ componentsThrough V (pullback X π₀) R ∧ ¬ R' ≤ ξ
    · by_contra hcon
      push_neg at hcon
      refine hξ.2 (Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.ComponentOrder.le_component_of_isUnitIn_terms hB hI hVr hTermMemMonomialsNonUnit hFP h hR hR' hle C hξ.1 fun b hb hb0 hu => ?_)
      exact (hcon b).2.2 hb hb0 hu
    · exact ⟨(1, 0), fun h1 h2 => absurd ⟨h1, h2⟩ hξ⟩
  choose b hb using hch
  set T := hfin.toFinset.filter (fun ξ => ¬ R' ≤ ξ) with hT
  have hTm : ∀ ξ ∈ T, ξ ∈ componentsThrough V (pullback X π₀) R ∧ ¬ R' ≤ ξ := fun ξ hξ =>
    ⟨hfin.mem_toFinset.1 (Finset.mem_filter.1 hξ).1, (Finset.mem_filter.1 hξ).2⟩
  have hbT := fun ξ (hξ : ξ ∈ T) => hb ξ (hTm ξ hξ).1 (hTm ξ hξ).2
  have hmM : ∏ ξ ∈ T, monomialTerm C.e (b ξ) ∈ monomials (pullback X π₀) R :=
    prod_mem_monomials hπR T _ fun ξ hξ => (hMQ' _ (hbT ξ hξ).1 (hbT ξ hξ).2.1).1
  have hmu : IsUnitIn R' (∏ ξ ∈ T, monomialTerm C.e (b ξ)) := isUnitIn_prod _ _ fun ξ hξ => (hbT ξ hξ).2.2.1
  refine ⟨_, hmM, hmu, ?_⟩
  intro ξ hξc
  obtain ⟨hξV, hRξ, hc⟩ := id hξc
  have hpξ := isPoint_of_mem_of_isSeparatedVariety hVr hV hξV
  have hmξ := mem_monomials_of_le hI hV hπ hR hξV hRξ hmM
  rw [((ord_monomial_mul_div_nonneg_and_unit_mul K _ ξ hpξ hc).1 _ hmξ _ hmξ).2.2.2]
  refine ⟨fun hR'ξ => isUnitIn_of_le hR'ξ hmu, fun hu => ?_⟩
  by_contra hn
  have hξT : ξ ∈ T := Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hξc, hn⟩
  rw [← Finset.mul_prod_erase T _ hξT] at hu
  exact (hbT ξ hξT).2.2.2 (isUnitIn_left_of_isUnitIn_mul (hRξ (hMQ' _ (hbT ξ hξT).1 (hbT ξ hξT).2.1).1.1)
    (prod_mem fun i hi => hRξ (hMQ' _ (hbT i (Finset.mem_of_mem_erase hi)).1 (hbT i (Finset.mem_of_mem_erase hi)).2.1).1.1) hu)
end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.ComponentOrder

namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata Desingularization.SemistableReduction.LevelIdeals
universe v
variable {k : Type v} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem finite_componentsThrough (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hVr : VarietyProperties vk) (hK : KrullDomainProperty vk) :
    ∀ (K : Type v) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodAtVerticalPoints X π₀ V →
    ∀ R ∈ V, (componentsThrough V (pullback X π₀) R).Finite :=
  ComponentOrder.componentsThrough_finite hB hI hVr hK

theorem div_mem_iff_forall_ord_le (hB : SpecLocalizationProperties vk) (hd : IsDiscretelyValued vk) (hI : IdealSheafProperties vk) (hVr : VarietyProperties vk) (hK : KrullDomainProperty vk) :
    ∀ (K : Type v) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodAtVerticalPoints X π₀ V →
    ∀ R ∈ V, ∀ m ∈ monomials (pullback X π₀) R, ∀ m' ∈ monomials (pullback X π₀) R,
      (m' / m ∈ R ↔ ∀ ξ ∈ componentsThrough V (pullback X π₀) R, ord (pullback X π₀) ξ m ≤ ord (pullback X π₀) ξ m') :=
  ComponentOrder.div_mem_iff_ord_le hB hd hI hVr hK

theorem exists_monomial_cutting_face_of_le (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hVr : VarietyProperties vk) (hK : KrullDomainProperty vk) (hGC : LogCharts.LogChartNearGoodPoint vk)
    (hCG : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.LogChartGoodAtVerticalPoints vk) (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk) (hTermMemMonomialsNonUnit : LogCharts.TermMemMonomialsAndNonUnitIff vk) (hFP : FaceRadicalPrime vk) :
    ∀ (K : Type v) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodAtVerticalPoints X π₀ V →
    ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' →
      (∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' m ∧ ∀ ξ ∈ componentsThrough V (pullback X π₀) R, (R' ≤ ξ ↔ ord (pullback X π₀) ξ m = 0)) ∧
      ∀ m' ∈ monomials (pullback X π₀) R', ∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' (m' / m) :=
  ComponentOrder.exists_monomial_isUnitIn_and_le_iff_ord_eq_zero hB hI hVr hK hGC hCG hMonomialEqUnitMulTerm hTermMemMonomialsNonUnit hFP

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata
