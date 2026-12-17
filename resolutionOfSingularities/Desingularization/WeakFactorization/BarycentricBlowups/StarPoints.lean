import Desingularization.WeakFactorization.BarycentricBlowups.StarIdeals
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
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

theorem starSubdivisionDictionary (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.StarSubdivisionCharts k := by
  exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ToricProperties.starSubdivisionCharts k
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.existsLogChartNearPoint k)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.noFreeParametersOnStratum k)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.radicalOfFaceComplementIsPrime k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.unitMonomialExponentMemUnitFaceGroup k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffMonoidFree k)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logBlowupPointReparametrization k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.logChartSaturatedExtension k)

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k) {K : Type u} [Field K] [Algebra k K]
include F

theorem star_points {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V)
    (hsnc : ∀ R ∈ V, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X π₀) R) {η : Subalgebra k K} (hηV : η ∈ V) (hη : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) η)
    (h2 : 2 ≤ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) ∧ ∀ R ∈ V, R ≤ η → ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η), _root_.Desingularization.LogRegularModels.Dominates R' R →
      ∃ ρ ∈ V, R ≤ ρ ∧ R' ≤ ρ ∧ ¬ ρ ≤ η ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ ∧
        ¬ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η ⊆ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ) ∧
        ∃ (ξ' : Subalgebra k K) (c : ℕ), 0 < c ∧ ξ' ∉ V ∧
          Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (_root_.Desingularization.LogRegularModels.pullback X π₀) R' = insert ξ' (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ) ∧
          ∀ m ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) R, (c : ℚ) * (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ' m : ℚ) =
            Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.weightedOrderSum V (_root_.Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) m := by
  classical
  have hV := hG.2.2.1
  have hfin : (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).Finite :=
    Set.finite_of_ncard_pos (by omega)
  have hw : ∀ m ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) η,
      ∃ z : ℤ, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.weightedOrderSum V
        (_root_.Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) m = z := by
    intro m _
    have : Finite (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η) := hfin.to_subtype
    let _ := Fintype.ofFinite (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η)
    refine ⟨∑ ξ : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ.1 m, ?_⟩
    simp only [Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.weightedOrderSum, one_mul,
      finsum_eq_sum_of_fintype, Int.cast_sum]
  obtain ⟨N₀, hN₀, hN⟩ := starSubdivisionDictionary k K X π₀ V hG η hηV hη (fun _ => 1) (fun _ => one_pos) hw h2
  obtain ⟨hcoh, hmon, hloc⟩ := hN N₀ hN₀ dvd_rfl
  have heq : _root_.Desingularization.LogRegularModels.normalizedBlowup V
        (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.starIdeal V (_root_.Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) N₀)
      = _root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η) := by
    rw [normalizedBlowup_congr (fun R hR => starIdeal_eq F hG hsnc hηV hη N₀ hR)]
    exact Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties.normalizedBlowup_powIdeal F.1 F.2 F.3
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) hV
      (closureIdeal_isIdeal F hV hηV h2) hN₀
  have hgood := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.isGoodModelOver_normalizedBlowup k F.1 F.2 F.3
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logBlowupPointReparametrization k)
    K X π₀ V _ hG hcoh hmon
  rw [heq] at hgood
  refine ⟨hgood, ?_⟩
  intro R hR hRη R' hR' hD
  rw [← heq] at hR'
  obtain ⟨-, -, ρ, hρV, hRρ, hR'ρ, hρη, hρs, hnot, ξ', c, hc, hξ', hcomp, hord⟩ := hloc R hR hRη R' hR' hD
  rw [heq] at hcomp
  exact ⟨ρ, hρV, hRρ, hR'ρ, hρη, hρs, hnot, ξ', c, hc, hξ', hcomp, hord⟩

theorem normalizedBlowup_point_cases {V : _root_.Desingularization.LogRegularModels.Model k K} (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V) {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {η : Subalgebra k K} (hηV : η ∈ V)
    (h2 : 2 ≤ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π η).ncard) {R' : Subalgebra k K} (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) :
    (R' ∈ V ∧ ¬ R' ≤ η) ∨ ∃ R ∈ V, R ≤ η ∧ _root_.Desingularization.LogRegularModels.Dominates R' R := by
  classical
  obtain ⟨R, hRV, hD⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.exists_dominated_of_mem_normalizedBlowup hR'
  by_cases hRη : R ≤ η
  · exact Or.inr ⟨R, hRV, hRη, hD⟩
  · have h1 := one_mem_closureIdeal_of_not_le F hRη
    have hEq := eq_of_dominates_of_one_mem F
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) hV
      (closureIdeal_isIdeal F hV hηV h2) hR' hRV hD h1
    subst hEq
    exact Or.inl ⟨hRV, hRη⟩

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k) {K : Type u} [Field K] [Algebra k K]
include F

theorem weightedSum_coordinate {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V) {η : Subalgebra k K}
    (hηV : η ∈ V) {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η) (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (_root_.Desingularization.LogRegularModels.pullback X π₀ R))
    (hCd : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd) (T : Finset (Fin Cd.r)) (hTc : T.card = (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard)
    (hT : ∀ i, i ∈ T ↔ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn η (Cd.e i : K)) (i : Fin Cd.r) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.weightedOrderSum V (_root_.Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) (Cd.e i : K) = if i ∈ T then 1 else 0 := by
  classical
  have hunit : _root_.Desingularization.LogRegularModels.IsUnitIn R
      ((Cd.e i : K) / ∏ j, (Cd.e j : K) ^ (if j = i then 1 else 0)) := by
    have hprod : (∏ j, (Cd.e j : K) ^ (if j = i then 1 else 0)) = (Cd.e i : K) := by
      simp [pow_ite]
    rw [hprod, div_self (Units.ne_zero _)]
    exact ⟨one_mem _, one_ne_zero, by simp [one_mem R]⟩
  rw [weightedSum_at F hG hηV hR hRη Cd hCd T hTc hT (fun j => if j = i then 1 else 0) hunit]
  simp

theorem snc_after_blowup {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V)
    (hsnc : ∀ R ∈ V, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X π₀) R) {η : Subalgebra k K} (hηV : η ∈ V) (hη : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) η)
    (h2 : 2 ≤ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard) {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η)
    {R' : Subalgebra k K} (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X π₀) R' := by
  classical
  obtain ⟨hG', hloc⟩ := star_points F hG hsnc hηV hη h2
  obtain ⟨ρ, hρV, hRρ, hR'ρ, hρη, hρs, hnot, ξ', c, hc, hξ'V, hcomp, hord⟩ := hloc R hR hRη R' hR' hd
  set π := _root_.Desingularization.LogRegularModels.pullback X π₀ with hπ
  set V' := _root_.Desingularization.LogRegularModels.normalizedBlowup V
    (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η) with hV'
  have hlat : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.monomialLattice V π R = ⊤ :=
    (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.LocalToricStructure.snc F.5 K X π₀ V hG R hR).mp (hsnc R hR)
  refine (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.LocalToricStructure.snc F.5 K X π₀ V' hG' R' hR').mpr ?_
  have hR'loc := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.isLocalSubalgebra_of_mem_normalizedBlowup F.1 hR'
  have hmono : ∀ {m : K}, m ∈ _root_.Desingularization.LogRegularModels.monomials π R →
      m ∈ _root_.Desingularization.LogRegularModels.monomials π R' := fun hm =>
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.mem_mono_of_dominates F.1 F.3 hG hR hR'loc hd hm
  have hfin : (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π η).Finite :=
    Set.finite_of_ncard_pos (by omega)
  have : Finite (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π η) := hfin.to_subtype
  let _ := Fintype.ofFinite (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π η)
  have hordZ : ∀ m ∈ _root_.Desingularization.LogRegularModels.monomials π R,
      (c : ℤ) * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ' m =
        ∑ ξ : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π η,
          Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ.1 m := by
    intro m hm
    have h := hord m hm
    simp only [Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.weightedOrderSum, one_mul,
      finsum_eq_sum_of_fintype] at h
    exact_mod_cast h
  obtain ⟨ξ₀, hξ₀A, hξ₀B⟩ := Set.not_subset.mp hnot
  have hAR : ∀ ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π η,
      ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π R :=
    fun ξ h => ⟨h.1, hRη.trans h.2.1, h.2.2⟩
  have hBR : ∀ ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π ρ,
      ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π R :=
    fun ξ h => ⟨h.1, hRρ.trans h.2.1, h.2.2⟩
  have hξ'mem : ξ' ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V' π R' := by
    rw [hcomp]; exact Set.mem_insert _ _
  have hBR' : ∀ ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π ρ,
      ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V' π R' := by
    intro ξ h; rw [hcomp]; exact Set.mem_insert_of_mem _ h
  rw [eq_top_iff]
  intro l' _
  let f : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π R → ℤ := fun ξ =>
    if h : ξ.1 ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π ρ then l' ⟨ξ.1, hBR' _ h⟩ else 0
  let g : ℤ := c * l' ⟨ξ', hξ'mem⟩ -
    ∑ ξ : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π η, f ⟨ξ.1, hAR _ ξ.2⟩
  let l : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π R → ℤ := fun ξ =>
    f ξ + if ξ.1 = ξ₀ then g else 0
  obtain ⟨m₁, hm₁, m₂, hm₂, hl⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.exists_mono_ord_sub_of_mem_monomialLattice
      F.3 F.5 hG hR l (by rw [hlat]; exact AddSubgroup.mem_top l)
  have hsumg : (∑ ξ : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π η,
      (if ξ.1 = ξ₀ then g else 0)) = g := by
    rw [Finset.sum_eq_single ⟨ξ₀, hξ₀A⟩]
    · simp
    · intro b _ hb
      have : b.1 ≠ ξ₀ := fun h => hb (Subtype.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hξ'val : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ' m₁ -
      Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ' m₂ = l' ⟨ξ', hξ'mem⟩ := by
    have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
    apply mul_left_cancel₀ hc0
    rw [mul_sub, hordZ m₁ hm₁, hordZ m₂ hm₂, ← Finset.sum_sub_distrib]
    have hterm : ∀ ξ : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π η,
        Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ.1 m₁ -
          Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ.1 m₂ =
        f ⟨ξ.1, hAR _ ξ.2⟩ + (if ξ.1 = ξ₀ then g else 0) := by
      intro ξ
      exact (hl ⟨ξ.1, hAR _ ξ.2⟩).symm
    rw [Finset.sum_congr rfl (fun ξ _ => hterm ξ), Finset.sum_add_distrib, hsumg]
    simp only [g]
    ring
  have key : l' = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.tropicalization V' π R' m₁ -
      Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.tropicalization V' π R' m₂ := by
    funext ⟨ξv, hξv⟩
    simp only [Pi.sub_apply, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.tropicalization]
    have hξv' := hξv
    rw [hcomp] at hξv'
    rcases hξv' with hξe | hξB
    · subst hξe
      exact hξ'val.symm
    · have hne : ξv ≠ ξ₀ := fun h => hξ₀B (h ▸ hξB)
      have h := hl ⟨ξv, hBR _ hξB⟩
      simp only [l, f, hξB, dif_pos, hne, if_false, add_zero] at h
      exact h
  rw [key]
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.monomialLattice]
  exact sub_mem (AddSubgroup.subset_closure ⟨m₁, hmono hm₁, rfl⟩) (AddSubgroup.subset_closure ⟨m₂, hmono hm₂, rfl⟩)

end
end Desingularization.WeakFactorization.BarycentricBlowups
