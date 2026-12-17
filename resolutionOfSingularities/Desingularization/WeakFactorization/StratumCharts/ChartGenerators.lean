import Desingularization.WeakFactorization.StratumCharts.ChartData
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
namespace Desingularization.WeakFactorization.StratumCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs Desingularization.WeakFactorization.BarycentricBlowups

universe u

def chartGenerators {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (T : Finset (Fin r)) (I : Set (Fin r)) (j : Fin r) : Set K :=
  {(e j : K)} ∪ (fun i => (e i : K)) '' (I \ (T : Set (Fin r))) ∪ (fun i => (e i : K) / e j) '' (I ∩ (T : Set (Fin r)))

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k) {K : Type u} [Field K] [Algebra k K]
include F

theorem ord_one_eq_zero {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hp : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ξ) (hc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ξ) (h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.monomials π ξ) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ 1 = 0 := by
  have h := ((F.local_toric_structure.ordF K π ξ hp hc).1 1 h1 1 h1).1
  rw [mul_one] at h
  omega

theorem exists_component_ord_pos_of_not_isUnitIn {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {W : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ W) {ρ : Subalgebra k K}
    (hρ : ρ ∈ W) {m : K} (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ) (hnu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ρ m) :
    ∃ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components W (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ, 0 < Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨m0, hm0, hu0, hord0⟩, -⟩ := F.local_toric_structure.gen K X π₀ W hG ρ hρ ρ hρ le_rfl
  have hq : m0 / m ∈ ρ := (F.local_toric_structure.div K X π₀ W hG ρ hρ m hm m0 hm0).2 (fun ξ hξ => by
    rw [(hord0 ξ hξ).1 hξ.2.1]
    exact hcon ξ hξ)
  apply hnu
  refine ⟨hm.1, hm.2.1, ?_⟩
  have hinv : m⁻¹ = m0 / m * m0⁻¹ := by
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ hu0.2.1, one_div]
  rw [hinv]
  exact ρ.mul_mem hq hu0.2.2

private theorem isPoint_of_mem_model {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {ζ : Subalgebra k K} (hζ : ζ ∈ W) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ζ := by
  obtain ⟨⟨s, -, -, hA, hWs⟩, -⟩ := hW
  rw [hWs] at hζ
  simp only [Set.mem_iUnion] at hζ
  obtain ⟨A, hAs, hζA⟩ := hζ
  exact ⟨A, hA A hAs, hζA⟩

theorem ord_nonneg_and_eq_zero_iff {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {W : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ W) {ρ : Subalgebra k K}
    (hρ : ρ ∈ W) {m : K} (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ) {ζ : Subalgebra k K} (hζ : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components W (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ) :
    0 ≤ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ m ∧ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ m = 0 ↔ _root_.Desingularization.LogRegularModels.IsUnitIn ζ m) := by
  have hmζ := OrderLattices.mem_mono_of_le F.coherent_ideals hG hρ hζ.1 hζ.2.1 hm
  have hp := isPoint_of_mem_model F hG.2.2.1 hζ.1
  obtain ⟨-, -, h3, h4⟩ := (F.local_toric_structure.ordF K _ ζ hp hζ.2.2).1 m hmζ m hmζ
  exact ⟨h3, h4⟩

theorem ord_mul_of_monomials {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {W : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ W) {ρ : Subalgebra k K}
    (hρ : ρ ∈ W) {m m' : K} (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ) (hm' : m' ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ) {ζ : Subalgebra k K}
    (hζ : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components W (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (m * m') = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ m + Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ m' := by
  have hmζ := OrderLattices.mem_mono_of_le F.coherent_ideals hG hρ hζ.1 hζ.2.1 hm
  have hm'ζ := OrderLattices.mem_mono_of_le F.coherent_ideals hG hρ hζ.1 hζ.2.1 hm'
  have hp := isPoint_of_mem_model F hG.2.2.1 hζ.1
  exact ((F.local_toric_structure.ordF K _ ζ hp hζ.2.2).1 m hmζ m' hm'ζ).1

variable {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {W : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ W) {ρ : Subalgebra k K} (hρ : ρ ∈ W)
  {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ) (T : Finset (Fin r)) {ξ' : Subalgebra k K}
  {C₀ : Set (Subalgebra k K)} (hC : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components W (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ = insert ξ' C₀)
  (hξ' : ∀ i, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ' (e i : K) = if i ∈ T then 1 else 0)
  (hco : ∀ ζ ∈ C₀, ∃ i, ∀ c, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (e c : K) = if c = i then 1 else 0)
  (hinj : ∀ ζ ∈ C₀, ∀ ζ₂ ∈ C₀, ∀ i, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (e i : K) = 1 → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ₂ (e i : K) = 1 → ζ = ζ₂)
  {j : Fin r} (hjT : j ∈ T) (hj : ∀ ζ ∈ C₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (e j : K) = 0)
include hG hρ he hC hξ' hco hj hjT

theorem ord_coord_eq_zero_or_one {ζ : Subalgebra k K} (hζ : ζ ∈ C₀) (c : Fin r) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (e c : K) = 0 ∨ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (e c : K) = 1 := by
  obtain ⟨i, hi⟩ := hco ζ hζ
  rw [hi c]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem coord_ratio_mem {t : Fin r} (ht : t ∈ T) : (e t : K) / e j ∈ ρ := by
  refine (F.local_toric_structure.div K X π₀ W hG ρ hρ (e j) (he j) (e t) (he t)).2 (fun ξ hξ => ?_)
  rw [hC] at hξ
  rcases hξ with hξe | hξ
  · rw [hξe, hξ' j, hξ' t, if_pos hjT, if_pos ht]
  · rw [hj ξ hξ]
    obtain ⟨i, hi⟩ := hco ξ hξ
    rw [hi t]
    split_ifs <;> omega

theorem coord_not_isUnitIn_of_ord_eq_one {ζ : Subalgebra k K} (hζ : ζ ∈ C₀) {i : Fin r} (hi : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (e i : K) = 1) :
    ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ρ (e i : K) := by
  intro hu
  have hζc : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components W (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ := by
    rw [hC]
    exact Set.mem_insert_of_mem _ hζ
  have h := (ord_nonneg_and_eq_zero_iff F hG hρ (he i) hζc).2.2 ⟨hζc.2.1 hu.1, hu.2.1, hζc.2.1 hu.2.2⟩
  rw [hi] at h
  exact one_ne_zero h

theorem coord_ratio_not_isUnitIn {ζ : Subalgebra k K} (hζ : ζ ∈ C₀) {i : Fin r} (hi : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (e i : K) = 1) :
    ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ρ ((e i : K) / e j) := by
  intro hu
  have hζc : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components W (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ := by
    rw [hC]
    exact Set.mem_insert_of_mem _ hζ
  have hp := isPoint_of_mem_model F hG.2.2.1 hζc.1
  have hu' : _root_.Desingularization.LogRegularModels.IsUnitIn ζ ((e i : K) / e j) :=
    ⟨hζc.2.1 hu.1, hu.2.1, hζc.2.1 hu.2.2⟩
  have h := (F.local_toric_structure.ordF K _ ζ hp hζc.2.2).2 _ hu' (e j : K)
  rw [div_mul_cancel₀ (e i : K) (e j).ne_zero, hi, hj ζ hζ] at h
  exact one_ne_zero h

include hinj in
theorem monomial_mem_span_chartGenerators {m : K} (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ) (hnu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ρ m) :
    m ∈ _root_.Desingularization.LogRegularModels.spanIn ρ (chartGenerators e T {i | ∃ ζ ∈ C₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (e i : K) = 1} j) := by
  have hnn : ∀ {x : K}, x ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ → ∀ {ξ : Subalgebra k K},
      ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components W (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ →
      0 ≤ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ x :=
    fun hx _ hξ => (ord_nonneg_and_eq_zero_iff F hG hρ hx hξ).1
  have hξ'c : ξ' ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components W (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ := by
    rw [hC]
    exact Set.mem_insert _ _
  have hC₀c : ∀ ζ ∈ C₀, ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components W (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ := by
    intro ζ hζ
    rw [hC]
    exact Set.mem_insert_of_mem _ hζ
  have key : ∀ a ∈ ρ, ∀ g ∈ chartGenerators e T {i | ∃ ζ ∈ C₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (e i : K) = 1} j,
      a * g ∈ _root_.Desingularization.LogRegularModels.spanIn ρ (chartGenerators e T {i | ∃ ζ ∈ C₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (e i : K) = 1} j) := by
    intro a ha g hg
    exact (Submodule.span ρ _).smul_mem (⟨a, ha⟩ : ρ) (Submodule.subset_span hg)
  obtain ⟨ζ, hζ, hpos⟩ := exists_component_ord_pos_of_not_isUnitIn F hG hρ hm hnu
  rw [hC] at hζ
  rcases hζ with hζe | hζ0
  · rw [hζe] at hpos
    have hq : m / e j ∈ ρ := (F.local_toric_structure.div K X π₀ W hG ρ hρ (e j) (he j) m hm).2 (fun ξ hξ => by
      have hξc := hξ
      rw [hC] at hξ
      rcases hξ with hξe | hξ
      · rw [hξe, hξ' j, if_pos hjT]
        omega
      · rw [hj ξ hξ]
        exact hnn hm hξc)
    have hg : (e j : K) ∈ chartGenerators e T {i | ∃ ζ ∈ C₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (e i : K) = 1} j := by
      unfold chartGenerators
      exact Or.inl (Or.inl rfl)
    have h := key _ hq _ hg
    rwa [div_mul_cancel₀ m (e j).ne_zero] at h
  · obtain ⟨i, hi⟩ := hco ζ hζ0
    have hζi : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (e i : K) = 1 := by
      rw [hi i, if_pos rfl]
    have hiI : i ∈ {i | ∃ ζ ∈ C₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (e i : K) = 1} :=
      ⟨ζ, hζ0, hζi⟩
    have hC0 : ∀ ζ₂ ∈ C₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ₂ (e i : K) ≤
        Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ₂ m := by
      intro ζ₂ hζ₂
      obtain ⟨i₂, hi₂⟩ := hco ζ₂ hζ₂
      by_cases hii : i = i₂
      · have h1 : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ₂ (e i : K) = 1 := by
          rw [hi₂ i, if_pos hii]
        have hz := hinj ζ hζ0 ζ₂ hζ₂ i hζi h1
        rw [← hz, hζi]
        omega
      · rw [hi₂ i, if_neg hii]
        exact hnn hm (hC₀c ζ₂ hζ₂)
    by_cases hiT : i ∈ T
    · have hmj := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mul_mem_monomials hm (he j)
      have hq : m * e j / e i ∈ ρ := (F.local_toric_structure.div K X π₀ W hG ρ hρ (e i) (he i) (m * e j) hmj).2 (fun ξ hξ => by
        rw [ord_mul_of_monomials F hG hρ hm (he j) hξ]
        rw [hC] at hξ
        rcases hξ with hξe | hξ
        · have h0 := hnn hm hξ'c
          rw [hξe, hξ' i, hξ' j, if_pos hiT, if_pos hjT]
          omega
        · rw [hj ξ hξ, add_zero]
          exact hC0 ξ hξ)
      have hg : (e i : K) / e j ∈ chartGenerators e T {i | ∃ ζ ∈ C₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (e i : K) = 1} j := by
        unfold chartGenerators
        exact Or.inr ⟨i, ⟨hiI, hiT⟩, rfl⟩
      have h := key _ hq _ hg
      have heq : m * e j / e i * ((e i : K) / e j) = m := by
        have hi0 : (e i : K) ≠ 0 := (e i).ne_zero
        have hj0 : (e j : K) ≠ 0 := (e j).ne_zero
        field_simp
      rwa [heq] at h
    · have hq : m / e i ∈ ρ := (F.local_toric_structure.div K X π₀ W hG ρ hρ (e i) (he i) m hm).2 (fun ξ hξ => by
        rw [hC] at hξ
        rcases hξ with hξe | hξ
        · rw [hξe, hξ' i, if_neg hiT]
          exact hnn hm hξ'c
        · exact hC0 ξ hξ)
      have hg : (e i : K) ∈ chartGenerators e T {i | ∃ ζ ∈ C₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (e i : K) = 1} j := by
        unfold chartGenerators
        exact Or.inl (Or.inr ⟨i, ⟨hiI, hiT⟩, rfl⟩)
      have h := key _ hq _ hg
      rwa [div_mul_cancel₀ m (e i).ne_zero] at h

end
end Desingularization.WeakFactorization.StratumCharts
