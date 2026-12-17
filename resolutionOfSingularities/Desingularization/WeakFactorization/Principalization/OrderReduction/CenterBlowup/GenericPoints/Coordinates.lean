import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.GenericPoints.Stalks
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
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.GenericPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound (span_subset_span_of_subset_span exists_least_exponent_of_principal exponent_le_of_monomial_div_mem)

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem monomial_split {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) {a b : Fin C.r → ℕ} (h : a ≤ b) :
    monomial C b = monomial C a * monomial C (b - a) := by
  show ∏ i, (C.e i : K) ^ b i = (∏ i, (C.e i : K) ^ a i) * ∏ i, (C.e i : K) ^ (b - a) i
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Pi.sub_apply, Nat.add_sub_cancel' (h i)]

theorem monomial_mem {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : SncCoordinates C) (a : Fin C.r → ℕ) :
    monomial C a ∈ R := by
  by_cases ha : a = 0
  · subst ha
    show ∏ i, (C.e i : K) ^ (0 : Fin C.r → ℕ) i ∈ R
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one]
    exact R.one_mem
  · have hQ : (fun i => (a i : ℤ)) ∈ C.Q := (hC _).2 fun i => by simp
    have hne : (fun i => (a i : ℤ)) ≠ 0 := by
      intro h0
      apply ha
      funext i
      have := congrFun h0 i
      simpa using this
    have hmem : ((∏ i, C.e i ^ (fun i => (a i : ℤ)) i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [C.maxl]
      exact Submodule.subset_span (Or.inl ⟨_, hQ, hne, rfl⟩)
    have heq : ((∏ i, C.e i ^ (fun i => (a i : ℤ)) i : Kˣ) : K) = monomial C a := by
      simp [monomial, Units.coe_prod, zpow_natCast]
    rw [← heq]
    exact hmem.1

theorem mul_mem_spanIn_image {R : Subalgebra k K} {S : Set K} {x : K} (y : K) (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S) :
    x * y ∈ _root_.Desingularization.LogRegularModels.spanIn R ((fun s => s * y) '' S) := by
  have hx' : x ∈ Submodule.span R S := hx
  clear hx
  show x * y ∈ Submodule.span R ((fun s => s * y) '' S)
  induction hx' using Submodule.span_induction with
  | mem s hs => exact Submodule.subset_span ⟨s, hs, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

private theorem spanIn_monomial_image_subset_singleton {R : Subalgebra k K} {πR : Set K}
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : SncCoordinates C)
    {S : Set (Fin C.r → ℕ)} {μ : Fin C.r → ℕ} (hμ : ∀ b ∈ S, μ ≤ b) :
    _root_.Desingularization.LogRegularModels.spanIn R (monomial C '' S) ⊆ _root_.Desingularization.LogRegularModels.spanIn R {monomial C μ} := by
  apply span_subset_span_of_subset_span
  rintro _ ⟨b, hb, rfl⟩
  rw [monomial_split C (hμ b hb), mul_comm]
  exact mul_mem_spanIn (monomial_mem C hC _) (Submodule.subset_span (Set.mem_singleton _))

private theorem sncLogCoordProperties_here : SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k :=
  SemistableReduction.SingularLocusIdeals.sncLogCoordProperties_of_isNormal
    (SemistableReduction.SingularLocusIdeals.sncLogCoordIsNormal_of_perfectBaseField k)
    (LogCharts.LogChartProperties.dimensionFormulaAtPoint k) (LogCharts.LogChartProperties.existsLogChartNearPoint k)
    (LogCharts.LogChartProperties.logChartTaylorExistsUnique k)
    (LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k)

theorem exists_minimal_exponent {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hS : SncSpace X π) {z : Subalgebra k K} (hz : z ∈ X)
    (hM : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) z) (P : LogMonomialPresentation π II z) :
    ∃ μ ∈ P.initialSize ∪ ⋃ j, P.size j, (∀ b ∈ P.initialSize ∪ ⋃ j, P.size j, μ ≤ b) ∧ monomialHull π II z = _root_.Desingularization.LogRegularModels.spanIn z {monomial P.coordinates μ} := by
  have hSSP := subalgebraSpectrumProperties k
  have hNV := ChartProperties.normalVarietyProperties k
  have hloc := MonomialIdealPairs.isLocalSubalgebra_of_mem hSSP hNV hS.is_variety hz
  have hfin := MonomialIdealPairs.isEssentiallyFiniteType_of_mem hNV hS.is_variety hz
  have hhull := TowerComposition.monomialHull_eq_span_presentation K X π II z P hS hz
  obtain ⟨g, hg⟩ := hM
  obtain ⟨μ, hμE, hμ⟩ := exists_least_exponent_of_principal hSSP (sncLogCoordProperties_here (k := k)) hloc hfin
    P.coordinates P.snc _ P.nondegenerate g (hhull.symm.trans hg)
  refine ⟨μ, hμE, hμ, ?_⟩
  rw [hhull]
  apply Set.Subset.antisymm
  · exact spanIn_monomial_image_subset_singleton P.coordinates P.snc hμ
  · apply span_subset_span_of_subset_span
    rintro _ rfl
    exact Submodule.subset_span ⟨μ, hμE, rfl⟩

private theorem isUnitIn_monomial_of_isUnitIn {R : Subalgebra k K} {πR : Set K}
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : SncCoordinates C) (hr : C.r = 1) {R' : Subalgebra k K}
    (hRR' : R ≤ R') {a : Fin C.r → ℤ} (haQ : a ∈ C.Q) (ha0 : a ≠ 0)
    (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R' ((∏ i, C.e i ^ a i : Kˣ) : K)) (d : Fin C.r → ℕ) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R' (monomial C d) := by
  have hsub : ∀ i j : Fin C.r, i = j := fun i j => Fin.ext (by have := i.2; have := j.2; omega)
  let i0 : Fin C.r := ⟨0, by omega⟩
  have : Unique (Fin C.r) := ⟨⟨i0⟩, fun i => hsub i i0⟩
  have hEne : (C.e i0 : K) ≠ 0 := Units.ne_zero _
  have hmono : ∀ d : Fin C.r → ℕ, monomial C d = (C.e i0 : K) ^ d i0 := fun d => by
    show ∏ i, (C.e i : K) ^ d i = _
    rw [Fintype.prod_unique, hsub default i0]
  have hw : ((∏ i, C.e i ^ a i : Kˣ) : K) = (C.e i0 : K) ^ a i0 := by
    rw [Fintype.prod_unique, Units.val_zpow_eq_zpow_val, hsub default i0]
  have ha_nonneg : 0 ≤ a i0 := (hC a).1 haQ i0
  have ha_pos : 0 < a i0 := by
    rcases ha_nonneg.lt_or_eq with h | h
    · exact h
    · exfalso
      apply ha0
      funext i
      rw [hsub i i0]
      exact h.symm
  obtain ⟨n, hn⟩ : ∃ n : ℕ, a i0 = (n : ℤ) + 1 := ⟨(a i0 - 1).toNat, by omega⟩
  rw [hw, hn, zpow_add₀ hEne, zpow_natCast, zpow_one] at hu
  obtain ⟨-, -, hinv⟩ := hu
  have hER : (C.e i0 : K) ∈ R' := by
    have h1 := monomial_mem C hC (fun _ => 1)
    rw [hmono, pow_one] at h1
    exact hRR' h1
  have hEinv : (C.e i0 : K)⁻¹ ∈ R' := by
    have h2 : (C.e i0 : K)⁻¹ = ((C.e i0 : K) ^ n * (C.e i0 : K))⁻¹ * (C.e i0 : K) ^ n := by
      rw [mul_inv, mul_comm ((C.e i0 : K) ^ n)⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hEne), mul_one]
    rw [h2]
    exact R'.mul_mem hinv (R'.pow_mem hER n)
  refine ⟨hRR' (monomial_mem C hC d), ?_, ?_⟩
  · rw [hmono]
    exact pow_ne_zero _ hEne
  · rw [hmono, ← inv_pow]
    exact R'.pow_mem hEinv _

theorem mem_genericPoints_of_coordinates {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (h3 : ResidualPrincipalInput X π II ρ₀) {z : Subalgebra k K}
    (hz : z ∈ X) (hJ : InNonMonomialLocus π II ρ₀ z) (P : LogMonomialPresentation π II z) (hG : GenericCoordinates P) : z ∈ nonMonomialLocusGenericPoints X π II ρ₀ := by
  have hSSP := subalgebraSpectrumProperties k
  have hNV := ChartProperties.normalVarietyProperties k
  have hSLC := sncLogCoordProperties_here (k := k)
  obtain ⟨hRI, hNE, -⟩ := h3
  obtain ⟨hS, hII, -, hprinc, -⟩ := hRI
  obtain ⟨hr1, hcov⟩ := hG
  have hloc := MonomialIdealPairs.isLocalSubalgebra_of_mem hSSP hNV hS.is_variety hz
  have hfin := MonomialIdealPairs.isEssentiallyFiniteType_of_mem hNV hS.is_variety hz
  refine ⟨hz, hJ, fun R hR hJR hzR => ?_⟩
  obtain ⟨hJR1, -⟩ := hJR
  have hIIR : II R = _root_.Desingularization.LogRegularModels.spanIn R (II z) := stalk_eq_spanIn_of_le hS.is_variety hII hz hR hzR
  have hπR : π R = _root_.Desingularization.LogRegularModels.spanIn R (π z) := stalk_eq_spanIn_of_le hS.is_variety hS.is_ideal hz hR hzR
  have hπz := hS.principal z hz
  obtain ⟨μ, hμE, hμ, hhullμ⟩ := exists_minimal_exponent hS hz (hprinc z hz) P
  have hgmon : monomial P.coordinates μ ∈ _root_.Desingularization.LogRegularModels.monomials π z :=
    TowerComposition.logMonomial_mem_monomials hS hz P.coordinates P.snc μ
  have key : ∀ f, _root_.Desingularization.LogRegularModels.IsUnitIn R f → monomial P.coordinates μ * f ∈ II z → False :=
    fun f hf hmem => hJR1 (eq_monomialHull_of_unit_multiple hzR hIIR hπR hπz hgmon hhullμ hf hmem)
  have hlocR := MonomialIdealPairs.isLocalSubalgebra_of_mem hSSP hNV hS.is_variety hR
  have hsub : ∀ w ∈ ({f | ∃ a ∈ P.coordinates.Q, a ≠ 0 ∧ f = ((∏ i, P.coordinates.e i ^ a i : Kˣ) : K)} ∪
      Set.range P.coordinates.y), w ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    intro w hw
    have hwz : w ∈ _root_.Desingularization.LogRegularModels.nonUnits z := by
      rw [P.coordinates.maxl]
      exact Submodule.subset_span hw
    by_contra hnot
    have hwR : _root_.Desingularization.LogRegularModels.IsUnitIn R w := by
      by_contra hnu
      exact hnot ⟨hzR hwz.1, hnu⟩
    rcases hw with ⟨a, haQ, ha0, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨b, hb⟩ := hNE z hz hJ P
      simp only [residualExponents, Set.mem_union, Set.mem_iUnion] at hb
      have hbI : b ∈ P.initialSize := by
        rcases hb with hb | ⟨j, hj, -⟩
        · exact hb
        · exfalso
          obtain ⟨j', hj', hjj'⟩ := hcov (P.unit j)
          exact hj (P.unit_injective hjj' ▸ hj')
      have hμb := hμ b (Or.inl hbI)
      have hmemII : monomial P.coordinates b ∈ II z := by
        rw [P.presentation_eq]
        exact Submodule.subset_span (Or.inl ⟨b, hbI, rfl⟩)
      rw [monomial_split P.coordinates hμb] at hmemII
      exact key _ (isUnitIn_monomial_of_isUnitIn P.coordinates P.snc hr1 hzR haQ ha0 hwR _) hmemII
    · obtain ⟨j, hj, hjt⟩ := hcov t
      have hjeq : _root_.Desingularization.LogRegularModels.spanIn z (monomial P.coordinates '' P.size j) =
          _root_.Desingularization.LogRegularModels.spanIn z {monomial P.coordinates μ} :=
        (show _root_.Desingularization.LogRegularModels.spanIn z (monomial P.coordinates '' P.size j) = monomialHull π II z from hj).trans hhullμ
      have hμmem : monomial P.coordinates μ ∈ _root_.Desingularization.LogRegularModels.spanIn z (monomial P.coordinates '' P.size j) := by
        rw [hjeq]
        exact Submodule.subset_span (Set.mem_singleton _)
      have hmne : ∀ c : Fin P.coordinates.r → ℕ, monomial P.coordinates c ≠ 0 := fun c => by
        show ∏ i, (P.coordinates.e i : K) ^ c i ≠ 0
        exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (Units.ne_zero _)
      have hne : (P.size j).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Set.image_empty] at hμmem
        have h0 : monomial P.coordinates μ = 0 := by
          have h0' : monomial P.coordinates μ ∈ (Submodule.span z (∅ : Set K)) := hμmem
          rwa [Submodule.span_empty, Submodule.mem_bot] at h0'
        exact hmne μ h0
      obtain ⟨b, hbj, hbmin⟩ := exists_least_exponent_of_principal hSSP hSLC hloc hfin P.coordinates P.snc
        (P.size j) hne (monomial P.coordinates μ) hjeq
      have hμinb : monomial P.coordinates μ ∈ Submodule.span z {monomial P.coordinates b} :=
        spanIn_monomial_image_subset_singleton P.coordinates P.snc hbmin hμmem
      have hbμ : b ≤ μ := by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hμinb
        apply exponent_le_of_monomial_div_mem hSLC hfin P.coordinates P.snc
        rw [← hc, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self (hmne b), mul_one]
        exact c.2
      have hμj : μ ∈ P.size j := le_antisymm hbμ (hμ b (Or.inr (Set.mem_iUnion.2 ⟨j, hbj⟩))) ▸ hbj
      have hmemII : monomial P.coordinates μ * P.coordinates.y t ∈ II z := by
        rw [P.presentation_eq]
        refine Submodule.subset_span (Or.inr (Set.mem_iUnion.2 ⟨j, μ, hμj, ?_⟩))
        simp only [hjt]
      exact key _ hwR hmemII
  have hdom : _root_.Desingularization.LogRegularModels.Dominates R z := ⟨hzR, fun x hx => by
    rw [P.coordinates.maxl] at hx
    rw [← hSSP.nonU_add hlocR]
    exact span_subset_span_of_subset_span (fun w hw => Submodule.subset_span (hsub w hw))
      (spanIn_subset_of_le hzR _ hx)⟩
  have hdomR : _root_.Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, fun _ h => h⟩
  exact NormalVarietyProperties.eq_of_dominates_of_mem_variety hSSP hS.is_variety hR hz hlocR hdomR hdom

end

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.GenericPoints
