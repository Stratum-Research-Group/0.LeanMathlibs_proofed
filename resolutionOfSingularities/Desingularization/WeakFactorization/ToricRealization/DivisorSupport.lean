import Desingularization.WeakFactorization.ToricRealization.MonomialChart.MonomialChart
import Desingularization.WeakFactorization.ToricRealization.CombinatorialGenerators
import Desingularization.WeakFactorization.ToricRealization.FarkasLemma
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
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
open scoped BigOperators

namespace Desingularization.WeakFactorization.ToricRealization
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization Desingularization.WeakFactorization.ToroidalFans

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def divisorSupport {m : ℕ} (ξ : Fin m → Subalgebra k K) (R : Subalgebra k K) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => R ≤ ξ i)

theorem mem_divisorSupport {m : ℕ} {ξ : Fin m → Subalgebra k K} {R : Subalgebra k K} {i : Fin m} :
    i ∈ divisorSupport ξ R ↔ R ≤ ξ i := by
  simp [divisorSupport]

theorem localCone_eq {m : ℕ} (ξ : Fin m → Subalgebra k K) (R : Subalgebra k K) : coneAt ξ R = coordGenerators (divisorSupport ξ R) := by
  ext v
  simp [coneAt, coordGenerators, mem_divisorSupport]

private theorem cast_mem_rationalCone {m : ℕ} {σ : Finset (Fin m → ℤ)} {g : Fin m → ℤ} (hg : g ∈ σ) :
    (fun i => (g i : ℚ)) ∈ rationalCone σ := by
  classical
  refine ⟨fun v => if v = g then 1 else 0, fun v => by dsimp only; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_eq_single g]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h'
    exact absurd hg h'

theorem generator_nonneg_and_vanish {m : ℕ} {σ : Finset (Fin m → ℤ)} {S : Finset (Fin m)} (h : rationalCone σ ⊆ coordOrthant S)
    {g : Fin m → ℤ} (hg : g ∈ σ) : (∀ i, 0 ≤ g i) ∧ ∀ i, i ∉ S → g i = 0 := by
  obtain ⟨h1, h2⟩ := h (cast_mem_rationalCone hg)
  exact ⟨fun i => by have h3 := h1 i; beta_reduce at h3; exact_mod_cast h3,
    fun i hi => by have h3 := h2 i hi; beta_reduce at h3; exact_mod_cast h3⟩

section
variable {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K} {R : Subalgebra k K}

def coneExponents (C : MonomialChart X D ξ R) (σ : Finset (Fin m → ℤ)) : Set (Fin C.r → ℤ) :=
  {a | ∀ g ∈ σ, 0 ≤ ∑ i, g i * C.φ i a}

def chartAlgebra (C : MonomialChart X D ξ R) (σ : Finset (Fin m → ℤ)) : Subalgebra k K :=
  Algebra.adjoin k ((C.A : Set K) ∪ {f | ∃ a ∈ coneExponents C σ, f = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a})

def toricAlgebra (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Fin m → Subalgebra k K) (R : Subalgebra k K) (σ : Finset (Fin m → ℤ)) : Subalgebra k K :=
  Algebra.adjoin k ((R : Set K) ∪ dualConeMonomials D ξ R σ)

private theorem le_of_mem_spec_aux {A R' : Subalgebra k K} (h : R' ∈ _root_.Desingularization.LogRegularModels.spec A) : A ≤ R' := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

private theorem hasUnitDenominator_of_mem_spec {A R' : Subalgebra k K} (h : R' ∈ _root_.Desingularization.LogRegularModels.spec A) {x : K} (hx : x ∈ R') :
    HasUnitDenominator A R' x := by
  obtain ⟨p, -, rfl⟩ := h
  refine hasUnitDenominator_adjoin (fun g hg => ?_) hx
  rcases hg with hg | ⟨b, hb, rfl⟩
  · refine ⟨1, A.one_mem, ⟨Algebra.subset_adjoin (Or.inl A.one_mem), one_ne_zero, ?_⟩, ?_⟩
    · rw [inv_one]
      exact Algebra.subset_adjoin (Or.inl A.one_mem)
    · rw [one_mul]
      exact hg
  · have hb0 : (b : K) ≠ 0 := by
      intro h0
      apply hb
      have : b = 0 := Subtype.ext h0
      rw [this]
      exact Submodule.zero_mem _
    refine ⟨b, b.2, ⟨Algebra.subset_adjoin (Or.inl b.2), hb0, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩, ?_⟩
    rw [mul_inv_cancel₀ hb0]
    exact A.one_mem

private theorem laurentMonomial_add_aux {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (a + b) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, zpow_add]

private theorem laurentMonomial_ne_zero_aux {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a ≠ 0 := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
  exact Units.ne_zero _

private theorem laurentMonomial_inv_aux {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a)⁻¹ = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (-a) := by
  have h := laurentMonomial_add_aux e a (-a)
  rw [add_neg_cancel] at h
  have h0 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e 0 = 1 := by
    unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
    simp
  rw [h0] at h
  exact (eq_inv_of_mul_eq_one_right h.symm).symm

theorem le_chartAlgebra (C : MonomialChart X D ξ R) (σ : Finset (Fin m → ℤ)) : C.A ≤ chartAlgebra C σ := by
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem monomial_mem_chartAlgebra (C : MonomialChart X D ξ R) {σ : Finset (Fin m → ℤ)} {a : Fin C.r → ℤ} (ha : a ∈ coneExponents C σ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a ∈ chartAlgebra C σ := by
  exact Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)

theorem sum_mul_eq_of_vanish (C : MonomialChart X D ξ R) {g : Fin m → ℤ} (hg : ∀ i, ¬ R ≤ ξ i → g i = 0) (a : Fin C.r → ℤ)
    (w : Fin m → ℤ) (hw : ∀ i, R ≤ ξ i → C.φ i a = w i) : ∑ i, g i * C.φ i a = ∑ i, g i * w i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : R ≤ ξ i
  · rw [hw i hi]
  · rw [hg i hi, zero_mul, zero_mul]

end

section
variable {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K} {R : Subalgebra k K}

theorem exists_unit_mul_mem [Desingularization.PerfectBaseField k] (C : MonomialChart X D ξ R) {x : K} (hx : x ∈ R) : ∃ q ∈ C.A, _root_.Desingularization.LogRegularModels.IsUnitIn R q ∧ q * x ∈ C.A := by
  exact hasUnitDenominator_of_mem_spec C.mem_spec hx

theorem monomial_mem_dual_monomials [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) (C : MonomialChart X D ξ R) {σ : Finset (Fin m → ℤ)}
    (hσ : ∀ g ∈ σ, ∀ i, ¬ R ≤ ξ i → g i = 0) {a : Fin C.r → ℤ} (ha : a ∈ coneExponents C σ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a ∈ dualConeMonomials D ξ R σ := by
  set β : Fin C.r → ℤ := C.lift (fun i => |C.φ i a|) with hβdef
  have hβ : ∀ i, R ≤ ξ i → C.φ i β = |C.φ i a| := fun i hi => C.lift_spec _ i hi
  have hβQ : β ∈ C.Q := (C.mem_Q β).2 fun i hi => by rw [hβ i hi]; exact abs_nonneg _
  have hαQ : a + β ∈ C.Q := (C.mem_Q _).2 fun i hi => by
    rw [map_add, hβ i hi]; exact neg_le_iff_add_nonneg.mp (neg_abs_le _)
  have h1 := C.monomial_mem_monomials hS C.mem_spec hαQ
  have h2 := C.monomial_mem_monomials hS C.mem_spec hβQ
  refine ⟨_, h1, _, h2, ?_, fun v hv => ?_⟩
  · rw [laurentMonomial_add_aux, mul_div_cancel_right₀ _ (laurentMonomial_ne_zero_aux _ _)]
  · have hsum : ∑ i, v i * (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (a + β)) - Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e β)) = ∑ i, v i * C.φ i a := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : R ≤ ξ i
      · rw [C.order_e i hi, C.order_e i hi, map_add, add_sub_cancel_right]
      · rw [hσ v hv i hi, zero_mul, zero_mul]
    rw [hsum]
    exact ha v hv

private theorem exists_exponent_of_mem_monomials_aux [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) (C : MonomialChart X D ξ R)
    {a : K} (ha : a ∈ _root_.Desingularization.LogRegularModels.monomials D R) :
    ∃ α ∈ C.Q, _root_.Desingularization.LogRegularModels.IsUnitIn R (a / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e α) ∧
      ∀ i, R ≤ ξ i → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a = C.φ i α := by
  have hRX : R ∈ X := C.spec_subset C.mem_spec
  have h0Q : (0 : Fin C.r → ℤ) ∈ C.Q := (C.mem_Q 0).2 fun i _ => by rw [map_zero]
  have h0 := C.monomial_mem_monomials hS C.mem_spec h0Q
  have hnn : ∀ i, R ≤ ξ i → 0 ≤ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a := by
    have hdiv := (div_mem_iff_order_le hS hRX h0 ha).1
    have h1 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e 0 = 1 := by
      unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
      simp
    intro i hi
    have := hdiv (by rw [h1, div_one]; exact ha.1) i hi
    rwa [C.order_e i hi, map_zero] at this
  obtain ⟨α, hα'⟩ := C.surj (fun i => Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a)
  have hα : ∀ i, R ≤ ξ i → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a = C.φ i α := fun i hi => by
    rw [hα' i hi]
  have hαQ : α ∈ C.Q := (C.mem_Q α).2 fun i hi => by rw [← hα i hi]; exact hnn i hi
  have hm := C.monomial_mem_monomials hS C.mem_spec hαQ
  refine ⟨α, hαQ, ⟨?_, div_ne_zero ha.2.1 (laurentMonomial_ne_zero_aux _ _), ?_⟩, hα⟩
  · exact (div_mem_iff_order_le hS hRX hm ha).2 fun i hi => by rw [C.order_e i hi, hα i hi]
  · rw [inv_div]
    exact (div_mem_iff_order_le hS hRX ha hm).2 fun i hi => by rw [C.order_e i hi, hα i hi]

theorem exists_unit_mul_mem_chartAlgebra [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) (C : MonomialChart X D ξ R) {σ : Finset (Fin m → ℤ)}
    (hσ : ∀ g ∈ σ, ∀ i, ¬ R ≤ ξ i → g i = 0) {f : K} (hf : f ∈ dualConeMonomials D ξ R σ) :
    ∃ q ∈ C.A, _root_.Desingularization.LogRegularModels.IsUnitIn R q ∧ q * f ∈ chartAlgebra C σ := by
  obtain ⟨a, ha, b, hb, rfl, hcone⟩ := hf
  obtain ⟨α, hαQ, hαu, hα⟩ := exists_exponent_of_mem_monomials_aux hS C ha
  obtain ⟨β, hβQ, hβu, hβ⟩ := exists_exponent_of_mem_monomials_aux hS C hb
  have hxR : (a / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e α) * (b / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e β)⁻¹ ∈ R := R.mul_mem hαu.1 hβu.2.2
  obtain ⟨q, hqA, hqu, hqx⟩ := exists_unit_mul_mem C hxR
  have hc : α - β ∈ coneExponents C σ := by
    intro g hg
    have hsum : ∑ i, g i * C.φ i (α - β) = ∑ i, g i * (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a - Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) b) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : R ≤ ξ i
      · rw [map_sub, hα i hi, hβ i hi]
      · rw [hσ g hg i hi, zero_mul, zero_mul]
    rw [hsum]
    exact hcone g hg
  refine ⟨q, hqA, hqu, ?_⟩
  have hsplit : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e α = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (α - β) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e β := by
    rw [← laurentMonomial_add_aux, sub_add_cancel]
  have hb0 : b ≠ 0 := hb.2.1
  have hβ0 := laurentMonomial_ne_zero_aux C.e β
  have hγ0 := laurentMonomial_ne_zero_aux C.e (α - β)
  have heq : q * (a / b) = q * ((a / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e α) * (b / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e β)⁻¹) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (α - β) := by
    rw [hsplit]
    field_simp
  rw [heq]
  exact (chartAlgebra C σ).mul_mem (le_chartAlgebra C σ hqx) (monomial_mem_chartAlgebra C hc)

theorem chartAlgebra_le_toricAlgebra [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) (C : MonomialChart X D ξ R) {σ : Finset (Fin m → ℤ)}
    (hσ : ∀ g ∈ σ, ∀ i, ¬ R ≤ ξ i → g i = 0) : chartAlgebra C σ ≤ toricAlgebra D ξ R σ := by
  refine Algebra.adjoin_le fun x hx => ?_
  rcases hx with hx | ⟨a, ha, rfl⟩
  · exact Algebra.subset_adjoin (Or.inl (le_of_mem_spec_aux C.mem_spec hx))
  · exact Algebra.subset_adjoin (Or.inr (monomial_mem_dual_monomials hS C hσ ha))

theorem mem_spec_chartAlgebra_of_toric [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) (C : MonomialChart X D ξ R) {σ : Finset (Fin m → ℤ)}
    (hσ : ∀ g ∈ σ, ∀ i, ¬ R ≤ ξ i → g i = 0) {R' : Subalgebra k K} (hR' : R' ∈ _root_.Desingularization.LogRegularModels.spec (toricAlgebra D ξ R σ))
    (hRR' : R ≤ R') : R' ∈ _root_.Desingularization.LogRegularModels.spec (chartAlgebra C σ) := by
  refine mem_spec_of_hasUnitDenominator (subalgebraSpectrumProperties k) (chartAlgebra_le_toricAlgebra hS C hσ) hR' fun x hx => ?_
  refine hasUnitDenominator_adjoin (fun g hg => ?_) hx
  rcases hg with hg | hg
  · obtain ⟨q, hqA, hqu, hqg⟩ := exists_unit_mul_mem C hg
    exact ⟨q, le_chartAlgebra C σ hqA, ⟨hRR' hqu.1, hqu.2.1, hRR' hqu.2.2⟩, le_chartAlgebra C σ hqg⟩
  · obtain ⟨q, hqA, hqu, hqg⟩ := exists_unit_mul_mem_chartAlgebra hS C hσ hg
    exact ⟨q, le_chartAlgebra C σ hqA, ⟨hRR' hqu.1, hqu.2.1, hRR' hqu.2.2⟩, hqg⟩

theorem mem_spec_toricAlgebra_of_chart [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) (C : MonomialChart X D ξ R) {σ : Finset (Fin m → ℤ)}
    (hσ : ∀ g ∈ σ, ∀ i, ¬ R ≤ ξ i → g i = 0) {R' : Subalgebra k K} (hR' : R' ∈ _root_.Desingularization.LogRegularModels.spec (chartAlgebra C σ))
    (hRR' : R ≤ R') : R' ∈ _root_.Desingularization.LogRegularModels.spec (toricAlgebra D ξ R σ) := by
  have hle : chartAlgebra C σ ≤ R' := le_of_mem_spec_aux hR'
  have htR' : toricAlgebra D ξ R σ ≤ R' := by
    refine Algebra.adjoin_le fun x hx => ?_
    rcases hx with hx | hx
    · exact hRR' hx
    · obtain ⟨q, -, hqu, hqx⟩ := exists_unit_mul_mem_chartAlgebra hS C hσ hx
      rw [← inv_mul_cancel_left₀ hqu.2.1 x]
      exact R'.mul_mem (hRR' hqu.2.2) (hle hqx)
  exact (subalgebraSpectrumProperties k).mid hR' (chartAlgebra_le_toricAlgebra hS C hσ) htR'

end

section
variable {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K} {R : Subalgebra k K}

theorem sum_mul_add_nsmul (C : MonomialChart X D ξ R) (h : Fin m → ℤ) (a u : Fin C.r → ℤ) (n : ℕ) :
    ∑ i, h i * C.φ i (a + n • u) = ∑ i, h i * C.φ i a + n * ∑ i, h i * C.φ i u := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_nsmul, nsmul_eq_mul]
  ring

theorem isUnit_monomial_of_mem (C : MonomialChart X D ξ R) {U R' : Subalgebra k K} (hUR' : U ≤ R') {a : Fin C.r → ℤ}
    (h1 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a ∈ U) (h2 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (-a) ∈ U) : _root_.Desingularization.LogRegularModels.IsUnitIn R' (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a) := by
  refine ⟨hUR' h1, laurentMonomial_ne_zero_aux _ _, ?_⟩
  rw [laurentMonomial_inv_aux]
  exact hUR' h2

theorem mem_spec_chartAlgebra_of_face [Desingularization.PerfectBaseField k] (C : MonomialChart X D ξ R) (Δ : RegularFan m) {σ τ : Finset (Fin m → ℤ)}
    (hτΔ : τ ∈ Δ.cones) (hστ : σ ⊆ τ) (hτS : ∀ g ∈ τ, ∀ i, ¬ R ≤ ξ i → g i = 0) {R' : Subalgebra k K}
    (hR' : R' ∈ _root_.Desingularization.LogRegularModels.spec (chartAlgebra C σ)) : R' ∈ _root_.Desingularization.LogRegularModels.spec (chartAlgebra C τ) := by
  classical
  have hle : chartAlgebra C σ ≤ R' := le_of_mem_spec_aux hR'
  have hτσ : chartAlgebra C τ ≤ chartAlgebra C σ := by
    refine Algebra.adjoin_le fun x hx => ?_
    rcases hx with hx | ⟨a, ha, rfl⟩
    · exact le_chartAlgebra C σ hx
    · exact monomial_mem_chartAlgebra C fun g hg => ha g (hστ hg)
  
  have hdual : ∀ g : Fin m → ℤ, ∃ d : Fin C.r → ℤ, ∀ h ∈ τ, ∑ i, h i * C.φ i d = if h = g then 1 else 0 := by
    intro g
    obtain ⟨c, hc⟩ := exists_dual_vector Δ hτΔ g
    refine ⟨C.lift c, fun h hh => ?_⟩
    rw [sum_mul_eq_of_vanish C (hτS h hh) (C.lift c) c (fun i hi => C.lift_spec c i hi)]
    exact hc h hh
  choose d hd using hdual
  set u : Fin C.r → ℤ := ∑ g ∈ τ \ σ, d g with hu
  have hpair_sum : ∀ (h : Fin m → ℤ) (s : Finset (Fin m → ℤ)) (f : (Fin m → ℤ) → Fin C.r → ℤ),
      ∑ i, h i * C.φ i (∑ g ∈ s, f g) = ∑ g ∈ s, ∑ i, h i * C.φ i (f g) := by
    intro h s f
    simp only [map_sum, Finset.mul_sum]
    exact Finset.sum_comm
  have hpu : ∀ h ∈ τ, ∑ i, h i * C.φ i u = if h ∈ τ \ σ then 1 else 0 := by
    intro h hh
    rw [hu, hpair_sum, Finset.sum_congr rfl fun g _ => hd g h hh]
    exact Finset.sum_ite_eq (τ \ σ) h (fun _ => (1 : ℤ))
  have hpuσ : ∀ h ∈ σ, ∑ i, h i * C.φ i u = 0 := by
    intro h hh
    rw [hpu h (hστ hh), if_neg]
    intro h'
    exact (Finset.mem_sdiff.1 h').2 hh
  have hpuτ : ∀ h ∈ τ, 0 ≤ ∑ i, h i * C.φ i u := by
    intro h hh
    rw [hpu h hh]
    split_ifs <;> norm_num
  have hsmul : ∀ (h : Fin m → ℤ) (n : ℕ), ∑ i, h i * C.φ i (n • u) = n * ∑ i, h i * C.φ i u := by
    intro h n
    have := sum_mul_add_nsmul C h 0 u n
    simpa using this
  have hneg : ∀ (h : Fin m → ℤ) (n : ℕ), ∑ i, h i * C.φ i (-(n • u)) = -(n * ∑ i, h i * C.φ i u) := by
    intro h n
    simp only [map_neg, mul_neg, Finset.sum_neg_distrib]
    rw [hsmul]
  refine mem_spec_of_hasUnitDenominator (subalgebraSpectrumProperties k) hτσ hR' fun x hx => ?_
  refine hasUnitDenominator_adjoin (fun g hg => ?_) hx
  rcases hg with hg | ⟨a, ha, rfl⟩
  · refine ⟨1, (chartAlgebra C τ).one_mem, ⟨R'.one_mem, one_ne_zero, by rw [inv_one]; exact R'.one_mem⟩, ?_⟩
    rw [one_mul]
    exact le_chartAlgebra C τ hg
  · set n : ℕ := ∑ h ∈ τ, (∑ i, h i * C.φ i a).natAbs with hn
    have hunit : _root_.Desingularization.LogRegularModels.IsUnitIn R' (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (n • u)) := by
      refine isUnit_monomial_of_mem C hle (monomial_mem_chartAlgebra C fun h hh => ?_)
        (monomial_mem_chartAlgebra C fun h hh => ?_)
      · rw [hsmul, hpuσ h hh, mul_zero]
      · rw [hneg, hpuσ h hh, mul_zero, neg_zero]
    refine ⟨_, monomial_mem_chartAlgebra C fun h hh => ?_, hunit, ?_⟩
    · rw [hsmul]
      exact mul_nonneg (Int.natCast_nonneg n) (hpuτ h hh)
    · rw [mul_comm, ← laurentMonomial_add_aux]
      refine monomial_mem_chartAlgebra C fun h hh => ?_
      rw [sum_mul_add_nsmul]
      by_cases hσh : h ∈ σ
      · rw [hpuσ h hσh, mul_zero, add_zero]
        exact ha h hσh
      · rw [hpu h hh, if_pos (Finset.mem_sdiff.2 ⟨hh, hσh⟩), mul_one]
        have h1 : (((∑ i, h i * C.φ i a).natAbs : ℕ) : ℤ) ≤ (n : ℤ) := by
          rw [hn]
          exact_mod_cast Finset.single_le_sum (f := fun h => (∑ i, h i * C.φ i a).natAbs)
            (fun _ _ => Nat.zero_le _) hh
        rw [Int.natCast_natAbs] at h1
        linarith [neg_abs_le (∑ i, h i * C.φ i a)]

theorem saturation_eq_coneExponents (C : MonomialChart X D ξ R) (B : Finset (Fin m → ℤ)) {b : Fin m → ℤ} (hb : b ∈ B)
    {ρ : Finset (Fin m → ℤ)} (hN : normalCone B (divisorSupport ξ R) b = rationalCone ρ) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.saturationAddDifferences C.Q (C.lift '' (B : Set (Fin m → ℤ))) (C.lift b) = coneExponents C ρ := by
  classical
  have hQ : ∀ a, a ∈ C.Q ↔ ∀ i ∈ divisorSupport ξ R, 0 ≤ C.φ i a := fun a => by
    rw [C.mem_Q]
    exact ⟨fun h i hi => h i (mem_divisorSupport.1 hi), fun h i hi => h i (mem_divisorSupport.2 hi)⟩
  have hγ : ∀ b ∈ B, ∀ i ∈ divisorSupport ξ R, C.φ i (C.lift b) = b i :=
    fun b _ i hi => C.lift_spec b i (mem_divisorSupport.1 hi)
  ext a
  rw [saturation_eq_of_farkas C.Q C.φ (divisorSupport ξ R) hQ B C.lift hγ hb a, hN]
  constructor
  · intro h g hg
    have h1 := h _ (cast_mem_rationalCone hg)
    unfold weightedPairing at h1
    beta_reduce at h1
    exact_mod_cast h1
  · rintro h v ⟨c, hc, rfl⟩
    unfold weightedPairing
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun v hv => ?_
    have h1 : (0 : ℚ) ≤ ∑ i, (v i : ℚ) * (C.φ i a : ℚ) := by exact_mod_cast h v hv
    calc (0 : ℚ) ≤ c v * ∑ i, (v i : ℚ) * (C.φ i a : ℚ) := mul_nonneg (hc v) h1
      _ = ∑ i, c v * (v i : ℚ) * (C.φ i a : ℚ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

end

end Desingularization.WeakFactorization.ToricRealization
