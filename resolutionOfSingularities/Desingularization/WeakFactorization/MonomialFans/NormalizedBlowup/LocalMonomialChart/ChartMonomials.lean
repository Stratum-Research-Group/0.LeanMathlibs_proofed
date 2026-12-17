import Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup.LocalMonomialChart
import Desingularization.WeakFactorization.Principalization.IntrinsicExponents.ExponentBounds
import Desingularization.SemistableReduction.SncBlowups.LaurentMonomialFactorization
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
namespace Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

theorem laurentMonomial_add {K : Type*} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (a + b) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, zpow_add]

theorem laurentMonomial_zero {K : Type*} [Field K] {r : ℕ} (e : Fin r → Kˣ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e 0 = 1 := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
  simp

theorem laurentMonomial_ne_zero {K : Type*} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a ≠ 0 := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
  exact Units.ne_zero _

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

noncomputable def LocalMonomialChart.monomial {R : Subalgebra k K} (L : LocalMonomialChart X D ξ R) (c : Fin m → ℤ) : K :=
  Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L.chart.e (fun l => c (L.index l))

variable {R : Subalgebra k K} (L : LocalMonomialChart X D ξ R)

theorem LocalMonomialChart.monomial_add (c d : Fin m → ℤ) : L.monomial (c + d) = L.monomial c * L.monomial d := by
  exact laurentMonomial_add L.chart.e (fun l => c (L.index l)) (fun l => d (L.index l))

theorem LocalMonomialChart.monomial_zero : L.monomial 0 = 1 := by
  exact laurentMonomial_zero L.chart.e

theorem LocalMonomialChart.monomial_ne_zero (c : Fin m → ℤ) : L.monomial c ≠ 0 := by
  exact laurentMonomial_ne_zero L.chart.e _

theorem LocalMonomialChart.monomial_neg (c : Fin m → ℤ) : L.monomial (-c) = (L.monomial c)⁻¹ := by
  have h : L.monomial (-c) * L.monomial c = 1 := by
    rw [← L.monomial_add, neg_add_cancel, L.monomial_zero]
  exact eq_inv_of_mul_eq_one_left h

theorem LocalMonomialChart.monomial_sub (c d : Fin m → ℤ) : L.monomial (c - d) = L.monomial c / L.monomial d := by
  rw [sub_eq_add_neg, L.monomial_add, L.monomial_neg, div_eq_mul_inv]

theorem LocalMonomialChart.monomial_nsmul (n : ℕ) (c : Fin m → ℤ) : L.monomial (n • c) = L.monomial c ^ n := by
  induction n with
  | zero => rw [zero_smul, L.monomial_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, L.monomial_add, ih, pow_succ]

theorem isPoint_of_mem (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hR : R ∈ X) : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := by
  obtain ⟨hN, -, -, -, -, -⟩ := hX
  obtain ⟨⟨s, -, -, hs, hXs⟩, -⟩ := hN
  rw [hXs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA⟩

theorem pullback_subset (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hR : R ∈ X) : _root_.Desingularization.LogRegularModels.pullback X D R ⊆ R := by
  rw [pullback_eq_of_snc hX hR]
  obtain ⟨hN, hC, -, -, -, -⟩ := hX
  obtain ⟨⟨s, -, -, hs, hXs⟩, -⟩ := hN
  have hR' := hR
  rw [hXs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  obtain ⟨S, -, hSA, -, hDS⟩ := hC A (hs A hA) (by rw [hXs]; exact Set.subset_biUnion_of_mem hA)
  rw [hDS R hRA]
  obtain ⟨p, -, rfl⟩ := hRA
  have hAR : (A : Set K) ⊆ _root_.Desingularization.LogRegularModels.localizationAt A p :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  intro x hx
  have hx' : x ∈ Submodule.span (_root_.Desingularization.LogRegularModels.localizationAt A p) S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hAR (hSA hy)
  | zero => exact Subalgebra.zero_mem _
  | add y z _ _ hy hz => exact Subalgebra.add_mem _ hy hz
  | smul r y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact Subalgebra.mul_mem _ r.2 hy

theorem monomials_pullback (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hR : R ∈ X) : _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X D) R = _root_.Desingularization.LogRegularModels.monomials D R := by
  unfold _root_.Desingularization.LogRegularModels.monomials
  rw [pullback_eq_of_snc hX hR]

theorem LocalMonomialChart.monomial_mem_monomials (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hR : R ∈ X) {c : Fin m → ℤ} (hc : ∀ i ∈ componentIndices ξ R, 0 ≤ c i) :
    L.monomial c ∈ _root_.Desingularization.LogRegularModels.monomials D R := by
  have hpt := isPoint_of_mem hX hR
  have hsub := pullback_subset hX hR
  rw [← monomials_pullback hX hR]
  have ha : (fun l => c (L.index l)) ∈ L.chart.Q :=
    (L.mem_chartMonoid_iff _).2 fun l => hc _ (L.index_mem_componentIndices l)
  exact (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monoidMonomialsAreMonomial
    k K _ R hpt hsub L.chart _ ha).1

theorem LocalMonomialChart.monomial_mem (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hR : R ∈ X) {c : Fin m → ℤ} (hc : ∀ i ∈ componentIndices ξ R, 0 ≤ c i) :
    L.monomial c ∈ R := by
  exact (L.monomial_mem_monomials hX hR hc).1

theorem LocalMonomialChart.order_monomial {c : Fin m → ℤ} {i : Fin m} (hi : i ∈ componentIndices ξ R) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) (L.monomial c) = c i := by
  obtain ⟨l, rfl⟩ := L.index_surjective i hi
  exact L.order_laurentMonomial_index l _

theorem LocalMonomialChart.exponentVector_monomial {c : Fin m → ℤ} (hc : SupportedIn (componentIndices ξ R) c) : exponentVector D ξ (componentIndices ξ R) (L.monomial c) = c := by
  funext i
  by_cases hi : i ∈ componentIndices ξ R
  · rw [exponentVector_of_mem hi, L.order_monomial hi]
  · rw [hc i hi]
    unfold exponentVector
    simp [hi]

private theorem isUnitIn_mul_iff_of_isUnitIn {ζ : Subalgebra k K} {u y : K}
    (hu : _root_.Desingularization.LogRegularModels.IsUnitIn ζ u) :
    _root_.Desingularization.LogRegularModels.IsUnitIn ζ (u * y) ↔ _root_.Desingularization.LogRegularModels.IsUnitIn ζ y := by
  obtain ⟨hu1, hu0, hu2⟩ := hu
  constructor
  · rintro ⟨h1, h0, h2⟩
    have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
    refine ⟨?_, hy0, ?_⟩
    · have e : u⁻¹ * (u * y) = y := by rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
      rw [← e]
      exact ζ.mul_mem hu2 h1
    · have e : u * (u * y)⁻¹ = y⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
      rw [← e]
      exact ζ.mul_mem hu1 h2
  · rintro ⟨h1, h0, h2⟩
    refine ⟨ζ.mul_mem hu1 h1, mul_ne_zero hu0 h0, ?_⟩
    rw [mul_inv]
    exact ζ.mul_mem hu2 h2

theorem order_unit_mul {ζ : Subalgebra k K} (hRζ : R ≤ ζ) {u : K} (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R u) (x : K) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D ζ (u * x) = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D ζ x := by
  have hu' : _root_.Desingularization.LogRegularModels.IsUnitIn ζ u := by
    obtain ⟨h1, h0, h2⟩ := hu
    exact ⟨hRζ h1, h0, hRζ h2⟩
  have key : ∀ (g : K) (n : ℤ), _root_.Desingularization.LogRegularModels.IsUnitIn ζ (u * x / g ^ n) ↔
      _root_.Desingularization.LogRegularModels.IsUnitIn ζ (x / g ^ n) := by
    intro g n
    rw [mul_div_assoc]
    exact isUnitIn_mul_iff_of_isUnitIn hu'
  have hdite : ∀ (P Q : ℤ → Prop) (dP : Decidable (∃ n, P n)) (dQ : Decidable (∃ n, Q n)), P = Q →
      @dite ℤ (∃ n, P n) dP (fun h => h.choose) (fun _ => 0) =
        @dite ℤ (∃ n, Q n) dQ (fun h => h.choose) (fun _ => 0) := by
    rintro P Q dP dQ rfl
    rw [Subsingleton.elim dP dQ]
  unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord
  exact hdite _ _ _ _ (funext fun n => by simp only [key])

theorem LocalMonomialChart.monomial_form (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hR : R ∈ X) {a : K} (ha : a ∈ _root_.Desingularization.LogRegularModels.monomials D R) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (a / L.monomial (exponentVector D ξ (componentIndices ξ R) a)) ∧ ∀ i, 0 ≤ exponentVector D ξ (componentIndices ξ R) a i := by
  have hpt := isPoint_of_mem hX hR
  have ha' : a ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X D) R := by
    rw [monomials_pullback hX hR]
    exact ha
  obtain ⟨b, hbQ, hu⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial
      k K _ R hpt L.chart a ha'
  have hb0 := (L.mem_chartMonoid_iff b).1 hbQ
  have key : ∀ l, exponentVector D ξ (componentIndices ξ R) a (L.index l) = b l := by
    intro l
    rw [exponentVector_of_mem (L.index_mem_componentIndices l)]
    have hRζ : R ≤ ξ (L.index l) := mem_componentIndices.1 (L.index_mem_componentIndices l)
    have hsplit : a = (a / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L.chart.e b) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L.chart.e b := by
      rw [div_mul_cancel₀]
      exact laurentMonomial_ne_zero _ _
    rw [hsplit, order_unit_mul hRζ hu, L.order_laurentMonomial_index]
  have hmono : L.monomial (exponentVector D ξ (componentIndices ξ R) a) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial L.chart.e b := by
    unfold LocalMonomialChart.monomial
    congr 1
    funext l
    exact key l
  refine ⟨by rw [hmono]; exact hu, fun i => ?_⟩
  by_cases hi : i ∈ componentIndices ξ R
  · obtain ⟨l, rfl⟩ := L.index_surjective i hi
    rw [key]
    exact hb0 l
  · unfold exponentVector
    simp [hi]

theorem LocalMonomialChart.exists_le_of_monomial_mem_span (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hR : R ∈ X) (G : Set (Fin m → ℤ)) (hG : ∀ γ ∈ G, ∀ i, 0 ≤ γ i)
    {c : Fin m → ℤ} (hc : ∀ i, 0 ≤ c i) (h : L.monomial c ∈ _root_.Desingularization.LogRegularModels.spanIn R (L.monomial '' G)) :
    ∃ γ ∈ G, ∀ i ∈ componentIndices ξ R, γ i ≤ c i := by
  have hpt := isPoint_of_mem hX hR
  have hmon : ∀ γ : Fin m → ℤ, (∀ i, 0 ≤ γ i) →
      L.monomial γ = MonomialTowers.monomial L.chart (fun l => (γ (L.index l)).toNat) := by
    intro γ hγ
    unfold LocalMonomialChart.monomial MonomialTowers.monomial Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    dsimp only
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hγ (L.index l))
    rw [hn, Units.val_zpow_eq_zpow_val, zpow_natCast, Int.toNat_natCast]
  have hset : L.monomial '' G = MonomialTowers.monomial L.chart ''
      ((fun γ : Fin m → ℤ => fun l => (γ (L.index l)).toNat) '' G) := by
    ext x
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨_, ⟨γ, hγ, rfl⟩, (hmon γ (hG γ hγ)).symm⟩
    · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
      exact ⟨γ, hγ, hmon γ (hG γ hγ)⟩
  rw [hset, hmon c hc] at h
  obtain ⟨b, ⟨γ, hγ, rfl⟩, hb⟩ :=
    Principalization.IntrinsicExponents.exists_exponent_le_of_mem_spanIn_monomials hpt L.chart
      L.mem_chartMonoid_iff _ _ h
  refine ⟨γ, hγ, fun i hi => ?_⟩
  obtain ⟨l, rfl⟩ := L.index_surjective i hi
  have h1 := hb l
  have h2 := hG γ hγ (L.index l)
  have h3 := hc (L.index l)
  simp only at h1
  omega

end
end Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
