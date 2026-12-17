import Desingularization.WeakFactorization.ToroidalFans.ToricModelRealization
import Desingularization.WeakFactorization.StarSubdivision.RayComponentDictionary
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

section
variable {K : Type u} [Field K] {r : ℕ}

def unitMonomial (e : Fin r → Kˣ) (a : Fin r → ℤ) : Kˣ := ∏ l, e l ^ a l

theorem coe_unitMonomial (e : Fin r → Kˣ) (a : Fin r → ℤ) : ((unitMonomial e a : Kˣ) : K) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a := rfl

theorem unitMonomial_zero (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by
  simp [unitMonomial]

theorem unitMonomial_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  simp [unitMonomial, zpow_add, Finset.prod_mul_distrib]

theorem unitMonomial_zsmul (e : Fin r → Kˣ) (n : ℤ) (a : Fin r → ℤ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  simp only [unitMonomial, Pi.smul_apply, smul_eq_mul, zpow_mul', Finset.prod_zpow]

theorem unitMonomial_sum {ι : Type*} (e : Fin r → Kˣ) (s : Finset ι) (f : ι → Fin r → ℤ) :
    unitMonomial e (∑ i ∈ s, f i) = ∏ i ∈ s, unitMonomial e (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [unitMonomial_zero]
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.prod_insert hi, unitMonomial_add, ih]

end

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K} {R : Subalgebra k K}

theorem exists_chart_exponent_of_monomial [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) (C : MonomialChart X D ξ R) {a : K} (ha : a ∈ _root_.Desingularization.LogRegularModels.monomials D R) :
    ∃ α ∈ C.Q, _root_.Desingularization.LogRegularModels.IsUnitIn R (a / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e α) ∧ ∀ i, R ≤ ξ i → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a = C.φ i α := by
  have hR : R ∈ X := C.spec_subset C.mem_spec
  have ha' : a ∈ _root_.Desingularization.LogRegularModels.monomials
      (_root_.Desingularization.LogRegularModels.pullback X D) R := by
    rw [monomials_pullback_eq hS hR]
    exact ha
  obtain ⟨α, hαQ, hu⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals.exists_isU_div_laurentMonomial
      (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k)
      (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k)
      C.isLogChart C.mem_spec ha'
  refine ⟨α, hαQ, hu, fun i hi => ?_⟩
  have hL : laurentMonomial C.e α ∈ _root_.Desingularization.LogRegularModels.monomials D R :=
    MonomialChart.monomial_mem_monomials hS C C.mem_spec hαQ
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hu
  obtain ⟨hu1, -, hu3⟩ := hu
  have h1 := (div_mem_iff_order_le hS hR hL ha).1 hu1 i hi
  have h2 := (div_mem_iff_order_le hS hR ha hL).1 (by rw [← inv_div]; exact hu3) i hi
  rw [← C.order_e i hi α]
  exact le_antisymm h2 h1

end Desingularization.WeakFactorization.ToricRealization

namespace Desingularization.WeakFactorization.ToroidalFans
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization ToricRealization

universe u

theorem coordinates_at_points (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : StarSubdivision.ExistsDivisorCoordinates k := by
  unfold StarSubdivision.ExistsDivisorCoordinates
  intro K _ _ X D m ξ hS R₀ hR₀
  classical
  obtain ⟨C⟩ := nonempty_monomialChart hS hR₀
  set v : Fin m → Fin C.r → ℤ := fun i => if R₀ ≤ ξ i then C.lift (Pi.single i 1) else 0 with hvdef
  have hv : ∀ i j, R₀ ≤ ξ j → C.φ j (v i) = if i = j then 1 else 0 := by
    intro i j hj
    by_cases hi : R₀ ≤ ξ i
    · rw [hvdef]
      simp only [if_pos hi]
      rw [C.lift_spec _ j hj]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, Ne.symm hij]
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      rw [hvdef]
      simp [hi, hij]
  refine ⟨fun i => unitMonomial C.e (v i), ?_, ?_, ?_, ?_⟩
  · intro i hi
    show ((unitMonomial C.e (v i) : Kˣ) : K) = 1
    rw [hvdef]
    simp [hi, unitMonomial_zero]
  · intro i
    show ((unitMonomial C.e (v i) : Kˣ) : K) ∈ _
    rw [coe_unitMonomial]
    by_cases hi : R₀ ≤ ξ i
    · rw [hvdef]
      simp only [if_pos hi]
      exact MonomialChart.monomial_mem_monomials hS C C.mem_spec
        (C.lift_mem (fun l => by by_cases h : l = i <;> simp [h]))
    · rw [hvdef]
      simp only [if_neg hi]
      exact MonomialChart.monomial_mem_monomials hS C C.mem_spec C.Q.zero_mem
  · intro i j hj
    show ord D (ξ j) ((unitMonomial C.e (v i) : Kˣ) : K) = _
    rw [coe_unitMonomial, C.order_e j hj, hv i j hj]
  · intro a ha
    obtain ⟨α, hαQ, hu, hord⟩ := exists_chart_exponent_of_monomial hS C ha
    have hβ : (∑ i, (if R₀ ≤ ξ i then ord D (ξ i) a else 0) • v i) = α := by
      have h0 := C.inj ((∑ i, (if R₀ ≤ ξ i then ord D (ξ i) a else 0) • v i) - α) (fun j hj => by
        have hvj : ∀ i, C.φ j (v i) = if i = j then 1 else 0 := fun i => hv i j hj
        rw [map_sub, map_sum]
        have hs : ∑ i, C.φ j ((if R₀ ≤ ξ i then ord D (ξ i) a else 0) • v i) = ord D (ξ j) a := by
          simp only [map_zsmul, hvj, smul_eq_mul]
          simp [hj]
        rw [hs, hord j hj, sub_self])
      exact sub_eq_zero.1 h0
    have hL : laurentMonomial (fun i => unitMonomial C.e (v i))
        (fun i => if R₀ ≤ ξ i then ord D (ξ i) a else 0) = laurentMonomial C.e α := by
      rw [← hβ, ← coe_unitMonomial C.e, unitMonomial_sum]
      show ((∏ i, unitMonomial C.e (v i) ^ (if R₀ ≤ ξ i then ord D (ξ i) a else 0) : Kˣ) : K) =
        ((∏ i, unitMonomial C.e ((if R₀ ≤ ξ i then ord D (ξ i) a else 0) • v i) : Kˣ) : K)
      simp only [unitMonomial_zsmul]
    rw [hL]
    exact hu

end Desingularization.WeakFactorization.ToroidalFans

namespace Desingularization.WeakFactorization.ToricRealization
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization Desingularization.WeakFactorization.ToroidalFans

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

theorem exists_combinatorial_setup_of_refinement [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) {Δ₀ Δ : RegularFan m} (hfan : IsFanOf X ξ Δ₀)
    (hRef : Δ.IsRefinement Δ₀) (hP : Δ.IsProjectiveOver Δ₀) :
    ∃ B : Finset (Fin m → ℤ), (∀ b ∈ B, ∀ i, 0 ≤ b i) ∧ CombinatorialCondition Δ ξ X B ∧ B.Nonempty := by
  classical
  have hgen : ∀ σ₀ ∈ Δ₀.cones, ∃ S, σ₀ = coordGenerators S := by
    intro σ₀ hσ₀
    obtain ⟨R, -, rfl⟩ := (hfan σ₀).1 hσ₀
    exact ⟨divisorSupport ξ R, localCone_eq ξ R⟩
  obtain ⟨B, hBnn, hB⟩ := exists_combinatorial_generators Δ₀ Δ hgen hRef hP
  have hmem : ∀ R ∈ X, coordGenerators (divisorSupport ξ R) ∈ Δ₀.cones :=
    fun R hR => (hfan _).2 ⟨R, hR, (localCone_eq ξ R).symm⟩
  by_cases hX : ∃ R, R ∈ X
  · obtain ⟨R₁, hR₁⟩ := hX
    obtain ⟨h0, -, h2⟩ := hB _ (hmem R₁ hR₁)
    have hempty : rationalCone (∅ : Finset (Fin m → ℤ)) ⊆ coordOrthant (divisorSupport ξ R₁) := by
      intro x hx
      obtain ⟨c, -, rfl⟩ := hx
      simp [coordOrthant]
    obtain ⟨τ, -, -, -, b, hb, -⟩ := h2 ∅ h0 hempty
    refine ⟨B, hBnn, ?_, ⟨b, hb⟩⟩
    intro R hR
    obtain ⟨-, h1', h2'⟩ := hB _ (hmem R hR)
    exact ⟨h1', h2'⟩
  · refine ⟨{0}, by simp, ?_, ⟨0, Finset.mem_singleton_self 0⟩⟩
    intro R hR
    exact absurd ⟨R, hR⟩ hX

end Desingularization.WeakFactorization.ToricRealization

namespace Desingularization.WeakFactorization.ToroidalFans
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization ToricRealization

universe u

theorem fan_model_dictionary (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : StarSubdivision.RayComponentDictionary k := by
  unfold StarSubdivision.RayComponentDictionary
  intro K _ _ X D m ξ Δ₀ Δ hS hfan hRef hP R₀ hR₀ σ hσ hσcone R' hR' hDom
  classical
  obtain ⟨B, hBnn, hCC, hBne⟩ := exists_combinatorial_setup_of_refinement hS hfan hRef hP
  have hB2 := (hCC R₀ hR₀).2
  obtain ⟨C⟩ := nonempty_monomialChart hS hR₀
  have hσo : rationalCone σ ⊆ coordOrthant (divisorSupport ξ R₀) := by
    rw [← cone_localCone]
    exact hσcone
  obtain ⟨τ, hτ, hστ, hcard, hτo, M, hM, hlog, hsub, hR'τ, hR'σ⟩ :=
    chart_of_toric hS Δ hBnn hB2 C hσ hσo hR' hDom
  have hV : toricModel X D ξ Δ = _root_.Desingularization.LogRegularModels.normalizedBlowup X (monomialIdeal D ξ B) :=
    toricModel_eq_normalizedBlowup hS Δ hBnn hCC
  have hgood : IsGoodModelOver X D (toricModel X D ξ Δ) := by
    rw [hV]
    exact LocalToricStructure.isGoodModelOver_normalizedBlowup (local_toric_charts_of_field k) K X D X _
      (goodSet_self hS) (isIdeal_monomialIdeal hS B hBnn hBne) (isMonomialIdeal_monomialIdeal_pullback hS B)
  have hsub' : _root_.Desingularization.LogRegularModels.spec (chartAlgebra C τ) ⊆ toricModel X D ξ Δ := by
    rw [hV]
    exact hsub
  have hvanτ : ∀ g ∈ τ, ∀ i, ¬ R₀ ≤ ξ i → g i = 0 := generator_vanish_off_support hτo
  have hvanσ : ∀ g ∈ σ, ∀ i, ¬ R₀ ≤ ξ i → g i = 0 := generator_vanish_off_support hσo
  have hray : ∀ ζ ∈ components (toricModel X D ξ Δ) (_root_.Desingularization.LogRegularModels.pullback X D) R',
      ∃ g ∈ σ, ∀ a : Fin C.r → ℤ,
        ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ (laurentMonomial C.e a) = ∑ i, g i * C.φ i a := by
    intro ζ hζ
    obtain ⟨g, hgτ, hunit, hord⟩ := component_ray hS Δ C hτ hcard hτo hgood hM hlog hsub' hR'τ ζ hζ
    refine ⟨g, ?_, hord⟩
    by_contra hgσ
    obtain ⟨d, hd⟩ := exists_chart_dual C Δ hτ hvanτ g
    have hdM : d ∈ M := by
      rw [← SetLike.mem_coe, hM]
      simp only [coneExponents, Set.mem_ofPred_eq]
      intro h hh
      rw [hd h hh]
      split_ifs <;> norm_num
    have hne : ∀ h ∈ σ, h ≠ g := fun h hh e => hgσ (e ▸ hh)
    have hdσ : d ∈ coneExponents C σ := by
      simp only [coneExponents, Set.mem_ofPred_eq]
      intro h hh
      rw [hd h (hστ hh), if_neg (hne h hh)]
    have hndσ : -d ∈ coneExponents C σ := by
      simp only [coneExponents, Set.mem_ofPred_eq]
      intro h hh
      have e1 : ∑ i, h i * C.φ i (-d) = -(∑ i, h i * C.φ i d) := by
        simp [map_neg, Finset.sum_neg_distrib]
      rw [e1, hd h (hστ hh), if_neg (hne h hh)]
      norm_num
    have hle : chartAlgebra C σ ≤ R' := PrincipalMonomialIdeals.le_of_mem_spec hR'σ
    have hu : _root_.Desingularization.LogRegularModels.IsUnitIn R' (laurentMonomial C.e d) :=
      isUnit_monomial_of_mem C hle (monomial_mem_chartAlgebra C hdσ) (monomial_mem_chartAlgebra C hndσ)
    have h1 := hunit d hdM hu
    rw [hd g hgτ, if_pos rfl] at h1
    exact one_ne_zero h1
  obtain ⟨hR₀R', -⟩ := hDom
  refine ⟨fun ζ hζ => ?_, fun ζ₁ hζ₁ ζ₂ hζ₂ g hg h₁ h₂ => ?_⟩
  · obtain ⟨g, hgσ, hord⟩ := hray ζ hζ
    refine ⟨g, hgσ, fun a ha => ?_⟩
    obtain ⟨α, -, hu, hordα⟩ := exists_chart_exponent_of_monomial hS C ha
    obtain ⟨-, hR'ζ, -⟩ := hζ
    have hζle : R₀ ≤ ζ := le_trans hR₀R' hR'ζ
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hu
    obtain ⟨hu1, hu2, hu3⟩ := hu
    have huζ : _root_.Desingularization.LogRegularModels.IsUnitIn ζ (a / laurentMonomial C.e α) := by
      unfold _root_.Desingularization.LogRegularModels.IsUnitIn
      exact ⟨hζle hu1, hu2, hζle hu3⟩
    have hL0 : laurentMonomial C.e α ≠ 0 := StarSubdivision.laurent_monomial_ne_zero C.e α
    calc ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ a
        = ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ
            ((a / laurentMonomial C.e α) * laurentMonomial C.e α) := by
          rw [div_mul_cancel₀ _ hL0]
      _ = ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ (laurentMonomial C.e α) :=
          MonomialGenerators.ord_unit_mul huζ _
      _ = ∑ i, g i * C.φ i α := hord α
      _ = ∑ i, g i * ord D (ξ i) a :=
          sum_mul_eq_of_vanish C (hvanσ g hgσ) α (fun i => ord D (ξ i) a) (fun i hi => (hordα i hi).symm)
  · obtain ⟨g₁, -, hord₁⟩ := hray ζ₁ hζ₁
    obtain ⟨g₂, -, hord₂⟩ := hray ζ₂ hζ₂
    have hQ : ∀ a ∈ C.Q, ∑ i, g₁ i * C.φ i a = ∑ i, g₂ i * C.φ i a := by
      intro a haQ
      have hmon := MonomialChart.monomial_mem_monomials hS C C.mem_spec haQ
      rw [← hord₁, ← hord₂, h₁ _ hmon, h₂ _ hmon]
    have hall : ∀ a : Fin C.r → ℤ, ∑ i, g₁ i * C.φ i a = ∑ i, g₂ i * C.φ i a := by
      intro a
      have hb : C.lift (fun i => |C.φ i a|) ∈ C.Q := C.lift_mem (fun i => abs_nonneg _)
      have hab : a + C.lift (fun i => |C.φ i a|) ∈ C.Q := by
        rw [C.mem_Q]
        intro i hi
        rw [map_add, C.lift_spec _ i hi]
        linarith [neg_abs_le (C.φ i a)]
      have e1 := hQ _ hab
      have e2 := hQ _ hb
      simp only [map_add, mul_add, Finset.sum_add_distrib] at e1
      linarith
    have hfac := (chart_components k) K X D (toricModel X D ξ Δ) (chartAlgebra C τ) C.r C.c C.d C.e M C.y C.W C.a₀
      hgood hlog hsub' R' hR'τ
    exact hfac.2.2.1 ζ₁ hζ₁ ζ₂ hζ₂ (fun a => by rw [hord₁, hord₂, hall])

end Desingularization.WeakFactorization.ToroidalFans
