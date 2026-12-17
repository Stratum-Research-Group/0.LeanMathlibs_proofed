import Desingularization.WeakFactorization.StarSubdivision.DivisorCoordinates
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
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.StarSubdivision
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

section
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem local_toric_charts : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.LocalToricStructure k := by
  exact ToricProperties.localToricStructure k (LogCharts.LogChartProperties.existsLogChartNearPoint k)
    (SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k)
    (LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k)
    (LogCharts.LogChartProperties.noFreeParametersOnStratum k)
    (SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.radicalOfFaceComplementIsPrime k)
    (LogCharts.LogChartProperties.unitMonomialExponentMemUnitFaceGroup k)
    (LogCharts.LogChartProperties.sncIffMonoidFree k)
    (SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logBlowupPointReparametrization k)

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) : A ≤ R := by
  exact Localizations.le_of_mem_spec h

theorem isLocal_of_mem_spec {A R : Subalgebra k K} (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  exact (Localizations.mem_spec_iff.mp h).1

theorem pullback_eq (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) : _root_.Desingularization.LogRegularModels.pullback X D R = D R := by
  obtain ⟨⟨s, -, -, hsA, hXs⟩, -⟩ := hS.1
  have hR' : R ∈ ⋃ A ∈ s, _root_.Desingularization.LogRegularModels.spec A := hXs ▸ hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.mp hR'
  have hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
    rw [hXs]
    exact Set.subset_biUnion_of_mem hA
  rw [LogCharts.NormalizedBlowupCharts.pull_eq_spanIn_of_dominates (subalgebraSpectrumProperties k) hS.1 hR
    (isLocal_of_mem_spec hRA) (Localizations.dominates_refl R) D]
  obtain ⟨S, -, -, -, hDS⟩ := hS.2 A (hsA A hA) hAX
  rw [hDS R hRA]
  simp only [_root_.Desingularization.LogRegularModels.spanIn, Submodule.span_eq]

theorem monomials_pullback_eq (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) : _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X D) R = _root_.Desingularization.LogRegularModels.monomials D R := by
  ext a
  simp only [_root_.Desingularization.LogRegularModels.monomials, Set.mem_ofPred_eq, pullback_eq hS hR]

theorem goodSet_self (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X D X := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver
  refine ⟨hS.1, hS.2, hS.1, fun R hR => ⟨R, hR, Localizations.dominates_refl R⟩, fun R hR => ?_⟩
  obtain ⟨C, -⟩ := hS.4 R hR
  unfold _root_.Desingularization.LogRegularModels.IsLogRegular
  rw [pullback_eq hS hR]
  exact ⟨C⟩

structure AdmissibleModel (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (V : _root_.Desingularization.LogRegularModels.Model k K) : Prop where
  isVariety : _root_.Desingularization.LogRegularModels.IsNormalVariety V
  goodSet : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X D V
  reg : IsRegularSpace V
  isIdeal_pullback : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V (_root_.Desingularization.LogRegularModels.pullback X D)

theorem admissibleModel_toricModel (hR : _root_.Desingularization.WeakFactorization.ToroidalFans.ToricModelRealization k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {Δ₀ Δ : RegularFan m} (hF : _root_.Desingularization.WeakFactorization.ToroidalFans.IsFanOf X ξ Δ₀)
    (hr : Δ.IsRefinement Δ₀) (hp : Δ.IsProjectiveOver Δ₀) : AdmissibleModel X D (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) := by
  obtain ⟨KK, hKK, hmon, heq, hreg⟩ := hR K X D m ξ Δ₀ Δ hS hF hr hp
  have hgood : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X D
      (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) := by
    rw [heq]
    refine (local_toric_charts k).isGoodModelOver_normalizedBlowup K X D X KK (goodSet_self hS) hKK
      (fun R hR => ?_)
    have h := hmon R hR
    unfold _root_.Desingularization.LogRegularModels.IsMonomialIdeal at h ⊢
    rwa [monomials_pullback_eq hS hR]
  exact ⟨hgood.2.2.1, hgood, hreg,
    isIdealSheaf_pullback (ChartProperties.idealSheafAxioms k) (ChartProperties.normalVarietyProperties k) hgood⟩

structure ChartWitness (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Fin m → Subalgebra k K) (Δ : RegularFan m) (R₀ : Subalgebra k K)
    (σ : Finset (Fin m → ℤ)) (R' : Subalgebra k K) : Prop where
  mem : R₀ ∈ X
  cone_mem : σ ∈ Δ.cones
  cone_subset : rationalCone σ ⊆ rationalCone (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R₀)
  mem_spec_adjoin : R' ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((R₀ : Set K) ∪ _root_.Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R₀ σ))
  dominates : _root_.Desingularization.LogRegularModels.Dominates R' R₀

theorem mem_toricModel_iff {Δ : RegularFan m} {R' : Subalgebra k K} :
    R' ∈ _root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ ↔ ∃ R₀ σ, ChartWitness X D ξ Δ R₀ σ R' := by
  simp only [_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨R₀, h0, σ, hσ, h1, h2, h3⟩
    exact ⟨R₀, σ, ⟨h0, hσ, h1, h2, h3⟩⟩
  · rintro ⟨R₀, σ, w⟩
    exact ⟨R₀, w.mem, σ, w.cone_mem, w.cone_subset, w.mem_spec_adjoin, w.dominates⟩

theorem ChartWitness.isLocal {Δ : RegularFan m} {R₀ : Subalgebra k K} {σ : Finset (Fin m → ℤ)} {R' : Subalgebra k K}
    (w : ChartWitness X D ξ Δ R₀ σ R') : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := by
  exact isLocal_of_mem_spec w.mem_spec_adjoin

theorem ChartWitness.laurent_monomial_mem (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {Δ : RegularFan m} {R₀ : Subalgebra k K} {σ : Finset (Fin m → ℤ)}
    {R' : Subalgebra k K} (w : ChartWitness X D ξ Δ R₀ σ R') {x : Fin m → Kˣ} (hx : DivisorCoordinates X D ξ R₀ x) (χ : Fin m → ℤ)
    (hχ : ∀ v ∈ σ, 0 ≤ pairing χ v) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ ∈ R' := by
  exact le_of_mem_spec w.mem_spec_adjoin
    (Algebra.subset_adjoin (Or.inr (laurent_monomial_mem_dual_monomials hS w.mem hx w.cone_subset χ hχ)))

theorem mem_pullback_monomials_of_dominates (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R₀ R' : Subalgebra k K} (hR₀ : R₀ ∈ X) (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R')
    (hdom : _root_.Desingularization.LogRegularModels.Dominates R' R₀) {a : K} (ha : a ∈ _root_.Desingularization.LogRegularModels.monomials D R₀) : a ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X D) R' := by
  obtain ⟨haR, ha0, hrad⟩ := ha
  have haR' : a ∈ R' := hdom.1 haR
  refine ⟨haR', ha0, ?_⟩
  rw [LogCharts.NormalizedBlowupCharts.pull_eq_spanIn_of_dominates (subalgebraSpectrumProperties k) hS.1 hR₀ hloc hdom D]
  refine OrderLattices.spanIn_subset_radical haR' (fun f hf => ?_)
  obtain ⟨hfR, n, hn⟩ := hrad hf
  refine ⟨hdom.1 hfR, n, ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
  refine Submodule.mem_span_singleton.mpr ⟨⟨r, hdom.1 r.2⟩, ?_⟩
  rw [← hr, Subalgebra.smul_def, Subalgebra.smul_def]

theorem radical_subset_of_mem_span {R : Subalgebra k K} {x y : K} (h : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {y}) : _root_.Desingularization.LogRegularModels.radical R {x} ⊆ _root_.Desingularization.LogRegularModels.radical R {y} := by
  exact SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.radical_subset_of_mem_spanIn h

open Classical in
noncomputable def supportIndicator (ξ : Fin m → Subalgebra k K) (R₀ : Subalgebra k K) : Fin m → ℤ :=
  fun i => if R₀ ≤ ξ i then 1 else 0

theorem laurent_monomial_mem_pullback_monomials (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R₀ R' : Subalgebra k K} (hR₀ : R₀ ∈ X) (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R')
    (hdom : _root_.Desingularization.LogRegularModels.Dominates R' R₀) {x : Fin m → Kˣ} (hx : DivisorCoordinates X D ξ R₀ x) {χ : Fin m → ℤ}
    (h1 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ ∈ R') (h2 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (supportIndicator ξ R₀ - χ) ∈ R') : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X D) R' := by
  have hprod : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (supportIndicator ξ R₀) =
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ *
        Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (supportIndicator ξ R₀ - χ) := by
    rw [laurent_monomial_eq_prod, laurent_monomial_eq_prod, laurent_monomial_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_add₀ (Units.ne_zero (x i))]
    congr 1
    simp
  have hnn : ∀ i, 0 ≤ supportIndicator ξ R₀ i := fun i => by
    unfold supportIndicator
    split_ifs <;> norm_num
  obtain ⟨-, -, hrad⟩ := mem_pullback_monomials_of_dominates hS hR₀ hloc hdom
    (laurent_monomial_mem_monomials hS hR₀ hx hnn)
  have hspan : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (supportIndicator ξ R₀) ∈
      _root_.Desingularization.LogRegularModels.spanIn R'
        {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ} := by
    refine Submodule.mem_span_singleton.mpr ⟨⟨_, h2⟩, ?_⟩
    rw [hprod, mul_comm]
    rfl
  refine ⟨h1, ?_, fun f hf => radical_subset_of_mem_span hspan (hrad hf)⟩
  rw [laurent_monomial_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (Units.ne_zero _)

theorem one_le_pairing_supportIndicator {R₀ : Subalgebra k K} {σ : Finset (Fin m → ℤ)} (hσ : rationalCone σ ⊆ rationalCone (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R₀))
    {v : Fin m → ℤ} (hv : v ∈ σ) (hv0 : v ≠ 0) : 1 ≤ pairing (supportIndicator ξ R₀) v := by
  have hvQ : (fun i => (v i : ℚ)) ∈ rationalCone σ := by
    refine ⟨fun w => if w = v then 1 else 0, fun w => by
      dsimp only
      split_ifs <;> norm_num, ?_⟩
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', if_pos hv]
  obtain ⟨a, ha0, hsum⟩ := hσ hvQ
  have hcoord : ∀ j, (v j : ℚ) = ∑ w ∈ _root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R₀, a w * (w j : ℚ) := by
    intro j
    have := congrFun hsum j
    simpa [Finset.sum_apply] using this
  have hmem : ∀ w ∈ _root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R₀,
      ∃ i, R₀ ≤ ξ i ∧ w = Pi.single i 1 := by
    intro w hw
    rw [_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt, Finset.mem_image] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    refine ⟨i, ?_, rfl⟩
    simpa using hi
  have hnonneg : ∀ j, 0 ≤ v j := by
    intro j
    have h : (0 : ℚ) ≤ v j := by
      rw [hcoord j]
      refine Finset.sum_nonneg fun w hw => mul_nonneg (ha0 w) ?_
      obtain ⟨i, -, rfl⟩ := hmem w hw
      by_cases hij : j = i
      · subst hij; simp
      · simp [Pi.single_apply, hij]
    exact_mod_cast h
  have hzero : ∀ j, ¬ R₀ ≤ ξ j → v j = 0 := by
    intro j hj
    have h : (v j : ℚ) = 0 := by
      rw [hcoord j]
      refine Finset.sum_eq_zero fun w hw => ?_
      obtain ⟨i, hi, rfl⟩ := hmem w hw
      have hij : j ≠ i := fun h => hj (h ▸ hi)
      simp [Pi.single_apply, hij]
    exact_mod_cast h
  have hpair : pairing (supportIndicator ξ R₀) v = ∑ j, v j := by
    rw [pairing]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold supportIndicator
    split_ifs with hj
    · simp
    · simp [hzero j hj]
  rw [hpair]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
  have hj1 : 1 ≤ v j := by
    have := hnonneg j
    simp only [Pi.zero_apply] at hj
    omega
  exact hj1.trans (Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ j))

end
end Desingularization.WeakFactorization.StarSubdivision
