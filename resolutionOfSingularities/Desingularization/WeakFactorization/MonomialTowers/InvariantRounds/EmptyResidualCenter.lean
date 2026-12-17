import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.EmptyResidualLocus
import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.BoundaryCasts
import Desingularization.SemistableReduction.SncBlowups.FacePointTranscendence
import Desingularization.SemistableReduction.LogChartAlgebra.BoundaryComponentValuation
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.SemistableReduction.BirationalAlgebra Classical

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem span_mono_ring {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R' S := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
  rw [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul a y _ hy =>
    have e : a • y = (⟨(a : K), h a.2⟩ : R') • y := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem span_subset_of_subset_span {R : Subalgebra k K} {S T : Set K} (h : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at h hx ⊢
  exact Submodule.span_le.mpr h hx

theorem ideal_subset_monomialHull {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} : II R ⊆ monomialHull π II R := by
  intro x hx
  unfold monomialHull
  exact Set.mem_iInter₂.mpr fun S hS => hS.2 hx

theorem ideal_eq_span_of_residual_empty {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) (hP : residualExponents P = ∅) :
    II R = _root_.Desingularization.LogRegularModels.spanIn R (⋃ (j : Fin P.coefficient') (_ : j ∈ hullIndices P), (fun a => monomial P.coordinates a * P.coordinates.y (P.unit j)) '' P.size j) := by
  have hres : P.initialSize = ∅ ∧ ∀ j ∉ hullIndices P, P.size j = ∅ := by
    unfold residualExponents at hP
    rw [Set.union_empty_iff] at hP
    refine ⟨hP.1, fun j hj => ?_⟩
    apply Set.eq_empty_of_forall_notMem
    intro a ha
    have : a ∈ ⋃ (j : Fin P.coefficient') (_ : j ∉ hullIndices P), P.size j :=
      Set.mem_iUnion₂.mpr ⟨j, hj, ha⟩
    rw [hP.2] at this
    exact this
  rw [P.presentation_eq, hres.1, Set.image_empty, Set.empty_union]
  congr 1
  ext x
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨j, a, ha, rfl⟩
    refine ⟨j, ?_, a, ha, rfl⟩
    by_contra hj
    rw [hres.2 j hj] at ha
    exact ha
  · rintro ⟨j, -, a, ha, rfl⟩
    exact ⟨j, a, ha, rfl⟩

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

private theorem exists_chart_of_mem_sncSpace {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X) :
    ∃ A, _root_.Desingularization.LogRegularModels.IsAffineChart A ∧ R ∈ _root_.Desingularization.LogRegularModels.spec A ∧ _root_.Desingularization.LogRegularModels.spec A ⊆ X :=
  (ChartProperties.normalVarietyProperties k).pt hX.is_variety hR

private theorem spanIn_subset_self {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx
  rw [SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul a y _ hy =>
    have e : a • y = (a : K) * y := rfl
    rw [e]
    exact R.mul_mem a.2 hy

private theorem mem_spanIn_one_of_mem {R : Subalgebra k K} {x : K} (hx : x ∈ R) : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {1} := by
  have e : (⟨x, hx⟩ : R) • (1 : K) = x := by
    change x * 1 = x
    exact mul_one x
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, ← e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

private theorem coherent_subset_self {X : _root_.Desingularization.LogRegularModels.Model k K} {π J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J) {R : Subalgebra k K}
    (hR : R ∈ X) : J R ⊆ R := by
  obtain ⟨A, hA, hRA, hAX⟩ := exists_chart_of_mem_sncSpace hX hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A hA hAX
  have hAR : A ≤ R := ((subalgebraSpectrumProperties k).spec_iff.1 hRA).2.1
  rw [hJS R hRA]
  exact spanIn_subset_self fun s hs => hAR (hSA hs)

theorem monomialHull_subset {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II) {R : Subalgebra k K}
    (hR : R ∈ X) : monomialHull π II R ⊆ R := by
  have hsub : ∀ {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J → J R ⊆ R :=
    fun hJ => coherent_subset_self hX hJ hR
  have h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
    refine ⟨R.one_mem, one_ne_zero, fun x hx => ⟨hsub hX.is_ideal hx, 0, ?_⟩⟩
    rw [pow_zero]
    exact mem_spanIn_one_of_mem R.one_mem
  have hII : II R ⊆ _root_.Desingularization.LogRegularModels.spanIn R {1} :=
    fun x hx => mem_spanIn_one_of_mem (hsub hII hx)
  intro x hx
  unfold monomialHull at hx
  have hx1 : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {1} :=
    Set.mem_iInter₂.mp hx {1} ⟨Set.singleton_subset_iff.mpr h1, hII⟩
  exact spanIn_subset_self (Set.singleton_subset_iff.mpr R.one_mem) hx1

theorem span_subset_nonunits {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X) {T : Set K}
    (hT : T ⊆ _root_.Desingularization.LogRegularModels.nonUnits R) : _root_.Desingularization.LogRegularModels.spanIn R T ⊆ _root_.Desingularization.LogRegularModels.nonUnits R := by
  have hpt : IsPoint R := by
    obtain ⟨A, hA, hRA, -⟩ := exists_chart_of_mem_sncSpace hX hR
    exact ⟨A, hA, hRA⟩
  have hloc := ((subalgebraSpectrumProperties k).pt hpt).1
  intro x hx
  rw [← (subalgebraSpectrumProperties k).nonU_add hloc]
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
  exact Submodule.span_mono hT hx

theorem one_mem_emptyResidualCenter_iff {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} {R : Subalgebra k K} :
    (1 : K) ∈ emptyResidualCenter X π II ρ₀ R ↔ ∀ R' ∈ X, R ≤ R' → R' ∉ emptyResidualLocus X π II ρ₀ := by
  unfold emptyResidualCenter
  constructor
  · rintro ⟨-, h⟩ R' hR' hle hZ
    have h1 := h R' hR' hle hZ
    unfold _root_.Desingularization.LogRegularModels.nonUnits at h1
    exact h1.2 ⟨R'.one_mem, one_ne_zero, by rw [inv_one]; exact R'.one_mem⟩
  · intro h
    exact ⟨R.one_mem, fun R' hR' hle hZ => absurd hZ (h R' hR' hle)⟩

theorem mem_emptyResidualLocus_of_le (hZc : EmptyResidualLocusClosed k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (hin : RoundInput X π II ρ₀)
    {R R' : Subalgebra k K} (hR : R ∈ X) (hle : R ≤ R') (hR' : R' ∈ emptyResidualLocus X π II ρ₀) : R ∈ emptyResidualLocus X π II ρ₀ := by
  by_contra hRZ
  have hR'X : R' ∈ X := by
    unfold emptyResidualLocus at hR'
    exact hR'.1
  have hU := hZc K X π II ρ₀ hin
  unfold _root_.Desingularization.LogRegularModels.IsOpenSubspace at hU
  obtain ⟨A, -, hRA, hAU⟩ := hU.2 R ⟨hR, hRZ⟩
  have hR'R : R' ∈ _root_.Desingularization.LogRegularModels.spec R :=
    ((ChartProperties.normalVarietyProperties k).gen hin.1.is_variety hR).2 ⟨hR'X, hle⟩
  have hR'A := (subalgebraSpectrumProperties k).trans hRA hR'R
  obtain ⟨-, hnot⟩ := hAU hR'A
  exact hnot hR'

theorem one_notMem_emptyResidualCenter_iff (hZc : EmptyResidualLocusClosed k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (hin : RoundInput X π II ρ₀)
    {R : Subalgebra k K} (hR : R ∈ X) : (1 : K) ∉ emptyResidualCenter X π II ρ₀ R ↔ R ∈ emptyResidualLocus X π II ρ₀ := by
  rw [one_mem_emptyResidualCenter_iff]
  push Not
  constructor
  · rintro ⟨R', -, hle, hZ⟩
    exact mem_emptyResidualLocus_of_le hZc hin hR hle hZ
  · intro hZ
    exact ⟨R, hR, le_rfl, hZ⟩

theorem emptyResidualCenter_eq_span_of_presentation (hZg : EmptyResidualLocusDescription k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (hin : RoundInput X π II ρ₀)
    {R : Subalgebra k K} (hZ : R ∈ emptyResidualLocus X π II ρ₀) (P : LogMonomialPresentation π II R) (hP : residualExponents P = ∅) :
    emptyResidualCenter X π II ρ₀ R = _root_.Desingularization.LogRegularModels.spanIn R ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P) := by
  have hRX : R ∈ X := by
    unfold emptyResidualLocus at hZ
    exact hZ.1
  have hpt : IsPoint R := by
    obtain ⟨A, hA, hRA, -⟩ := exists_chart_of_mem_sncSpace hin.1 hRX
    exact ⟨A, hA, hRA⟩
  let B : Finset (Fin P.coordinates.c) := Finset.image P.unit (Set.toFinite (hullIndices P)).toFinset
  have hB : P.coordinates.y '' (B : Set (Fin P.coordinates.c)) =
      (fun j => P.coordinates.y (P.unit j)) '' hullIndices P := by
    simp only [B, Finset.coe_image, Set.Finite.coe_toFinset, Set.image_image]
  obtain ⟨ξ, hξ, hcl, -⟩ :=
    _root_.Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.exists_face_point_trdeg_eq
      (LogCharts.LogChartProperties.dimensionFormulaAtPoint k) P.coordinates hpt P.snc ∅ B
  rw [Finset.coe_empty, Set.image_empty, Set.empty_union, hB] at hcl
  have hgen : ξ ∈ X ∧ R ≤ ξ :=
    ((ChartProperties.normalVarietyProperties k).gen hin.1.is_variety hRX).1 hξ
  have hdesc := hZg K X π II ρ₀ hin R hZ P hP
  ext f
  constructor
  · intro hf
    unfold emptyResidualCenter at hf
    obtain ⟨hfR, hfn⟩ := hf
    have hξZ : ξ ∈ emptyResidualLocus X π II ρ₀ := by
      refine (hdesc ξ hgen.1 hgen.2).2 fun j hj => ?_
      have hy : P.coordinates.y (P.unit j) ∈
          _root_.Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R := by
        rw [hcl]
        exact Submodule.subset_span ⟨j, hj, rfl⟩
      exact hy.2 hgen.2
    have hfc : f ∈ _root_.Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R :=
      ⟨hfR, fun _ => hfn ξ hgen.1 hgen.2 hξZ⟩
    rwa [hcl] at hfc
  · intro hf
    have hfc : f ∈ _root_.Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R := by
      rw [hcl]
      exact hf
    refine ⟨hfc.1, fun R' hR'X hle hR'Z => ?_⟩
    have hy := (hdesc R' hR'X hle).1 hR'Z
    refine span_subset_nonunits hin.1 hR'X ?_ (span_mono_ring hle _ hf)
    rintro _ ⟨j, hj, rfl⟩
    exact hy j hj

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
