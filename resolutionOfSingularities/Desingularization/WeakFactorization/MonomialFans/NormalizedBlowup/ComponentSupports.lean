import Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup.LocalMonomialChart.ChartMonomials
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

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

theorem localCone_eq_unitVectors (R : Subalgebra k K) : Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R = unitVectors (componentIndices ξ R) := by
  classical
  ext v
  simp only [Desingularization.WeakFactorization.ToroidalFans.coneAt, unitVectors, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, mem_componentIndices]

theorem isStratum_congr {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ζ : Subalgebra k K} (h : π ζ = π' ζ) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint π ζ ↔ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint π' ζ := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint,
    _root_.Desingularization.LogRegularModels.IsLogRegular, _root_.Desingularization.LogRegularModels.monomials, h]

theorem exists_stratum_of_subset (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) {T : Finset (Fin m)} (hT : T ⊆ componentIndices ξ R) :
    ∃ η ∈ X, R ≤ η ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint D η ∧ componentIndices ξ η = T := by
  classical
  obtain ⟨L⟩ := nonempty_localMonomialChart hX hR
  
  let c : Fin m → ℤ := fun i => if i ∈ T then 0 else 1
  have hc : ∀ i ∈ componentIndices ξ R, 0 ≤ c i := fun i _ => by
    simp only [c]; split_ifs <;> norm_num
  have hmD := L.monomial_mem_monomials hX hR hc
  have hm : L.monomial c ∈ _root_.Desingularization.LogRegularModels.monomials
      (_root_.Desingularization.LogRegularModels.pullback X D) R := by
    rw [monomials_pullback hX hR]; exact hmD
  obtain ⟨η, hηX, hRη, hηs, -, hiff⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.exists_stratumPoint_le_iff_ord_eq_zero k
      (subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k) (ChartProperties.idealSheafAxioms k)
      (LogChartProperties.existsLogChartNearPoint k)
      (SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k)
      (LogChartProperties.monomialDivisorUnitTimesMonomial k) (LogChartProperties.monoidMonomialsAreMonomial k)
      (LogChartProperties.logChartFaceGeneralization k)
      (SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.radicalOfFaceComplementIsPrime k)
      K X D X (goodSet_self_of_snc hX) R hR (L.monomial c) hm
  
  have key : ∀ i ∈ componentIndices ξ R, (η ≤ ξ i ↔ c i = 0) := by
    intro i hi
    have hξX : ξ i ∈ X := (hX.components.2.1 i).1
    have hmem : ξ i ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components X
        (_root_.Desingularization.LogRegularModels.pullback X D) R := by
      refine ⟨hξX, mem_componentIndices.mp hi, ?_⟩
      exact (isComponent_congr (pullback_eq_of_snc hX hξX).symm).mp (hX.components.2.1 i).2
    rw [hiff _ hmem, order_congr (pullback_eq_of_snc hX hξX), L.order_monomial hi]
  refine ⟨η, hηX, hRη, (isStratum_congr (pullback_eq_of_snc hX hηX)).mp hηs, ?_⟩
  ext i
  rw [mem_componentIndices]
  constructor
  · intro hi
    have hiR : i ∈ componentIndices ξ R := mem_componentIndices.mpr (le_trans hRη hi)
    have h0 := (key i hiR).mp hi
    by_contra hnT
    simp only [c, if_neg hnT] at h0
    exact one_ne_zero h0
  · intro hiT
    exact (key i (hT hiT)).mpr (by simp only [c, if_pos hiT])

theorem stratum_eq_of_componentIndices_eq (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {η η' : Subalgebra k K} (hη : η ∈ X) (hη' : η' ∈ X)
    (hs : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint D η) (hs' : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint D η') (h : componentIndices ξ η = componentIndices ξ η') : η = η' := by
  apply hX.simplicial η hη η' hη' hs hs'
  rw [localCone_eq_unitVectors, localCone_eq_unitVectors, h]

open Classical in
noncomputable def stratumGenericPoint (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Fin m → Subalgebra k K) (S : Finset (Fin m)) :
    Subalgebra k K :=
  if h : ∃ η, η ∈ X ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint D η ∧ componentIndices ξ η = S then h.choose else ⊤

theorem stratumGenericPoint_spec (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) {T : Finset (Fin m)} (hT : T ⊆ componentIndices ξ R) :
    stratumGenericPoint X D ξ T ∈ X ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint D (stratumGenericPoint X D ξ T) ∧ componentIndices ξ (stratumGenericPoint X D ξ T) = T ∧ R ≤ stratumGenericPoint X D ξ T := by
  obtain ⟨η, hηX, hRη, hηs, hηT⟩ := exists_stratum_of_subset hX hR hT
  have hex : ∃ η, η ∈ X ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint D η ∧
      componentIndices ξ η = T := ⟨η, hηX, hηs, hηT⟩
  have hdef : stratumGenericPoint X D ξ T = hex.choose := by
    unfold stratumGenericPoint
    rw [dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  rw [hdef]
  refine ⟨h1, h2, h3, ?_⟩
  have heq : hex.choose = η := stratum_eq_of_componentIndices_eq hX h1 hηX h2 hηs (h3.trans hηT.symm)
  rw [heq]
  exact hRη

open Classical in
noncomputable def componentSupports (X : _root_.Desingularization.LogRegularModels.Model k K) (ξ : Fin m → Subalgebra k K) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun S => ∃ R ∈ X, componentIndices ξ R = S)

theorem mem_componentSupports {S : Finset (Fin m)} : S ∈ componentSupports X ξ ↔ ∃ R ∈ X, componentIndices ξ R = S := by
  classical
  unfold componentSupports
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem componentSupports_downward_closed (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {S : Finset (Fin m)} (hS : S ∈ componentSupports X ξ) {T : Finset (Fin m)}
    (hT : T ⊆ S) : T ∈ componentSupports X ξ := by
  obtain ⟨R, hR, hRS⟩ := mem_componentSupports.mp hS
  obtain ⟨η, hηX, -, -, hηT⟩ := exists_stratum_of_subset hX hR (hRS ▸ hT)
  exact mem_componentSupports.mpr ⟨η, hηX, hηT⟩

end
end Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
