import Desingularization.LogResolution.RegularSystemMonomials.PrincipalStages
import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel
import Desingularization.LogResolution.RegularSystemMonomials.Transversalization
import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.PrincipalizationByProductIdeals
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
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
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

namespace TransverseCutSteps
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ (R : Set K)) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ (R : Set K) := by
  intro x hx
  have h1 : Submodule.span (↥R) S ≤ (1 : Submodule (↥R) K) := by
    rw [Submodule.span_le]
    intro y hy
    exact Submodule.mem_one.mpr ⟨⟨y, hS hy⟩, rfl⟩
  obtain ⟨y, rfl⟩ := Submodule.mem_one.mp (h1 hx)
  exact y.2

private theorem subset_spanIn' {R : Subalgebra k K} {S : Set K} : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R S :=
  Submodule.subset_span

private theorem spanIn_spanIn' {R : Subalgebra k K} {S : Set K} :
    _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.spanIn R S := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

private theorem spanIn_eq_of_subsets {R : Subalgebra k K} {A B : Set K}
    (hA : A ⊆ _root_.Desingularization.LogRegularModels.spanIn R B) (hB : B ⊆ _root_.Desingularization.LogRegularModels.spanIn R A) :
    _root_.Desingularization.LogRegularModels.spanIn R A = _root_.Desingularization.LogRegularModels.spanIn R B := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at *
  exact congrArg (fun N : Submodule (↥R) K => (N : Set K))
    (le_antisymm (Submodule.span_le.mpr hA) (Submodule.span_le.mpr hB))

private theorem coe_eq_spanIn_one (R : Subalgebra k K) : (R : Set K) = _root_.Desingularization.LogRegularModels.spanIn R {1} := by
  apply Set.Subset.antisymm
  · intro x hx
    refine Submodule.mem_span_singleton.mpr ⟨⟨x, hx⟩, ?_⟩
    first
      | rfl
      | rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
  · exact spanIn_subset_of_subset (Set.singleton_subset_iff.mpr R.one_mem)

private theorem isTransverseCut_of_eq {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ R : Subalgebra k K} {c : ℕ}
    (h : π R = π' R) (H : IsTransverseCut π ξ R c) : IsTransverseCut π' ξ R c := by
  unfold IsTransverseCut at *
  rw [← h]
  exact H

private theorem isRegularWithNormalCrossings_of_eq {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (h : π R = π' R) (H : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R) :
    _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π' R := by
  unfold _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings at *
  rw [← h]
  exact H

private theorem monomials_eq_of_eq {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (h : π R = π' R) : _root_.Desingularization.LogRegularModels.monomials π R = _root_.Desingularization.LogRegularModels.monomials π' R := by
  unfold _root_.Desingularization.LogRegularModels.monomials
  rw [h]

theorem isOpenSubspace_self (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) : _root_.Desingularization.LogRegularModels.IsOpenSubspace W W := by
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  refine ⟨subset_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hWs, Set.mem_iUnion₂] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hs A hA, hRA, fun x hx => ?_⟩
  rw [hWs, Set.mem_iUnion₂]
  exact ⟨A, hA, hx⟩

theorem hasCenter_of_dominates {w : Desingularization.LogRegularModels.SeminormPoint k K} {R S : Subalgebra k K} (hw : w.HasCenter S) (hd : _root_.Desingularization.LogRegularModels.Dominates S R) :
    w.HasCenter R := by
  obtain ⟨hSw, hv⟩ := hw
  obtain ⟨hRS, hnu⟩ := hd
  refine ⟨le_trans hRS hSw, fun f hf => ⟨(hv f (hRS hf)).1, ?_⟩⟩
  constructor
  · intro hlt hunit
    have hS : _root_.Desingularization.LogRegularModels.IsUnitIn S f := ⟨hRS hunit.1, hunit.2.1, hRS hunit.2.2⟩
    exact ((hv f (hRS hf)).2.mp hlt) hS
  · intro hnot
    have hmem : f ∈ _root_.Desingularization.LogRegularModels.nonUnits S := hnu ⟨hf, hnot⟩
    exact (hv f (hRS hf)).2.mpr hmem.2

theorem one_mem_prodIdeals {R : Subalgebra k K} :
    ∀ Js : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K), (∀ J ∈ Js, (1 : K) ∈ J R) → (1 : K) ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.prodIdeals Js R := by
  intro Js
  induction Js with
  | nil =>
    intro _
    show (1 : K) ∈ (R : Set K)
    exact R.one_mem
  | cons J Js ih =>
    intro h
    show (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ J R, ∃ b ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.prodIdeals Js R, f = a * b}
    apply subset_spanIn'
    exact ⟨1, h J (List.mem_cons_self ..), 1, ih (fun J' hJ' => h J' (List.mem_cons_of_mem _ hJ')), (one_mul 1).symm⟩

theorem prodIdeals_subset {R : Subalgebra k K} :
    ∀ Js : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K), (∀ J ∈ Js, J R ⊆ R) → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.prodIdeals Js R ⊆ R := by
  intro Js
  induction Js with
  | nil =>
    intro _
    exact subset_rfl
  | cons J Js ih =>
    intro h
    show _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ J R, ∃ b ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.prodIdeals Js R, f = a * b} ⊆ R
    apply spanIn_subset_of_subset
    rintro f ⟨a, ha, b, hb, rfl⟩
    exact R.mul_mem (h J (List.mem_cons_self ..) ha)
      (ih (fun J' hJ' => h J' (List.mem_cons_of_mem _ hJ')) hb)

theorem spanIn_mulIdeal_of_one_mem_right {R : Subalgebra k K} {I J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : J R ⊆ R) (h1 : (1 : K) ∈ J R) :
    _root_.Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.BallPresentations.mulIdeal I J R) = _root_.Desingularization.LogRegularModels.spanIn R (I R) := by
  show _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b}) = _
  rw [spanIn_spanIn']
  apply spanIn_eq_of_subsets
  · rintro f ⟨a, ha, b, hb, rfl⟩
    have hmem : a ∈ _root_.Desingularization.LogRegularModels.spanIn R (I R) := subset_spanIn' ha
    have hsm : (⟨b, hJ hb⟩ : ↥R) • a ∈ Submodule.span (↥R) (I R) := Submodule.smul_mem _ _ hmem
    have heq : (⟨b, hJ hb⟩ : ↥R) • a = a * b := by
      exact mul_comm b a
    rw [heq] at hsm
    exact hsm
  · intro a ha
    exact subset_spanIn' ⟨a, ha, 1, h1, (mul_one a).symm⟩

theorem spanIn_mulIdeal_of_one_mem_left {R : Subalgebra k K} {I J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hI : I R ⊆ R) (h1 : (1 : K) ∈ I R) :
    _root_.Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.BallPresentations.mulIdeal I J R) = _root_.Desingularization.LogRegularModels.spanIn R (J R) := by
  show _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b}) = _
  rw [spanIn_spanIn']
  apply spanIn_eq_of_subsets
  · rintro f ⟨a, ha, b, hb, rfl⟩
    have hmem : b ∈ _root_.Desingularization.LogRegularModels.spanIn R (J R) := subset_spanIn' hb
    have hsm : (⟨a, hI ha⟩ : ↥R) • b ∈ Submodule.span (↥R) (J R) := Submodule.smul_mem _ _ hmem
    have heq : (⟨a, hI ha⟩ : ↥R) • b = a * b := by
      rfl
    rw [heq] at hsm
    exact hsm
  · intro b hb
    exact subset_spanIn' ⟨1, h1, b, hb, (one_mul b).symm⟩

theorem spanIn_union_congr {R : Subalgebra k K} {A A' B : Set K} (h : _root_.Desingularization.LogRegularModels.spanIn R A = _root_.Desingularization.LogRegularModels.spanIn R A') :
    _root_.Desingularization.LogRegularModels.spanIn R (A ∪ B) = _root_.Desingularization.LogRegularModels.spanIn R (A' ∪ B) := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at *
  have h' : Submodule.span (↥R) A = Submodule.span (↥R) A' := SetLike.coe_injective h
  rw [Submodule.span_union, Submodule.span_union, h']

theorem spanIn_prodIdeals_centerIdeals {h : ℕ} (ξ : Fin h → Subalgebra k K) (i : Fin h) {R : Subalgebra k K}
    (hj : ∀ j, R ≤ ξ j → j = i) :
    ∀ L : List (Fin h), L.Nodup →
      (i ∈ L → _root_.Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.prodIdeals (L.map fun j => Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (ξ j)) R) = _root_.Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (ξ i) R)) ∧
      (i ∉ L → (1 : K) ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.prodIdeals (L.map fun j => Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (ξ j)) R) := by
  have hsub : ∀ j, Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (ξ j) R ⊆ (R : Set K) := fun j f hf => hf.1
  have hone : ∀ j, j ≠ i → (1 : K) ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (ξ j) R := fun j hne =>
    And.intro R.one_mem (fun hle => absurd (hj j hle) hne)
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨fun hi => by simp at hi, fun _ => ?_⟩
    show (1 : K) ∈ (R : Set K)
    exact R.one_mem
  | cons j L ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    obtain ⟨hjL, hnd⟩ := hnd
    have ih' := ih hnd
    have hsubL : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.prodIdeals (L.map fun j => Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (ξ j)) R ⊆ R := by
      apply prodIdeals_subset
      intro J hJ
      obtain ⟨j', -, rfl⟩ := List.mem_map.mp hJ
      exact hsub j'
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · show _root_.Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (ξ j)) (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.prodIdeals (L.map fun j => Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (ξ j))) R) = _
      by_cases hji : j = i
      · subst hji
        exact spanIn_mulIdeal_of_one_mem_right hsubL (ih'.2 hjL)
      · have hiL : i ∈ L := by
          rcases List.mem_cons.mp hi with h | h
          · exact absurd h.symm hji
          · exact h
        rw [spanIn_mulIdeal_of_one_mem_left (hsub j) (hone j hji)]
        exact ih'.1 hiL
    · apply one_mem_prodIdeals
      intro J hJ
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hJ
      exact hone j' (fun h => hi (h ▸ hj'))

end TransverseCutSteps

open TransverseCutSteps in
theorem normalCrossingsTransverseCut_of_steps (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hE : Desingularization.SemistableReduction.Cubes.LocalRefinementUpToDim k n) (hTF : Desingularization.LogResolution.RegularSystemMonomials.TrivialFrameOfStage k) (hSU : Desingularization.LogResolution.RegularSystemMonomials.StageNormalizedBlowup k) (hC : Desingularization.LogResolution.RegularSystemMonomials.NormalizedBlowupCompClosed k) (hD : Desingularization.LogResolution.RegularSystemMonomials.DilatationPreservesTransverseCut k) (hTL : Desingularization.LogResolution.RegularSystemMonomials.TransverseCutOfLocalBlowup k) (hES : Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSncModel k) (hLB : Desingularization.SemistableReduction.Cubes.LocalLogBlowupProperties k) : Desingularization.LogResolution.RegularSystemMonomials.NormalCrossingsTransverseCut k n := by
  intro K _ _ X π h ξ c htr hP hξX hξtop hξπ hsep hcut
  have NVP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have CIP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  have SSP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have NBP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupProperties k
  have IMS := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.isModelSelf k
  have hXn : _root_.Desingularization.LogRegularModels.IsNormalVariety X := hP.isNormalVariety
  have hπc : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X π := hP.isCoherentIdeal
  obtain ⟨P, hP_def⟩ : ∃ P : _root_.Desingularization.LogRegularModels.IdealSheaf k K,
      P = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.prodIdeals ((List.finRange h).map fun j => Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (ξ j)) := ⟨_, rfl⟩
  have hPc : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X P := by
    rw [hP_def]
    apply Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.isIdealSheaf_prodIdeals CIP
    intro J hJ
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hJ
    exact (CIP.closure hXn (hξX j) (hξtop j)).1
  obtain ⟨a, ha_def⟩ : ∃ a : _root_.Desingularization.LogRegularModels.IdealSheaf k K,
      a = fun R => _root_.Desingularization.LogRegularModels.spanIn R (P R ∪ π R) := ⟨_, rfl⟩
  have haR : ∀ R, a R = _root_.Desingularization.LogRegularModels.spanIn R (P R ∪ π R) := fun R => by rw [ha_def]
  have hac : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X a := by
    rw [ha_def]
    exact (CIP.ops hPc hπc).2.1
  have haone : OneMemOfOneMem X π a := by
    intro R _ h1
    rw [haR]
    exact subset_spanIn' (Or.inr h1)
  have hLies : LiesOver (_root_.Desingularization.LogRegularModels.normalizedBlowup X a) X := by
    intro R' hR'
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hR'
    exact ⟨R, hR, hd⟩
  obtain ⟨hSUa, hSUb, -, -, hSUe, -, hSUg⟩ := hSU K X π a hXn hπc hP.good_of_one_mem hac haone
  have hP1 : PrincipalStage (_root_.Desingularization.LogRegularModels.normalizedBlowup X a) (_root_.Desingularization.LogRegularModels.pullback X π) := hSUa (hSUb hP.isPrincipalAt)
  have hX1n := hP1.isNormalVariety
  have hπ1c := hP1.isCoherentIdeal
  have hpt1 : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X a, IsPoint R := by
    intro R hR
    obtain ⟨A, hA, hRA, -⟩ := NVP.pt hX1n hR
    exact ⟨A, hA, hRA⟩
  have key : ∀ R ∈ X, ∀ i, R ≤ ξ i → ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X a, _root_.Desingularization.LogRegularModels.Dominates R' R →
      _root_.Desingularization.LogRegularModels.IsLogRegular (_root_.Desingularization.LogRegularModels.pullback X π) R' ∧
        (R' ≤ ξ i → IsTransverseCut (_root_.Desingularization.LogRegularModels.pullback X π) (ξ i) R' (c i) ∧
          _root_.Desingularization.LogRegularModels.pullback X a R' ⊆ _root_.Desingularization.LogRegularModels.pullback X π R') := by
    intro R hR i hRi R' hR' hd
    obtain ⟨g, hg⟩ := hP.isPrincipalAt R hR
    have hξR : ξ i ∈ _root_.Desingularization.LogRegularModels.spec R := (NVP.gen hXn hR).mpr ⟨hξX i, hRi⟩
    have hπξ : π (ξ i) = _root_.Desingularization.LogRegularModels.spanIn (ξ i) (π R) := CIP.gen hXn hπc hR (hξX i) hRi
    have hπR : π R ⊆ (R : Set K) := (CIP.at_pt (isOpenSubspace_self NVP hXn) hπc hR).1
    have hgR : g ∈ R := hπR (by rw [hg]; exact subset_spanIn' (Set.mem_singleton g))
    have h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn (ξ i) {g} := by
      have h1' := hξπ i
      rw [hπξ, hg, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.spanIn_spanIn_of_le hRi] at h1'
      exact h1'
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp h1
    have hxg : (x : K) * g = 1 := hx
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hxg
      exact zero_ne_one hxg
    have hgu : _root_.Desingularization.LogRegularModels.IsUnitIn (ξ i) g := by
      refine ⟨hRi hgR, hg0, ?_⟩
      rw [← eq_inv_of_mul_eq_one_left hxg]
      exact x.2
    have hj : ∀ j, R ≤ ξ j → j = i := fun j hj => hsep R hR j i hj hRi
    have hprod := (spanIn_prodIdeals_centerIdeals ξ i hj (List.finRange h) (List.nodup_finRange h)).1
      (List.mem_finRange i)
    have haR' : a R = _root_.Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (ξ i) R ∪ π R) := by
      rw [haR, hP_def]
      exact spanIn_union_congr hprod
    exact hD K X π a (ξ i) R R' (c i) g hXn hπc hac hR hξR hg0 hg hgu haR' (hcut i R hR hRi) hR' hd
  have hξX1 : ∀ i, ξ i ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X a := fun i =>
    (hSUe (ξ i) (c i) ⟨hξX i, hξπ i, fun R hR hRξ _ => hcut i R hR hRξ⟩).1
  obtain ⟨F, pp, hFX, hFπ, hdim, hst1, hst2, -⟩ := hTF K (_root_.Desingularization.LogRegularModels.normalizedBlowup X a) (_root_.Desingularization.LogRegularModels.pullback X π) n hP1 htr
  let B : Desingularization.SemistableReduction.Cubes.LocalizedFrame k :=
    { K := K, j := 0, F := F, c := Desingularization.SemistableReduction.SchemeModels.trivialChain F, pp := pp }
  have hOnec : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup X a) oneIdeal := (CIP.ops hπ1c hπ1c).2.2.2.2
  have hOneSt := hst1 oneIdeal hOnec (by intro R _ _; exact R.one_mem)
  have hσc : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup X a) (_root_.Desingularization.LogRegularModels.pullback X a) :=
    (CIP.pull_idl hXn (isOpenSubspace_self NVP hX1n) hLies hac).1
  have hσone : OneMemOfOneMem (_root_.Desingularization.LogRegularModels.normalizedBlowup X a) (_root_.Desingularization.LogRegularModels.pullback X π) (_root_.Desingularization.LogRegularModels.pullback X a) := by
    intro R' _ h1
    refine Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_mono ?_ h1
    rintro f ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, by rw [haR]; exact subset_spanIn' (Or.inr hf)⟩
  have hσst := hst1 _ hσc hσone
  have hσpr : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X a, IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X a) R' := by
    refine (NBP.over_iff hXn hac hpt1 hLies).mpr ?_
    intro R' hR'
    exact ⟨R', hR', le_rfl, subset_rfl⟩
  have hσpr' : ∀ R' ∈ F.X, IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X a) R' := by
    intro R' hR'
    rw [hFX] at hR'
    exact hσpr R' hR'
  have hcond : ∀ R' ∈ F.X, (1 : K) ∉ _root_.Desingularization.LogRegularModels.pullback X a R' →
      _root_.Desingularization.LogRegularModels.IsLogRegular F.π R' ∧ IsPrincipalAt oneIdeal R' := by
    intro R' hR' h1
    rw [hFX] at hR'
    rw [hFπ]
    have hR'c := hR'
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hR'c
    have haR1 : (1 : K) ∉ a R := fun h => h1 (subset_spanIn' ⟨R, hR, hd, h⟩)
    obtain ⟨i, hi⟩ : ∃ i, R ≤ ξ i := by
      by_contra hno'
      have hno : ∀ i, ¬ R ≤ ξ i := fun i hi => hno' ⟨i, hi⟩
      apply haR1
      rw [haR, hP_def]
      apply subset_spanIn'
      left
      apply one_mem_prodIdeals
      intro J hJ
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hJ
      exact And.intro R.one_mem (fun hle => absurd hle (hno j))
    exact ⟨(key R hR i hi R' hR' hd).1, ⟨1, coe_eq_spanIn_one R'⟩⟩
  obtain ⟨a', ha'st, ha'snc, ha'mono⟩ :=
    hES B oneIdeal (_root_.Desingularization.LogRegularModels.pullback X a) (hE B hdim) hOneSt ⟨hσst, hσpr'⟩ hcond
  have ha'adm : F.IsAdmissibleIdeal F.X a' := ha'st.1
  obtain ⟨ha'c, ha'one⟩ := hst2 a' ha'st
  have hsnc0 : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X a', _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R :=
    fun R hR => (ha'snc R hR).1
  have hmono0 : ∀ R ∈ F.X, _root_.Desingularization.LogRegularModels.pullback X a R ⊆ F.π R →
      _root_.Desingularization.LogRegularModels.IsMonomialIdeal F.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a') R := ha'mono
  obtain ⟨J₀, hJ₀adm, hJ₀eq⟩ := IMS K 0 F
  rw [hFX, hFπ] at hsnc0 hmono0
  obtain ⟨J'', hJc, hJone, hJeq⟩ := hC K X π a a' hXn hπc hac haone ha'c ha'one
  obtain ⟨hSU2a, hSU2b, -, -, -, -, -⟩ :=
    hSU K (_root_.Desingularization.LogRegularModels.normalizedBlowup X a) (_root_.Desingularization.LogRegularModels.pullback X π) a' hX1n hπ1c hP1.good_of_one_mem ha'c ha'one
  have hP2 := hSU2a (hSU2b hP1.isPrincipalAt)
  have hX2n := hP2.isNormalVariety
  have hpt2 : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup X a) a', IsPoint R := by
    intro R hR
    obtain ⟨A, hA, hRA, -⟩ := NVP.pt hX2n hR
    exact ⟨A, hA, hRA⟩
  have hloc2 : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup X a) a', IsLocalSubalgebra R := fun R hR => (SSP.pt (hpt2 R hR)).1
  refine ⟨J'', hJc, hJone, ?_, ?_⟩
  · intro R'' hR''
    rw [hJeq] at hR''
    have hR''c := hR''
    obtain ⟨R', hR', -, -, -, -, -, -, hd''⟩ := hR''c
    have heq : _root_.Desingularization.LogRegularModels.pullback (_root_.Desingularization.LogRegularModels.normalizedBlowup X a) (_root_.Desingularization.LogRegularModels.pullback X π) R'' = _root_.Desingularization.LogRegularModels.pullback X π R'' :=
      hSUg R'' (hloc2 R'' hR'') ⟨R', hR', hd''⟩
    exact isRegularWithNormalCrossings_of_eq heq (hsnc0 R'' hR'')
  · intro i R'' hR'' hR''ξ
    rw [hJeq] at hR''
    have hR''c := hR''
    obtain ⟨R', hR', -, -, -, -, -, -, hd''⟩ := hR''c
    have hR'c := hR'
    obtain ⟨R, hR, -, -, -, -, -, -, hd'⟩ := hR'c
    have hR'ξ : R' ≤ ξ i := le_trans hd''.1 hR''ξ
    have hRξ : R ≤ ξ i := le_trans hd'.1 hR'ξ
    obtain ⟨hcutR', hσsub⟩ := (key R hR i hRξ R' hR' hd').2 hR'ξ
    have hmonoR' := hmono0 R' hR' hσsub
    have hπ2R' : _root_.Desingularization.LogRegularModels.pullback (_root_.Desingularization.LogRegularModels.normalizedBlowup X a) (_root_.Desingularization.LogRegularModels.pullback X π) R' = _root_.Desingularization.LogRegularModels.pullback X π R' := CIP.pull_self hX1n hπ1c hR'
    obtain ⟨g, hg⟩ := hP1.isPrincipalAt R' hR'
    have hgR' : g ∈ R' := (CIP.at_pt (isOpenSubspace_self NVP hX1n) hπ1c hR').1
      (by rw [hg]; exact subset_spanIn' (Set.mem_singleton g))
    have hg0 : g ≠ 0 := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.ne_zero_of_pull_eq_spanIn_singleton hX1n hπ1c hR'
      ⟨le_rfl, subset_rfl⟩ (hπ2R'.trans hg)
    have hloc'' := hloc2 R'' hR''
    have hπ2R'' : _root_.Desingularization.LogRegularModels.pullback (_root_.Desingularization.LogRegularModels.normalizedBlowup X a) (_root_.Desingularization.LogRegularModels.pullback X π) R'' = _root_.Desingularization.LogRegularModels.spanIn R'' {g} := by
      rw [CIP.pull_at hX1n hR' hloc'' hd'', hg, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.spanIn_spanIn_of_le hd''.1]
    have hξR' : ξ i ∈ _root_.Desingularization.LogRegularModels.spec R' := (NVP.gen hX1n hR').mpr ⟨hξX1 i, hR'ξ⟩
    have hcut2 : IsTransverseCut (_root_.Desingularization.LogRegularModels.pullback (_root_.Desingularization.LogRegularModels.normalizedBlowup X a) (_root_.Desingularization.LogRegularModels.pullback X π)) (ξ i) R' (c i) :=
      isTransverseCut_of_eq hπ2R'.symm hcutR'
    obtain ⟨w, hwR, hwc⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ValuativeCriterion.exists_point_hasCenter (hpt2 R'' hR'')
    have hwc' : w.HasCenter R' := TransverseCutSteps.hasCenter_of_dominates hwc hd''
    have htopX := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.top_mem_of_isNormalVariety hXn
    have htopX1 := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.top_mem_of_isNormalVariety hX1n
    have h1top : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback X π ⊤ := by
      rw [CIP.pull_self hXn hπc htopX]
      obtain ⟨A, hA, htopA, hAX⟩ := NVP.pt hXn htopX
      obtain ⟨S, -, -, ⟨f0, hf0S, hf0⟩, hS⟩ := hπc A hA hAX
      rw [hS ⊤ htopA]
      exact Desingularization.SemistableReduction.SchemeModels.ValuationCenters.one_mem_spanIn_of_inv_mem
        (subset_spanIn' hf0S) hf0 Algebra.mem_top
    have htube : w ∈ F.tube F.X := by
      show w.R ∈ F.X ∧ (1 : K) ∈ F.π w.R ∧ ∃ R ∈ F.X, w.HasCenter R
      rw [hwR, hFX, hFπ]
      exact ⟨htopX1, h1top, R', hR', hwc'⟩
    have hR'F : R' ∈ F.X := by
      rw [hFX]
      exact hR'
    have hR'J₀ : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X J₀ := by
      rw [← hJ₀eq]
      exact hR'F
    have hcen1 : IsCenterOnNormalizedBlowup F J₀ w R' := ⟨hR'J₀, hwc'⟩
    have hcen2 : IsCenterOnNormalizedBlowup F a' w R'' := ⟨by rw [hFX]; exact hR'', hwc⟩
    have hTsub : Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a' R' ∩ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π) R' ⊆
        _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R' := by
      rw [hFX, hFπ, monomials_eq_of_eq hπ2R']
      exact Set.inter_subset_right
    have hIC : _root_.Desingularization.LogRegularModels.integralClosureIdeal R' (_root_.Desingularization.LogRegularModels.pullback F.X a' R') =
        _root_.Desingularization.LogRegularModels.integralClosureIdeal R'
          (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a' R' ∩ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π) R') := by
      have hspan := Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties.span_integralClosure_eq SSP (R := R') (I := a' R')
      have hspanT := Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties.span_integralClosure_eq SSP (R := R')
        (I := Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a' R' ∩ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π) R')
      have hm : Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a' R' = _root_.Desingularization.LogRegularModels.spanIn R'
          (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a' R' ∩ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π) R') := hmonoR'
      rw [hFX, CIP.pull_self hX1n ha'c hR', ← hspanT.2.1, ← hm]
      exact hspan.2.2.2.symm
    have hlb : IsLogBlowupPoint (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R' R'' :=
      hLB.mono hJ₀adm ha'adm htube hcen1 hcen2 hd'' hTsub hIC
    rw [hFX, hFπ] at hlb
    have hres := hTL K (_root_.Desingularization.LogRegularModels.pullback (_root_.Desingularization.LogRegularModels.normalizedBlowup X a) (_root_.Desingularization.LogRegularModels.pullback X π)) (ξ i) R' R'' (c i) g (hpt1 R' hR') (hpt2 R'' hR'')
      hξR' hgR' hg0 (hπ2R'.trans hg) hπ2R'' hcut2 hlb (hsnc0 R'' hR'') hR''ξ
    have heq : _root_.Desingularization.LogRegularModels.pullback (_root_.Desingularization.LogRegularModels.normalizedBlowup X a) (_root_.Desingularization.LogRegularModels.pullback X π) R'' = _root_.Desingularization.LogRegularModels.pullback X π R'' :=
      hSUg R'' hloc'' ⟨R', hR', hd''⟩
    exact isTransverseCut_of_eq heq hres

end Desingularization.LogResolution.RegularSystemMonomials
