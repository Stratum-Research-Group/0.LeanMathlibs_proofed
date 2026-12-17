import Desingularization.LogResolution.RegularSystemMonomials.PrincipalStages
import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel
import Desingularization.LogResolution.RegularSystemMonomials.Transversalization
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.PrincipalizationByProductIdeals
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
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem sepc_le_or_le {R' : Subalgebra k K} (hloc : IsLocalSubalgebra R')
    {A B : Submodule (↥R') K} {g : K} (h : A ⊔ B = Submodule.span (↥R') {g}) : A ≤ B ∨ B ≤ A := by
  by_cases g0 : g = 0
  · left
    have hAB : A ⊔ B = ⊥ := by rw [h, g0]; simp
    have : A = ⊥ := le_bot_iff.mp (hAB ▸ le_sup_left)
    rw [this]; exact bot_le
  have hg : g ∈ A ⊔ B := h ▸ Submodule.mem_span_singleton_self g
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hg
  have ha' : a ∈ Submodule.span (↥R') {g} := h ▸ Submodule.mem_sup_left ha
  have hb' : b ∈ Submodule.span (↥R') {g} := h ▸ Submodule.mem_sup_right hb
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp ha'
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp hb'
  rw [Subalgebra.smul_def, smul_eq_mul] at hu hv
  have huv : (u : K) + (v : K) = 1 := by
    have : ((u : K) + (v : K)) * g = 1 * g := by rw [add_mul, hu, hv, hab, one_mul]
    exact mul_right_cancel₀ g0 this
  rcases hloc (u : K) u.2 with hU | hU
  · right
    obtain ⟨_, hu0, hui⟩ := hU
    have hgA : g ∈ A := by
      have : (⟨(u : K)⁻¹, hui⟩ : ↥R') • a ∈ A := A.smul_mem _ ha
      rw [Subalgebra.smul_def, smul_eq_mul] at this
      simpa [← hu, ← mul_assoc, inv_mul_cancel₀ hu0] using this
    calc B ≤ A ⊔ B := le_sup_right
      _ = Submodule.span (↥R') {g} := h
      _ ≤ A := (Submodule.span_singleton_le_iff_mem g A).mpr hgA
  · left
    have hvv : (1 : K) - (u : K) = (v : K) := by rw [← huv]; ring
    rw [hvv] at hU
    obtain ⟨_, hv0, hvi⟩ := hU
    have hgB : g ∈ B := by
      have : (⟨(v : K)⁻¹, hvi⟩ : ↥R') • b ∈ B := B.smul_mem _ hb
      rw [Subalgebra.smul_def, smul_eq_mul] at this
      simpa [← hv, ← mul_assoc, inv_mul_cancel₀ hv0] using this
    calc A ≤ A ⊔ B := le_sup_left
      _ = Submodule.span (↥R') {g} := h
      _ ≤ B := (Submodule.span_singleton_le_iff_mem g B).mpr hgB

theorem one_mem_listProd_of_forall_one_mem {R : Subalgebra k K} :
    ∀ Js : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K), (∀ J ∈ Js, (1 : K) ∈ J R) → (1 : K) ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.prodIdeals Js R := by
  intro Js hJs
  induction Js with
  | nil => exact R.one_mem
  | cons J Js ih =>
    have h1 : (1 : K) ∈ J R := hJs J (List.mem_cons_self ..)
    have h2 := ih (fun J' hJ' => hJs J' (List.mem_cons_of_mem _ hJ'))
    show (1 : K) ∈ (Submodule.span (↥R) {f | ∃ a ∈ J R, ∃ b ∈ ToricResolution.PrincipalMonomialIdeals.prodIdeals Js R, f = a * b} : Set K)
    exact Submodule.subset_span ⟨1, h1, 1, h2, (one_mul 1).symm⟩

end

private theorem sepc_le_of_span_le {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
    {K : Type u} [Field K] [Algebra k K] {N : _root_.Desingularization.LogRegularModels.Model k K} (hN : _root_.Desingularization.LogRegularModels.IsNormalVariety N)
    {R R' ξa ξb : Subalgebra k K} (hR : R ∈ N) (hRR' : R ≤ R') (haN : ξa ∈ N)
    (ha : R' ≤ ξa) (hb : R' ≤ ξb)
    (hle : Submodule.span (↥R') (closureIdeal ξb R) ≤ Submodule.span (↥R') (closureIdeal ξa R)) :
    ξa ≤ ξb := by
  have Q := ChartProperties.subalgebraSpectrumProperties k
  have V := ChartProperties.normalVarietyProperties k
  have hlocA : IsLocalSubalgebra ξa := by
    obtain ⟨A, -, hA, -⟩ := V.pt hN haN
    exact (Q.spec_iff.mp hA).1
  have hRa : R ≤ ξa := hRR'.trans ha
  have hRb : R ≤ ξb := hRR'.trans hb
  
  have hnu : ∀ x ∈ Submodule.span (↥R') (closureIdeal ξa R), x ∈ _root_.Desingularization.LogRegularModels.nonUnits ξa := by
    intro x hx
    have h1 : x ∈ _root_.Desingularization.LogRegularModels.spanIn ξa (_root_.Desingularization.LogRegularModels.spanIn R' (closureIdeal ξa R)) := Submodule.subset_span hx
    rw [ToricResolution.PrincipalMonomialIdeals.spanIn_spanIn_of_le ha] at h1
    have h2 : _root_.Desingularization.LogRegularModels.spanIn ξa (closureIdeal ξa R) ⊆ _root_.Desingularization.LogRegularModels.spanIn ξa (_root_.Desingularization.LogRegularModels.nonUnits ξa) :=
      IdealSheaves.spanIn_mono (fun f hf => hf.2 hRa)
    rw [Q.nonU_add hlocA] at h2
    exact h2 h1
  have hsub : ∀ f ∈ R, f ∈ _root_.Desingularization.LogRegularModels.nonUnits ξb → f ∈ _root_.Desingularization.LogRegularModels.nonUnits ξa := by
    intro f hf hfb
    have : f ∈ closureIdeal ξb R := ⟨hf, fun _ => hfb⟩
    exact hnu f (hle (Submodule.subset_span this))
  have hspec : ξa ∈ _root_.Desingularization.LogRegularModels.spec R := (V.gen hN hR).mpr ⟨haN, hRa⟩
  obtain ⟨p, -, hp, hpeq, -⟩ := Q.atPrime hRa hspec
  rw [hpeq]
  show Algebra.adjoin k _ ≤ ξb
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨c, hc, rfl⟩)
  · exact hRb hx
  · have hcu : _root_.Desingularization.LogRegularModels.IsUnitIn ξa (c : K) := by
      by_contra hn; exact hc ((hp c).mpr hn)
    by_contra hnot
    have hcb : (c : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits ξb := by
      refine ⟨hRb c.2, fun hU => hnot hU.2.2⟩
    exact (hsub c c.2 hcb).2 hcu

theorem separateCenters_of_perfect (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.LogResolution.RegularSystemMonomials.SeparateCenters k := by
  intro K _ _ N π₀ h ξ hN hπ hξN hξtop hξinc hξone hξsep
  have P := ChartProperties.idealSheafAxioms k
  have Q := ChartProperties.subalgebraSpectrumProperties k
  have D := ChartProperties.normalizedBlowupChartDescription k
  have hC : ∀ i, _root_.Desingularization.LogRegularModels.IsCoherentIdeal N (closureIdeal (ξ i)) := fun i =>
    (P.closure hN (hξN i) (hξtop i)).1
  set pairs : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K) :=
    (List.finRange h).flatMap (fun i => ((List.finRange h).filter (fun j => j ≠ i)).map
      (fun j => addIdeal (closureIdeal (ξ i)) (closureIdeal (ξ j)))) with hpairs
  have hmem : ∀ I ∈ pairs, ∃ i j, i ≠ j ∧ I = addIdeal (closureIdeal (ξ i)) (closureIdeal (ξ j)) := by
    intro I hI
    simp only [hpairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hI
    obtain ⟨i, j, hji, rfl⟩ := hI
    exact ⟨i, j, fun e => by simp_all, rfl⟩
  have hmem' : ∀ i j, i ≠ j → addIdeal (closureIdeal (ξ i)) (closureIdeal (ξ j)) ∈ pairs := by
    intro i j hij
    simp only [hpairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    exact ⟨i, j, by simpa using Ne.symm hij, rfl⟩
  set Js := π₀ :: pairs with hJs
  have hcoh : ∀ I ∈ Js, _root_.Desingularization.LogRegularModels.IsCoherentIdeal N I := by
    intro I hI
    rcases List.mem_cons.mp hI with rfl | hI
    · exact hπ
    · obtain ⟨i, j, -, rfl⟩ := hmem I hI
      exact (P.ops (hC i) (hC j)).2.1
  have hJ := ToricResolution.PrincipalMonomialIdeals.isIdealSheaf_prodIdeals P Js hcoh
  have hvar := D.var hN hJ
  have key : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup N (ToricResolution.PrincipalMonomialIdeals.prodIdeals Js),
      IsLocalSubalgebra R' ∧ (∃ R ∈ N, _root_.Desingularization.LogRegularModels.Dominates R' R) ∧
        ∀ I ∈ Js, IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback N I) R' := by
    intro R' hR'
    obtain ⟨g, hg⟩ := hvar.2.2.1 R' hR'
    obtain ⟨R, hRN, j, hj, hj0, A, -, hR'A, hdom⟩ := hR'
    have hloc : IsLocalSubalgebra R' := (Q.spec_iff.mp hR'A).1
    have hg0 : g ≠ 0 := by
      intro hg0
      have hjm : j ∈ _root_.Desingularization.LogRegularModels.pullback N (ToricResolution.PrincipalMonomialIdeals.prodIdeals Js) R' :=
        Submodule.subset_span ⟨R, hRN, hdom, hj⟩
      rw [hg, hg0] at hjm
      simp [_root_.Desingularization.LogRegularModels.spanIn] at hjm
      exact hj0 hjm
    exact ⟨hloc, ⟨R, hRN, hdom⟩,
      ToricResolution.PrincipalMonomialIdeals.isPrincipalAt_of_pull_prodIdeals_eq_spanIn P Q hN hloc
        ⟨R, hRN, hdom⟩ Js g hg0 hg⟩
  refine ⟨ToricResolution.PrincipalMonomialIdeals.prodIdeals Js, hJ, ?_, ?_, ?_⟩
  · intro R hR h1
    apply one_mem_listProd_of_forall_one_mem Js
    intro I hI
    rcases List.mem_cons.mp hI with rfl | hI
    · exact h1
    · obtain ⟨i, j, hij, rfl⟩ := hmem I hI
      show (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R (closureIdeal (ξ i) R ∪ closureIdeal (ξ j) R)
      by_cases hi : R ≤ ξ i
      · by_cases hj : R ≤ ξ j
        · exact absurd h1 (hξsep R hR i j hij hi hj)
        · exact Submodule.subset_span (Or.inr ⟨R.one_mem, fun h' => absurd h' hj⟩)
      · exact Submodule.subset_span (Or.inl ⟨R.one_mem, fun h' => absurd h' hi⟩)
  · intro R' hR'
    exact (key R' hR').2.2 π₀ (List.mem_cons_self ..)
  · intro R' hR' i j hi hj
    by_contra hij
    obtain ⟨hloc, ⟨R, hRN, hdom⟩, hpr⟩ := key R' hR'
    obtain ⟨g, hg⟩ := hpr _ (List.mem_cons_of_mem _ (hmem' i j hij))
    rw [(P.pull_ops hN hloc ⟨R, hRN, hdom⟩).2.1] at hg
    simp only [addIdeal, P.pull_at hN hRN hloc hdom] at hg
    have hsup : Submodule.span (↥R') (closureIdeal (ξ i) R) ⊔ Submodule.span (↥R') (closureIdeal (ξ j) R)
        = Submodule.span (↥R') {g} := by
      apply SetLike.coe_injective
      have := hg
      simp only [_root_.Desingularization.LogRegularModels.spanIn, Submodule.span_union, Submodule.span_eq] at this
      exact this
    rcases sepc_le_or_le hloc hsup with hle | hle
    · exact hij (hξinc j i (sepc_le_of_span_le hN hRN hdom.1 (hξN j) hj hi hle)).symm
    · exact hij (hξinc i j (sepc_le_of_span_le hN hRN hdom.1 (hξN i) hi hj hle))

end Desingularization.LogResolution.RegularSystemMonomials
