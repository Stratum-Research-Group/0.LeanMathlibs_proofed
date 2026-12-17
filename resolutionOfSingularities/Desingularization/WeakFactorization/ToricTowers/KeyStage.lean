import Desingularization.WeakFactorization.ToricTowers.StageProperties
import Desingularization.WeakFactorization.ToricTowers.DominatedPoints
import Desingularization.WeakFactorization.TorusChart.CenterTransversality.TowerPoints
import Desingularization.WeakFactorization.WallCharts.ToricLogCharts.BasisMonomials
import Desingularization.WeakFactorization.WallCharts.LocalWallIdeals
import Desingularization.WeakFactorization.ToricTowers.KeyLemmaAtPoints
import Desingularization.WeakFactorization.KeyLemma.PerfectField
import Desingularization.Statements
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coordinatesFor_congr_ideal {π II II' C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : II R = II' R)
    (hc : MonomialTowers.CoordinatesFor π II C R) : MonomialTowers.CoordinatesFor π II' C R := by
  have hm : MonomialTowers.monomialHull π II R = MonomialTowers.monomialHull π II' R := by
    unfold MonomialTowers.monomialHull
    rw [h]
  have hmul : mulIdeal C (MonomialTowers.monomialHull π II) R = mulIdeal C (MonomialTowers.monomialHull π II') R := by
    unfold mulIdeal
    rw [hm]
  intro P
  rcases hc ⟨P.1, P.2, P.3, P.4, P.5, P.6, P.7, h.trans P.8, P.9⟩ with h0 | ⟨h1, h2⟩
  · exact Or.inl h0
  · refine Or.inr ⟨?_, ?_⟩
    · rw [← hm]
      exact h1
    · rw [← h, ← hmul]
      exact h2

end

private theorem pullback_eq_of_forall_dominated {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : _root_.Desingularization.LogRegularModels.Model k K} {J I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {R : Subalgebra k K} {G : Set K}
    (hJ : ∀ R1 ∈ X, _root_.Desingularization.LogRegularModels.Dominates R R1 → J R1 = I R1)
    (hI : ∀ R' : Subalgebra k K, I R' = _root_.Desingularization.LogRegularModels.spanIn R' G)
    (hex : ∃ R1 ∈ X, _root_.Desingularization.LogRegularModels.Dominates R R1) :
    _root_.Desingularization.LogRegularModels.pullback X J R = I R := by
  rw [hI R]
  unfold _root_.Desingularization.LogRegularModels.pullback
  apply Set.Subset.antisymm
  · have hsub : {f | ∃ R1 ∈ X, _root_.Desingularization.LogRegularModels.Dominates R R1 ∧ f ∈ J R1} ⊆
        _root_.Desingularization.LogRegularModels.spanIn R G := by
      rintro g ⟨R1, hR1, hRR1, hg⟩
      rw [hJ R1 hR1 hRR1, hI R1] at hg
      rw [← WallCharts.span_span_of_le hRR1.1 G]
      exact Submodule.subset_span hg
    intro f hf
    exact Submodule.span_le.mpr hsub hf
  · obtain ⟨R1, hR1, hRR1⟩ := hex
    have hsub : G ⊆ {f | ∃ R1 ∈ X, _root_.Desingularization.LogRegularModels.Dominates R R1 ∧ f ∈ J R1} := by
      intro g hg
      refine ⟨R1, hR1, hRR1, ?_⟩
      rw [hJ R1 hR1 hRR1, hI R1]
      exact Submodule.subset_span hg
    intro f hf
    exact Submodule.span_mono hsub hf

theorem key_stage_of_key_lemma (k : Type u) [Field k] [PerfectField k] (hKA : KeyConditionAtPoint k) : KeyConditionStep k := by
  intro K L _ _ _ _ S T r T1 dn dnS Sg w T' hH hSg hcard _hw hInv hT' hcoord q x hx R hR hRx hC R0 hR0 hRR0 hR0x
    a _ha W _hWU hcf hlog
  obtain ⟨cf, hcf⟩ := hcf
  have hAdm : S.Admissible := hH.1
  have hA : ∀ R : Subalgebra k K, SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R →
      ∀ x ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates R x →
      ∀ l, S.weightIdeal l R = chartWeightIdeal (S.chamberIndex x) l R :=
    fun R hRl x hx hRx l => WallCharts.wall_ideal_local k K L S hAdm x hx R hRl hRx l
  have hTn : ∀ i, _root_.Desingularization.LogRegularModels.IsNormalVariety (T.spaces i) := fun i => (hH.5 i).2
  have hT'n : _root_.Desingularization.LogRegularModels.IsNormalVariety (T'.spaces q.castSucc) := (hT' q.castSucc).1.1
  have hR0L : SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R0 :=
    isLocal_of_mem_variety k (hTn (Fin.last _)) hR0
  
  have huniq : ∀ R2 ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R R2 → R2 = R0 :=
    fun R2 hR2 hRR2 => dominated_point_unique k K T.last (T'.spaces q.castSucc) R R2 R0 (hTn (Fin.last _)) hT'n
      hR hR2 hR0 hRR2 hRR0
  
  have hsp : ∀ i (hi : i ≤ T.length), T1.spaces ⟨i, by have := hInv.1; omega⟩ = T.spaces ⟨i, by omega⟩ := by
    intro i
    induction i with
    | zero =>
      intro _
      first
        | exact T1.5.trans T.5.symm
        | (simp only [Fin.mk_zero]; exact T1.5.trans T.5.symm)
    | succ i ih =>
      intro hi
      have h1 : i < T1.length := by have := hInv.1; omega
      have h2 : i < T.length := by omega
      show T1.spaces (Fin.succ ⟨i, h1⟩) = T.spaces (Fin.succ ⟨i, h2⟩)
      rw [T1.7 ⟨i, h1⟩, T.7 ⟨i, h2⟩, hInv.2 ⟨i, h1⟩ h2]
      congr 1
      exact ih (by omega)
  have hlast : T1.spaces ⟨T.length, by have := hInv.1; omega⟩ = T.last := hsp T.length le_rfl
  have hR1R0 : ∀ R1 ∈ T1.last, _root_.Desingularization.LogRegularModels.Dominates R R1 →
      _root_.Desingularization.LogRegularModels.Dominates R1 R0 := by
    intro R1 hR1 hRR1
    obtain ⟨R', hR', hR1R'⟩ :=
      TorusChart.CenterTransversality.tower_point_dominates_earlier T1 T.length T1.length hInv.1 le_rfl R1 hR1
    rw [hlast] at hR'
    rw [← huniq R' hR' (dominates_comp hRR1 hR1R')]
    exact hR1R'
  obtain ⟨R1, hR1, hRR1⟩ :=
    TorusChart.CenterTransversality.tower_point_dominates_earlier T' 0 q (Nat.zero_le _) (le_of_lt q.2) R hR
  have hR1' : R1 ∈ T1.last := by
    rw [← T'.5]
    exact hR1
  have hII : _root_.Desingularization.LogRegularModels.pullback T1.last (pulledGradedIdeal S T Sg (w : ℤ)) R =
      coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg w R :=
    pullback_eq_of_forall_dominated
      (fun R2 hR2 hRR2 => pulledGradedIdeal_eq (r := r)
        (fun R3 hR3 hR2R3 => huniq R3 hR3 (dominates_comp hRR2 hR2R3)) hA hx hR0 hR0L
        (hR1R0 R2 hR2 hRR2) hR0x a Sg w)
      (fun _ => rfl) ⟨R1, hR1', hRR1⟩
  have hCF : MonomialTowers.CoordinatesFor (T'.divisors q.castSucc)
      (coefficientIdeal (S.chamberIndex x) cf.coefficient Sg w) (T'.centers q) R := by
    rw [hcf]
    exact coordinatesFor_congr_ideal hII (hcoord q R hR hC)
  have hlog' : IsLogMonomialWrtBasis W.toToricBasis (coefficientIdeal (S.chamberIndex x) cf.coefficient Sg w) R := by
    rw [hcf]
    exact hlog Sg hSg hcard w
  
  have hxL : SemistableReduction.BirationalAlgebra.IsLocalSubalgebra x :=
    isLocal_of_mem_variety k S.wallSpace.9 hx
  obtain ⟨l, hl⟩ : Sg.Nonempty := by
    rw [← Finset.card_pos]
    have := hH.4
    omega
  obtain ⟨m, hm, hml⟩ := exists_exponent_of_mem_weights hAdm hA hx hxL l (hSg hl)
  have hne : ∃ e ∈ coefficientIdeal (S.chamberIndex x) cf.coefficient Sg w R, e ≠ 0 := by
    refine ⟨(S.chamberIndex x).monomial
      (m + cf.coefficient ((w : ℤ) - (S.chamberIndex x).weight m) - cf.coefficient w), ?_,
      WallCharts.ToricLogCharts.monomial_ne_zero _ _⟩
    have hmS : (S.chamberIndex x).weight m ∈ Sg := by
      rw [hml]
      exact hl
    unfold coefficientIdeal _root_.Desingularization.LogRegularModels.spanIn
    exact Submodule.subset_span ⟨_, ⟨m, hm, hmS, rfl⟩, rfl⟩
  
  have hDR : T'.divisors q.castSucc R ⊆ R := by
    have hsnc := (hT' q.castSucc).1
    obtain ⟨⟨s, -, -, hs, hXs⟩, -⟩ := hsnc.1
    have hR' := hR
    rw [hXs] at hR'
    simp only [Set.mem_iUnion] at hR'
    obtain ⟨A, hA', hRA⟩ := hR'
    have hsub : _root_.Desingularization.LogRegularModels.spec A ⊆ T'.spaces q.castSucc := by
      rw [hXs]
      exact Set.subset_biUnion_of_mem hA'
    obtain ⟨S0, -, hS0A, -, hS0⟩ := hsnc.2 A (hs A hA') hsub
    have hAR : A ≤ R := by
      obtain ⟨p, -, hp⟩ := hRA
      rw [hp]
      exact SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt A p
    rw [hS0 R hRA]
    intro f hf
    unfold _root_.Desingularization.LogRegularModels.spanIn at hf
    refine Submodule.span_induction (p := fun f _ => f ∈ (R : Set K)) ?_ ?_ ?_ ?_ hf
    · intro g hg
      exact hAR (hS0A hg)
    · exact R.zero_mem
    · intro a b _ _ ha hb
      exact R.add_mem ha hb
    · intro c g _ hg
      rw [Algebra.smul_def]
      exact R.mul_mem c.2 hg
  exact hKA K (S.chamberIndex x) S.bound S.sign R (T'.divisors q.castSucc) (T'.centers q) W cf S.weights Sg w
    (WallCharts.ToricLogCharts.toric_chart_of_isChartAt k K L S.fieldMap S.baseSpace S.centerIdeal S.wallSpace x
      (S.chamberIndex x) hx (chart_at_of_side_ok hAdm hx).1)
    (isPoint_of_mem_variety k hT'n hR) (side_index_pos S) hAdm.1 hSg (chart_at_of_side_ok hAdm hx).2.2 hDR hlog' hne
    hC hCF

theorem key_lemma_at_points (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.KeyConditionAtPoint k := by
  exact key_lemma_at_points_of_coordinates k (KeyLemma.key_lemma_of_perfect_field k)

end Desingularization.WeakFactorization.ToricTowers
