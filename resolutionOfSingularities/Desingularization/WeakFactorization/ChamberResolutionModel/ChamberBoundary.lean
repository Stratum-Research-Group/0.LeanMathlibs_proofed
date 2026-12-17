import Desingularization.WeakFactorization.ChamberResolutionModel.WallBaseMembership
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
namespace Desingularization.WeakFactorization.ChamberResolutionModel
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization

universe u

private lemma le_of_mem_spec_cb {k M : Type u} [Field k] [Field M] [Algebra k M] {A R : Subalgebra k M}
    (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

private lemma sum_weightRange_cb (N' : ℕ) : ∑ l ∈ weightRange N', l = 0 := by
  unfold weightRange
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(N' : ℤ)) N' := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have he := Finset.add_sum_erase (Finset.Icc (-(N' : ℤ)) N') (fun l => l) h0
  simp only [zero_add] at he
  rw [he]
  have h := Finset.sum_neg_distrib (s := Finset.Icc (-(N' : ℤ)) N') (f := fun l => l)
  have h2 : ∑ l ∈ Finset.Icc (-(N' : ℤ)) N', (-l) = ∑ l ∈ Finset.Icc (-(N' : ℤ)) N', l := by
    apply Finset.sum_nbij' (fun x => -x) (fun x => -x)
    · intro x hx
      simp only [Finset.mem_Icc] at hx ⊢
      omega
    · intro x hx
      simp only [Finset.mem_Icc] at hx ⊢
      omega
    · intro x _
      simp
    · intro x _
      simp
    · intro x _
      rfl
  linarith

theorem one_mem_chamber_boundary_of_one_mem_pull : ChamberDivisorTrivialAwayFromWall.{u} := by
  unfold ChamberDivisorTrivialAwayFromWall
  intro k K L _ _ _ _ _ _ F Y I Wd C N' _hN hC R1 _hR1 h1 A hA _hR1A R' hR' hle
  obtain ⟨hbase, hbd⟩ := mem_wall_base_of_chamber Wd hC hA hR'
  have hspec : ∀ A₀ ∈ Wd.charts, ∀ R : Subalgebra k K,
      R ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A₀) → R ≤ F.degreeZero R' →
        R' ∈ _root_.Desingularization.LogRegularModels.spec A₀ :=
    fun A₀ hA₀ R hRA₀ hRle => Wd.cover.2.2.2.2.2 A₀ hA₀ R' hbase ((le_of_mem_spec_cb hRA₀).trans hRle)
  have hW : ∀ R : Subalgebra k K, R ≤ F.degreeZero R' → ∀ (l : ℤ) (g : K),
      g ∈ weightIdeal F Wd.charts l R → F.embedding g * F.gradingElement ^ l ∈ R' := by
    intro R hRle l g hg
    unfold weightIdeal at hg
    refine spanIn_induction (R := R) (P := fun g => F.embedding g * F.gradingElement ^ l ∈ R') ?_ ?_ ?_ ?_ hg
    · simp
    · intro x y hx hy
      rw [map_add, add_mul]
      exact R'.add_mem hx hy
    · intro r hr x hx
      rw [map_mul, mul_assoc]
      exact R'.mul_mem (hRle hr) hx
    · rintro g ⟨A₁, hA₁, hRA₁, hg⟩
      have hR'A₁ := hspec A₁ hA₁ R hRA₁ hRle
      refine Algebra.adjoin_le ?_ hg
      rintro x (⟨y, hy, rfl⟩ | hx)
      · exact hRle hy
      · exact le_of_mem_spec_cb hR'A₁ hx
  have hbR : ∀ R : Subalgebra k K, R ≤ F.degreeZero R' →
      ∀ b ∈ idealProduct (weightIdeal F Wd.charts) (weightRange N') R, F.embedding b ∈ R' := by
    intro R hRle b hb
    unfold idealProduct at hb
    refine spanIn_induction (R := R) (P := fun b => F.embedding b ∈ R') ?_ ?_ ?_ ?_ hb
    · simp
    · intro x y hx hy
      rw [map_add]
      exact R'.add_mem hx hy
    · intro r hr x hx
      rw [map_mul]
      exact R'.mul_mem (hRle hr) hx
    · rintro f ⟨g, hg, rfl⟩
      have ht : F.gradingElement ≠ 0 := fun h => F.transcendental (by rw [h]; exact isAlgebraic_zero)
      have key : F.embedding (∏ l ∈ weightRange N', g l) =
          ∏ l ∈ weightRange N', (F.embedding (g l) * F.gradingElement ^ l) := by
        rw [Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum _ ht, sum_weightRange_cb, zpow_zero, mul_one, map_prod]
      rw [key]
      exact Subalgebra.prod_mem _ fun l hl => hW R hRle l (g l) (hg l hl)
  let J : Ideal R' := Submodule.comap (Algebra.linearMap R' L) (Submodule.span R' (C.boundary R'))
  let T : Submodule R' L := Submodule.map (Algebra.linearMap R' L) J.radical
  have hT : ∀ x : L, x ∈ _root_.Desingularization.LogRegularModels.radical R' (Wd.boundary R') → x ∈ T := by
    rintro x ⟨hx, n, hn⟩
    refine Submodule.mem_map.mpr ⟨⟨x, hx⟩, ⟨n, ?_⟩, rfl⟩
    rw [← hbd] at hn
    show Algebra.linearMap R' L (⟨x, hx⟩ ^ n) ∈ Submodule.span R' (C.boundary R')
    have hxn : Algebra.linearMap R' L (⟨x, hx⟩ ^ n) = x ^ n := by simp
    rw [hxn]
    exact hn
  have hsmul : ∀ r x : L, r ∈ R' → x ∈ T → r * x ∈ T := fun r x hr hx => by
    have := T.smul_mem ⟨r, hr⟩ hx
    rwa [Subalgebra.smul_def] at this
  have hP : F.embedding 1 ∈ T := by
    unfold _root_.Desingularization.LogRegularModels.pullback at h1
    refine spanIn_induction (R := R1) (P := fun y => F.embedding y ∈ T) ?_ ?_ ?_ ?_ h1
    · simp only [map_zero]
      exact T.zero_mem
    · intro x y hx hy
      rw [map_add]
      exact T.add_mem hx hy
    · intro r hr x hx
      rw [map_mul]
      exact hsmul _ _ (hle hr) hx
    · rintro f ⟨R, hRW, hd, hf⟩
      have hRle : R ≤ F.degreeZero R' := hd.1.trans hle
      unfold weightedWallDivisorIdeal at hf
      refine spanIn_induction (R := R) (P := fun y => F.embedding y ∈ T) ?_ ?_ ?_ ?_ hf
      · simp only [map_zero]
        exact T.zero_mem
      · intro x y hx hy
        rw [map_add]
        exact T.add_mem hx hy
      · intro r hr x hx
        rw [map_mul]
        exact hsmul _ _ (hRle hr) hx
      · rintro f ⟨a, ⟨_, ha⟩, b, hb, rfl⟩
        obtain ⟨A₀, hA₀, hRA₀⟩ : ∃ A₀ ∈ Wd.charts,
            R ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A₀) := by
          have h := Wd.cover.2.2.2.1
          rw [h] at hRW
          simpa using hRW
        have hrd := ha A₀ hA₀ hRA₀ R' (hspec A₀ hA₀ R hRA₀ hRle) hRle
        rw [map_mul, mul_comm]
        exact hsmul _ _ (hbR R hRle b hb) (hT _ hrd)
  rw [map_one] at hP
  obtain ⟨z, hz, hz1⟩ := Submodule.mem_map.mp hP
  have hz' : z = 1 := Subtype.ext (by simpa using hz1)
  rw [hz'] at hz
  have hJ : J = ⊤ := Ideal.radical_eq_top.mp ((Ideal.eq_top_iff_one _).mpr hz)
  have h1J : (1 : R') ∈ J := by
    rw [hJ]
    exact Submodule.mem_top
  have h1span : Algebra.linearMap R' L 1 ∈ Submodule.span R' (C.boundary R') := Submodule.mem_comap.mp h1J
  rw [Algebra.linearMap_apply, map_one] at h1span
  obtain ⟨S₀, -, -, -, hS₀⟩ := C.isIdeal_boundary A (C.cover.2.1 A hA).1
    (by rw [C.cover.2.2.1]; exact Set.subset_biUnion_of_mem hA)
  rw [hS₀ R' hR'] at h1span ⊢
  unfold _root_.Desingularization.LogRegularModels.spanIn at h1span ⊢
  rw [Submodule.span_eq] at h1span
  exact h1span

end Desingularization.WeakFactorization.ChamberResolutionModel
