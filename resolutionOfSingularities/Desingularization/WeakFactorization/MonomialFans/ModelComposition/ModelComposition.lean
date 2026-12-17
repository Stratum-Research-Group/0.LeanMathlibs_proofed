import Desingularization.WeakFactorization.ToroidalFans.SimplicialComplexes
import Desingularization.LogResolution.RegularSystemMonomials.BlowupComposition.ClosedUnderComposition
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.LogChartAlgebra.PrincipalizationByProductIdeals
import Desingularization.SemistableReduction.LogChartAlgebra.BoundaryComponentValuation
import Desingularization.SemistableReduction.SncBlowups.InvariantOpenClosureStable
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionProperties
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
namespace Desingularization.WeakFactorization.ToroidalFans
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization

universe u

end Desingularization.WeakFactorization.ToroidalFans

namespace Desingularization.WeakFactorization.MonomialFans.ModelComposition
open Desingularization.WeakFactorization.ToroidalFans
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_trans {A B C : Subalgebra k K} (h1 : _root_.Desingularization.LogRegularModels.Dominates A B) (h2 : _root_.Desingularization.LogRegularModels.Dominates B C) : _root_.Desingularization.LogRegularModels.Dominates A C := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  show C ≤ A ∧ Desingularization.LogRegularModels.nonUnits C ⊆ Desingularization.LogRegularModels.nonUnits A
  exact ⟨h2a.trans h1a, h2b.trans h1b⟩

theorem isLocal_of_mem_variety (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hVr : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {V : _root_.Desingularization.LogRegularModels.Model k K} (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V) {R : Subalgebra k K}
    (hR : R ∈ V) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hVr.pt hV hR
  exact (hB.spec_iff.mp hRA).1

theorem one_mem_of_one_mem_span (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {R R₀ : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (hd : _root_.Desingularization.LogRegularModels.Dominates R R₀) {T : Set K}
    (hT : T ⊆ R₀) (hsp : _root_.Desingularization.LogRegularModels.spanIn R₀ T = T) (h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R T) : (1 : K) ∈ T := by
  obtain ⟨-, hnu⟩ := hd
  by_contra h1T
  have hsub : T ⊆ Desingularization.LogRegularModels.nonUnits R := by
    intro t ht
    have ht0 : t ∈ R₀ := hT ht
    refine hnu (show t ∈ R₀ ∧ ¬ Desingularization.LogRegularModels.IsUnitIn R₀ t from ⟨ht0, fun hu => h1T ?_⟩)
    obtain ⟨-, htne, htinv⟩ := hu
    have hmem : (⟨t⁻¹, htinv⟩ : R₀) • t ∈ Submodule.span R₀ T :=
      Submodule.smul_mem _ _ (Submodule.subset_span ht)
    have e : (⟨t⁻¹, htinv⟩ : R₀) • t = (1 : K) := by
      show t⁻¹ * t = 1
      exact inv_mul_cancel₀ htne
    rw [e] at hmem
    have hmem' : (1 : K) ∈ Desingularization.LogRegularModels.spanIn R₀ T := hmem
    rwa [hsp] at hmem'
  have h1s : (1 : K) ∈ Submodule.span R T := h1
  have h2 : (1 : K) ∈ Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.nonUnits R) :=
    Submodule.span_mono hsub h1s
  rw [hB.nonU_add hR] at h2
  obtain ⟨h1R, hn⟩ := h2
  exact hn (show (1 : K) ∈ R ∧ (1 : K) ≠ 0 ∧ (1 : K)⁻¹ ∈ R from ⟨h1R, one_ne_zero, by rwa [inv_one]⟩)

theorem one_mem_pullback_transfer (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hVr : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) {Y X V : _root_.Desingularization.LogRegularModels.Model k K} {I D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hIi : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) (hXY : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver X Y) (hVX : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver V X) (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V)
    (hD : ∀ R ∈ X, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R → (1 : K) ∈ D R) :
    ∀ R ∈ V, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R → (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback X D R := by
  intro R hR h1
  have hRl := isLocal_of_mem_variety hB hVr hV hR
  obtain ⟨R₁, hR₁, hd₁⟩ := hVX R hR
  obtain ⟨R₂, hR₂, hd₂⟩ := hXY R₁ hR₁
  have hd := dominates_trans hd₁ hd₂
  rw [hI.pull_at hY hR₂ hRl hd] at h1
  obtain ⟨hsub, hsp, -⟩ := hI.at_pt (Desingularization.LogResolution.RegularSystemMonomials.BlowupComposition.isOpenSubspace_self hVr hY) hIi hR₂
  have h1I : (1 : K) ∈ I R₂ := one_mem_of_one_mem_span hB hRl hd hsub hsp h1
  have h1p : (1 : K) ∈ Desingularization.LogRegularModels.pullback Y I R₁ := by
    show (1 : K) ∈ Desingularization.LogRegularModels.spanIn R₁
      {f | ∃ R ∈ Y, Desingularization.LogRegularModels.Dominates R₁ R ∧ f ∈ I R}
    exact Submodule.subset_span (s := {f | ∃ R ∈ Y, Desingularization.LogRegularModels.Dominates R₁ R ∧ f ∈ I R})
      (show ∃ R ∈ Y, Desingularization.LogRegularModels.Dominates R₁ R ∧ (1 : K) ∈ I R from ⟨R₂, hR₂, hd₂, h1I⟩)
  have h1D := hD R₁ hR₁ h1p
  show (1 : K) ∈ Desingularization.LogRegularModels.spanIn R
    {f | ∃ R' ∈ X, Desingularization.LogRegularModels.Dominates R R' ∧ f ∈ D R'}
  exact Submodule.subset_span (s := {f | ∃ R' ∈ X, Desingularization.LogRegularModels.Dominates R R' ∧ f ∈ D R'})
    (show ∃ R' ∈ X, Desingularization.LogRegularModels.Dominates R R' ∧ (1 : K) ∈ D R' from ⟨R₁, hR₁, hd₁, h1D⟩)

theorem normalizedBlowup_over {V : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (_root_.Desingularization.LogRegularModels.normalizedBlowup V J) V := by
  intro R' hR'
  obtain ⟨R, hR, j, -, -, A, -, -, hd⟩ := hR'
  exact ⟨R, hR, hd⟩

theorem over_trans {A B C : _root_.Desingularization.LogRegularModels.Model k K} (h1 : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver A B) (h2 : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver B C) : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver A C := by
  intro R hR
  obtain ⟨R₁, hR₁, hd₁⟩ := h1 R hR
  obtain ⟨R₂, hR₂, hd₂⟩ := h2 R₁ hR₁
  exact ⟨R₂, hR₂, dominates_trans hd₁ hd₂⟩

theorem monomials_pullback_eq (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X D)
    {R : Subalgebra k K} (hR : R ∈ X) : _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X D) R = _root_.Desingularization.LogRegularModels.monomials D R := by
  unfold Desingularization.LogRegularModels.monomials
  rw [hI.pull_self hX hD hR]

theorem goodSet_self (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X D)
    (hG : ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsLogRegular D R) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X D X := by
  have hover : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver X X := by
    intro R hR
    exact ⟨R, hR, show R ≤ R ∧ Desingularization.LogRegularModels.nonUnits R ⊆ Desingularization.LogRegularModels.nonUnits R from ⟨le_rfl, subset_rfl⟩⟩
  have hlog : ∀ R ∈ X, Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback X D) R := by
    intro R hR
    have e := hI.pull_self hX hD hR
    unfold Desingularization.LogRegularModels.IsLogRegular
    rw [e]
    exact hG R hR
  exact ⟨hX, hD, hX, hover, hlog⟩

private theorem mem_radical_iff_aux {R : Subalgebra k K} {m x : K} (hm : m ∈ R) (hx : x ∈ R) :
    x ∈ Desingularization.LogRegularModels.radical R {m} ↔
      (⟨x, hx⟩ : R) ∈ (Ideal.span {(⟨m, hm⟩ : R)}).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, ?_⟩
    rw [Ideal.mem_span_singleton']
    have hn' : x ^ n ∈ Submodule.span R ({m} : Set K) := hn
    rw [Submodule.mem_span_singleton] at hn'
    obtain ⟨a, ha⟩ := hn'
    have ha' : (a : K) * m = x ^ n := ha
    refine ⟨a, Subtype.ext ?_⟩
    simpa using ha'
  · rintro ⟨n, hn⟩
    rw [Ideal.mem_span_singleton'] at hn
    obtain ⟨a, ha⟩ := hn
    have ha' := congrArg Subtype.val ha
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at ha'
    refine ⟨hx, n, ?_⟩
    show x ^ n ∈ Submodule.span R ({m} : Set K)
    rw [Submodule.mem_span_singleton]
    exact ⟨a, ha'⟩

private theorem spanIn_subset_radical_aux {R : Subalgebra k K} {m : K} (hm : m ∈ R) {S : Set K}
    (hS : S ⊆ Desingularization.LogRegularModels.radical R {m}) :
    Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.radical R {m} := by
  intro y hy
  have hy' : y ∈ Submodule.span R S := hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem x h => exact hS h
  | zero =>
    show (0 : K) ∈ R ∧ ∃ n : ℕ, (0 : K) ^ n ∈ Desingularization.LogRegularModels.spanIn R {m}
    exact ⟨R.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  | add x z _ _ hx hz =>
    have hx' := hx
    have hz' := hz
    obtain ⟨hxR, -⟩ := hx'
    obtain ⟨hzR, -⟩ := hz'
    rw [mem_radical_iff_aux hm (R.add_mem hxR hzR)]
    exact Ideal.add_mem _ ((mem_radical_iff_aux hm hxR).mp hx) ((mem_radical_iff_aux hm hzR).mp hz)
  | smul a x _ hx =>
    have hx' := hx
    obtain ⟨hxR, -⟩ := hx'
    have hax : a • x ∈ R := R.mul_mem a.2 hxR
    rw [mem_radical_iff_aux hm hax]
    exact Ideal.mul_mem_left _ a ((mem_radical_iff_aux hm hxR).mp hx)

private theorem span_subset_of_le_aux {R R₀ : Subalgebra k K} (hle : R₀ ≤ R) {G : Set K}
    {N : Submodule R K} (hG : G ⊆ N) : (Submodule.span R₀ G : Set K) ⊆ N := by
  intro x hx
  have hx' : x ∈ Submodule.span R₀ G := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x h => exact hG h
  | zero => exact N.zero_mem
  | add x y _ _ hx hy => exact N.add_mem hx hy
  | smul a x _ hx => exact N.smul_mem (⟨a, hle a.2⟩ : R) hx

theorem isMonomialIdeal_pullback (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} {D M : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W)
    (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W D) (hMm : ∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsMonomialIdeal (_root_.Desingularization.LogRegularModels.pullback W D) M R) {R : Subalgebra k K} (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R)
    (hover : ∃ R₀ ∈ W, _root_.Desingularization.LogRegularModels.Dominates R R₀) : _root_.Desingularization.LogRegularModels.IsMonomialIdeal (_root_.Desingularization.LogRegularModels.pullback W D) (_root_.Desingularization.LogRegularModels.pullback W M) R := by
  obtain ⟨R₀, hR₀, hdom⟩ := hover
  have hpM : Desingularization.LogRegularModels.pullback W M R = Desingularization.LogRegularModels.spanIn R (M R₀) :=
    hI.pull_at hW hR₀ hloc hdom
  have hpD : Desingularization.LogRegularModels.pullback W D R = Desingularization.LogRegularModels.spanIn R (D R₀) :=
    hI.pull_at hW hR₀ hloc hdom
  have hM₀ := hMm R₀ hR₀
  unfold Desingularization.LogRegularModels.IsMonomialIdeal at hM₀ ⊢
  rw [monomials_pullback_eq hI hW hD hR₀] at hM₀
  obtain ⟨hle, -⟩ := hdom
  rw [hpM]
  apply Set.Subset.antisymm
  · show (Submodule.span R (M R₀) : Set K) ⊆ Submodule.span R
      (Desingularization.LogRegularModels.spanIn R (M R₀) ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback W D) R)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    intro x hx
    rw [hM₀] at hx
    refine span_subset_of_le_aux hle ?_ hx
    rintro y ⟨hyM, hyR₀, hy0, hyrad⟩
    apply Submodule.subset_span
    refine ⟨Submodule.subset_span hyM, hle hyR₀, hy0, ?_⟩
    rw [hpD]
    apply spanIn_subset_radical_aux (hle hyR₀)
    intro f hf
    obtain ⟨hfR₀, n, hn⟩ := hyrad hf
    refine ⟨hle hfR₀, n, ?_⟩
    exact span_subset_of_le_aux hle (N := Submodule.span R ({y} : Set K)) Submodule.subset_span hn
  · show (Submodule.span R (Desingularization.LogRegularModels.spanIn R (M R₀) ∩ _) : Set K) ⊆ Submodule.span R (M R₀)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    exact Set.inter_subset_left

end Desingularization.WeakFactorization.MonomialFans.ModelComposition

namespace Desingularization.WeakFactorization.ToroidalFans
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization
universe u

open Desingularization.WeakFactorization.MonomialFans.ModelComposition

variable (k : Type u) [Field k]

theorem model_composition [Desingularization.PerfectBaseField k] : ModelComparison.{u} k := by
  intro K _ _ Y I X J hY hI hX hJ hOne
  obtain ⟨J₁, hJ₁, hO₁, rfl⟩ := hX
  obtain ⟨J'', hc, ho, he⟩ :=
    Desingularization.LogResolution.RegularSystemMonomials.normalizedBlowupCompClosed k K Y I J₁ J hY hI hJ₁ hO₁ hJ hOne
  unfold Desingularization.WeakFactorization.IsModel
  exact ⟨J'', hc, ho, he.symm⟩

theorem tower_zigzag_of_model_composition [Desingularization.PerfectBaseField k] (h : ModelComparison.{u} k) : TowerZigzag.{u} k := by
  intro K _ _ Y I D n Xs Cs hY hI hX0 hXs hD hC
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hVr := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hIp := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  have hover0 : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (Xs 0) Y := by
    obtain ⟨J, -, -, hJ⟩ := hX0
    rw [hJ]
    exact normalizedBlowup_over
  have key : ∀ m (hm : m < n + 1), Desingularization.WeakFactorization.IsModel Y I (Xs ⟨m, hm⟩) ∧
      Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (Xs ⟨m, hm⟩) (Xs 0) ∧
      Desingularization.WeakFactorization.Zigzag Y I (Xs ⟨m, hm⟩) (Xs 0) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : (⟨0, hm⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
      rw [h0]
      refine ⟨hX0, ?_, Relation.ReflTransGen.refl⟩
      intro R hR
      exact ⟨R, hR, show R ≤ R ∧ Desingularization.LogRegularModels.nonUnits R ⊆ Desingularization.LogRegularModels.nonUnits R from ⟨le_rfl, subset_rfl⟩⟩
    | succ m ih =>
      intro hm
      have hm' : m < n + 1 := by omega
      obtain ⟨hMod, hOv, hZ⟩ := ih hm'
      let i : Fin n := ⟨m, by omega⟩
      have hCr : Desingularization.WeakFactorization.IsRegularCenter (Xs ⟨m, hm'⟩) (Cs i) := (hC i).1
      have hCo : ∀ R ∈ Xs ⟨m, hm'⟩, (1 : K) ∈ Desingularization.LogRegularModels.pullback (Xs 0) D R → (1 : K) ∈ Cs i R :=
        (hC i).2.1
      have hXe : Xs ⟨m + 1, hm⟩ = Desingularization.LogRegularModels.normalizedBlowup (Xs ⟨m, hm'⟩) (Cs i) := (hC i).2.2
      have hOne : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (Xs ⟨m, hm'⟩)
          (Desingularization.LogRegularModels.pullback Y I) (Cs i) := fun R hR h1 =>
        hCo R hR (one_mem_pullback_transfer hB hVr hIp hY hI hover0 hOv (hXs _).1 hD R hR h1)
      have hMod' : Desingularization.WeakFactorization.IsModel Y I (Xs ⟨m + 1, hm⟩) := by
        rw [hXe]
        exact h K Y I _ (Cs i) hY hI hMod hCr.1 hOne
      refine ⟨hMod', ?_, ?_⟩
      · rw [hXe]
        exact over_trans normalizedBlowup_over hOv
      · show Relation.ReflTransGen (Desingularization.WeakFactorization.ZigzagStep Y I) (Xs ⟨m + 1, hm⟩) (Xs 0)
        refine Relation.ReflTransGen.head ?_ hZ
        unfold Desingularization.WeakFactorization.ZigzagStep
        exact ⟨hMod', hMod, (hXs _).2, (hXs _).2, Or.inr ⟨Cs i, hCr, hOne, hXe⟩⟩
  exact (key n (Nat.lt_succ_self n)).2.2

theorem tower_composition [Desingularization.PerfectBaseField k] : TowerComparison.{u} k := by
  intro K _ _ X D n Xs Cs hX hD hG h0 hC
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hIp := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  have hND := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k
  have hT := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ToricProperties.logBlowupTransitive k
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.existsLogChartNearPoint k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.logChartSaturatedExtension k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.taylorStableIdealMonomial k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k)
  have hgood := goodSet_self hIp hX hD hG
  have key : ∀ m (hm : m < n + 1), Desingularization.SemistableReduction.BallPresentations.IsLogBlowup
      (Desingularization.LogRegularModels.pullback X D) X (Xs ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h00 : (⟨0, hm⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
      rw [h00, h0]
      exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.isLogBlowup_refl
        hND hB hX hD hX
    | succ m ih =>
      intro hm
      have hm' : m < n + 1 := by omega
      let i : Fin n := ⟨m, by omega⟩
      have hCc : Desingularization.LogRegularModels.IsCoherentIdeal (Xs ⟨m, hm'⟩) (Cs i) := (hC i).1
      have hCm : ∀ R ∈ Xs ⟨m, hm'⟩, Desingularization.LogRegularModels.IsMonomialIdeal
          (Desingularization.LogRegularModels.pullback X D) (Cs i) R := (hC i).2.1
      have hXe : Xs ⟨m + 1, hm⟩ = Desingularization.LogRegularModels.normalizedBlowup (Xs ⟨m, hm'⟩) (Cs i) := (hC i).2.2
      have step : Desingularization.SemistableReduction.BallPresentations.IsLogBlowup
          (Desingularization.LogRegularModels.pullback X D) (Xs ⟨m, hm'⟩) (Xs ⟨m + 1, hm⟩) := by
        unfold Desingularization.SemistableReduction.BallPresentations.IsLogBlowup
        exact ⟨Cs i, hCc, hCm, hXe⟩
      exact hT K X D X _ _ hgood (ih hm') step
  obtain ⟨M, hMc, hMm, hMe⟩ := key n (Nat.lt_succ_self n)
  refine ⟨M, hMc, fun R hR => ?_, hMe⟩
  have hR' := hMm R hR
  unfold Desingularization.LogRegularModels.IsMonomialIdeal at hR' ⊢
  rwa [monomials_pullback_eq hIp hX hD hR] at hR'

end Desingularization.WeakFactorization.ToroidalFans
