import Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.CoefficientIdealsStabilize
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
import Desingularization.Statements
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.OrthonormalFrames.FramedDatumSupplement
import Desingularization.SemistableReduction.SeriesFamilies.GaussPointSeparationSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.CobordismExistence.ParameterCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.WeakFactorization

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem isHomogeneous_inv_parameter_iff {i : K →ₐ[k] L} {μ x : L} : Desingularization.SemistableReduction.BallFamilies.IsMuHomogeneous i μ⁻¹ x ↔ Desingularization.SemistableReduction.BallFamilies.IsMuHomogeneous i μ x := by
  simp only [Desingularization.SemistableReduction.BallFamilies.IsMuHomogeneous,
    Desingularization.SemistableReduction.BallFamilies.HasMuWeight]
  constructor
  · rintro ⟨l, g, rfl⟩
    exact ⟨-l, g, by rw [inv_zpow']⟩
  · rintro ⟨l, g, rfl⟩
    exact ⟨-l, g, by rw [inv_zpow', neg_neg]⟩

theorem grading_homogeneous_iff (F : GradedExtension k K L) (x : L) : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading x ↔ Desingularization.SemistableReduction.BallFamilies.IsMuHomogeneous F.embedding F.gradingElement x := by
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l 0, (F.mem_grading_iff (l 0) x).1 ?_⟩
    have hl0 : (fun _ : Fin 1 => l 0) = l := funext fun j => by rw [Subsingleton.elim j 0]
    rw [hl0]
    exact hl
  · rintro ⟨n, hn⟩
    exact ⟨fun _ => n, (F.mem_grading_iff n x).2 hn⟩

theorem isUnitIn_inv_iff {R : Subalgebra k L} {x : L} : _root_.Desingularization.LogRegularModels.IsUnitIn R x⁻¹ ↔ _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  simp only [_root_.Desingularization.LogRegularModels.IsUnitIn, inv_inv, ne_eq, inv_eq_zero]
  tauto

theorem map_mem_span_of_le (i : K →ₐ[k] L) {R : Subalgebra k K} {R' : Subalgebra k L} (hRR : R.map i ≤ R') {T : Set K}
    {T' : Set L} (hT : i '' T ⊆ T') {x : K} (hx : x ∈ Submodule.span R T) : i x ∈ Submodule.span R' T' := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (hT ⟨y, hy, rfl⟩)
  | zero => simp
  | add y w _ _ hy hw =>
    rw [map_add]
    exact Submodule.add_mem _ hy hw
  | smul r y _ hy =>
    have hr : i (r : K) ∈ R' := hRR ⟨(r : K), r.2, rfl⟩
    have h := Submodule.smul_mem (Submodule.span R' T') (⟨i (r : K), hr⟩ : R') hy
    show i ((r : K) * y) ∈ Submodule.span R' T'
    rw [map_mul]
    exact h

theorem map_mem_span_pow_of_le (i : K →ₐ[k] L) {R : Subalgebra k K} {R' : Subalgebra k L} (hRR : R.map i ≤ R')
    {T : Set K} {T' : Set L} (hT : i '' T ⊆ T') :
    ∀ N : ℕ, ∀ x ∈ ((Submodule.span R T) ^ N : Submodule R K), i x ∈ ((Submodule.span R' T') ^ N : Submodule R' L) := by
  intro N
  induction N with
  | zero =>
    intro x hx
    rw [pow_zero] at hx ⊢
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
    exact Submodule.mem_one.2 ⟨⟨i (r : K), hRR ⟨(r : K), r.2, rfl⟩⟩, rfl⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx ⊢
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [map_mul]
      exact Submodule.mul_mem_mul (ih a ha) (map_mem_span_of_le i hRR hT hb)
    | add a _ b _ ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb

end

private theorem le_of_mem_spec_localization {k K : Type u} [Field k] [Field K] [Algebra k K] {A R : Subalgebra k K}
    (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  unfold Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

private theorem mem_coefficientIdeal_zero {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
    {i : K →ₐ[k] L} {ν : L} {W : Desingularization.LogRegularModels.Model k L}
    {J : Desingularization.LogRegularModels.IdealSheaf k L} {R : Subalgebra k K} {g : K}
    (h : ∀ R' ∈ W, Desingularization.WeakFactorization.BirationalCobordism.LiesOver i R' R → i g ∈ J R') :
    g ∈ coefficientIdeal i ν W J 0 R := by
  simp only [coefficientIdeal, Set.mem_ofPred_eq, pow_zero, mul_one]
  intro R' hR' hl _
  exact h R' hR' hl

private theorem dominates_self {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K) :
    Desingularization.LogRegularModels.Dominates R R :=
  ⟨le_rfl, fun _ h => h⟩

theorem graded_ideal_shape_of_charP (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    GradedIdealShape k := by
  have hS := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hG := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties k
  have hN := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hC := Desingularization.SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties hS hG hN
  intro K L _ _ _ _ F Y I F0 hYn _ hI hX hGr hπ J hJ
  obtain ⟨hJcoh, hJinv, hJcos⟩ := hJ
  set i := F.embedding with hidef
  set z := F.gradingElement with hzdef
  set X := Desingularization.WeakFactorization.BirationalCobordism.productWithProjectiveLine i z Y with hXdef
  have hXn : Desingularization.LogRegularModels.IsNormalVariety X := hX ▸ F0.var
  have hπcoh : Desingularization.LogRegularModels.IsCoherentIdeal X F0.π := hX ▸ F0.idl
  rw [hX] at hJcoh hJcos
  rw [hX, hGr] at hJinv
  have hSide0 : SideHypotheses i z Y X J F.grading := by
    refine SideHypotheses.mk hS hG hN hC hYn hXn hJcoh hJinv (grading_homogeneous_iff F)
      F.transcendental F.adjoin_eq_top ?_
    intro R hR R' hR' hl
    exact ⟨R, hR, Or.inl hR', hl⟩
  have hSideI : SideHypotheses i z⁻¹ Y X J F.grading := by
    refine SideHypotheses.mk hS hG hN hC hYn hXn hJcoh hJinv ?_ ?_ ?_ ?_
    · intro x
      rw [isHomogeneous_inv_parameter_iff]
      exact grading_homogeneous_iff F x
    · intro h
      exact F.transcendental (IsAlgebraic.inv_iff.1 h)
    · rw [eq_top_iff, ← F.adjoin_eq_top]
      apply IntermediateField.adjoin_le_iff.2
      rintro x (⟨y, rfl⟩ | hx)
      · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨y, rfl⟩)
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        have hzi : z⁻¹ ∈ IntermediateField.adjoin k (Set.range i ∪ {z⁻¹}) :=
          IntermediateField.subset_adjoin _ _ (Or.inr rfl)
        simpa using inv_mem hzi
    · intro R hR R' hR' hl
      exact ⟨R, hR, Or.inr hR', hl⟩
  obtain ⟨a₀, hstab0, hchar0, hgen0⟩ := coefficientIdeals_stabilize_and_generate hSide0
  obtain ⟨b₀, hstabI, hcharI, hgenI⟩ := coefficientIdeals_stabilize_and_generate hSideI
  have hcos' : Desingularization.LogRegularModels.IsCosupportedIn X J F0.π := by
    intro R' hR' f hf
    exact hJcos R' hR' (Submodule.subset_span ⟨R', hR', dominates_self R', hf⟩)
  obtain ⟨M₀, hM⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.exists_powIdeal_subset_of_isCosupportedIn
      k hS hG hN hXn hJcoh hπcoh hcos'
  have hkey : ∀ R ∈ Y, ∀ g ∈ Desingularization.SemistableReduction.BallPresentations.powIdeal I M₀ R,
      ∀ R' ∈ X, Desingularization.WeakFactorization.BirationalCobordism.LiesOver i R' R → i g ∈ J R' := by
    intro R hR g hg R' hR' hl
    apply hM M₀ le_rfl R' hR'
    rw [hπ]
    have hT : i '' I R ⊆ Desingularization.WeakFactorization.CobordismExistence.pullbackIdeal i Y I R' := by
      rintro _ ⟨x, hx, rfl⟩
      exact Submodule.subset_span ⟨R, hR, hl, x, hx, rfl⟩
    exact map_mem_span_pow_of_le i hl.1 hT M₀ g hg
  have hnz : ∀ R ∈ Y, ∃ g ∈ Desingularization.SemistableReduction.BallPresentations.powIdeal I M₀ R, g ≠ 0 := by
    intro R hR
    obtain ⟨A, hA, hRA, hAY⟩ := hN.pt hYn hR
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hIS⟩ := hI A hA hAY
    have hfI : f ∈ Submodule.span R (I R) := by
      apply Submodule.subset_span
      rw [hIS R hRA]
      exact Submodule.subset_span hfS
    exact ⟨f ^ M₀, Submodule.pow_mem_pow _ hfI M₀, pow_ne_zero _ hf0⟩
  have hin0 : ∀ R ∈ Y, ∀ g ∈ Desingularization.SemistableReduction.BallPresentations.powIdeal I M₀ R,
      g ∈ coefficientIdeal i z X J 0 R :=
    fun R hR g hg => mem_coefficientIdeal_zero fun R' hR' hl => hkey R hR g hg R' hR' hl
  have hinI : ∀ R ∈ Y, ∀ g ∈ Desingularization.SemistableReduction.BallPresentations.powIdeal I M₀ R,
      g ∈ coefficientIdeal i z⁻¹ X J 0 R :=
    fun R hR g hg => mem_coefficientIdeal_zero fun R' hR' hl => hkey R hR g hg R' hR' hl
  have hnz0 : ∀ R ∈ Y, ∃ f ∈ coefficientIdeal i z X J 0 R, f ≠ 0 := by
    intro R hR
    obtain ⟨g, hg, hg0⟩ := hnz R hR
    exact ⟨g, hin0 R hR g hg, hg0⟩
  have hnzI : ∀ R ∈ Y, ∃ f ∈ coefficientIdeal i z⁻¹ X J 0 R, f ≠ 0 := by
    intro R hR
    obtain ⟨g, hg, hg0⟩ := hnz R hR
    exact ⟨g, hinI R hR g hg, hg0⟩
  refine ⟨a₀, b₀, coefficientIdeal i z X J, coefficientIdeal i z⁻¹ X J,
    coefficientIdeal_isIdeal hSide0 hnz0, coefficientIdeal_isIdeal hSideI hnzI,
    fun a R _ => coefficientIdeal_subset_succ hSide0 a R, fun b R _ => coefficientIdeal_subset_succ hSideI b R,
    hstab0, hstabI, ?_, ⟨M₀, fun R hR => ⟨fun g hg => hin0 R hR g hg, fun g hg => hinI R hR g hg⟩⟩, ?_⟩
  · intro R hR
    ext g
    rw [hchar0 R hR g, hcharI R hR g]
    simp only [isUnitIn_inv_iff]
  · intro R' hR'
    obtain ⟨R, hR, hchart, hl⟩ := hR'
    have hR'X : R' ∈ X := ⟨R, hR, hchart, hl⟩
    ext f
    simp only [Desingularization.WeakFactorization.BirationalCobordism.gradedIdeal, Set.mem_ofPred_eq]
    by_cases hz : z ∈ R'
    · have hJ' := hgen0 R hR R' hR'X hl hz
      have hsub : Desingularization.WeakFactorization.BirationalCobordism.homogeneousGenerators i z Y
          (coefficientIdeal i z X J) Set.univ 1 R' ⊆ J R' := by
        rintro _ ⟨a, -, R0, hR0, hl0, g, hg, rfl⟩
        have h := hg R' hR'X hl0 hz
        simpa using h
      constructor
      · rintro (⟨-, hf⟩ | ⟨hz', -⟩)
        · have h2 : f ∈ Desingularization.LogRegularModels.spanIn R' (J R') := Submodule.span_mono hsub hf
          rwa [spanIn_ideal_eq hSide0 hR'X] at h2
        · exact absurd hz hz'
      · intro hf
        refine Or.inl ⟨hz, ?_⟩
        rw [hJ'] at hf
        refine Submodule.span_mono ?_ hf
        rintro x ⟨a, g, hg, rfl⟩
        exact ⟨a, Set.mem_univ _, R, hR, hl, g, hg, by rw [one_mul, zpow_natCast]⟩
    · have hzi : z⁻¹ ∈ R' := by
        rcases hchart with hc | hc
        · exact absurd (le_of_mem_spec_localization hc (Algebra.subset_adjoin (Or.inr rfl))) hz
        · exact le_of_mem_spec_localization hc (Algebra.subset_adjoin (Or.inr rfl))
      have hJ' := hgenI R hR R' hR'X hl hzi
      have hsub : Desingularization.WeakFactorization.BirationalCobordism.homogeneousGenerators i z Y
          (coefficientIdeal i z⁻¹ X J) Set.univ (-1) R' ⊆ J R' := by
        rintro _ ⟨a, -, R0, hR0, hl0, g, hg, rfl⟩
        have h := hg R' hR'X hl0 hzi
        rwa [neg_one_mul, zpow_neg, zpow_natCast, ← inv_pow]
      constructor
      · rintro (⟨hz', -⟩ | ⟨-, hf⟩)
        · exact absurd hz' hz
        · have h2 : f ∈ Desingularization.LogRegularModels.spanIn R' (J R') := Submodule.span_mono hsub hf
          rwa [spanIn_ideal_eq hSide0 hR'X] at h2
      · intro hf
        refine Or.inr ⟨hz, ?_⟩
        rw [hJ'] at hf
        refine Submodule.span_mono ?_ hf
        rintro x ⟨b, g, hg, rfl⟩
        exact ⟨b, Set.mem_univ _, R, hR, hl, g, hg, by rw [neg_one_mul, zpow_neg, zpow_natCast, inv_pow]⟩

end Desingularization.WeakFactorization.CobordismExistence.ParameterCharts

theorem Desingularization.WeakFactorization.CobordismExistence.graded_ideal_shape.{u} (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Desingularization.WeakFactorization.CobordismExistence.GradedIdealShape k := by
  exact Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.graded_ideal_shape_of_charP k p
