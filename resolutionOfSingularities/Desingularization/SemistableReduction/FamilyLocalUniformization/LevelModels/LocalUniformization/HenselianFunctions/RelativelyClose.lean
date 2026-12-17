import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.AutStableHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace CompatibleIsometry
open Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

variable {Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y} {g : Ω ≃ₐ[k] Ω}

theorem param_mem_adjoinParams_append (i : Fin N) : a i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c) :=
  (le_sup_right : _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c))
    (IntermediateField.subset_adjoin k _ ⟨Fin.castAdd X.e i, by simp⟩)

theorem shiftVar_mem_adjoinParams_append (i : Fin X.e) : Y.c i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c) :=
  (le_sup_right : _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c))
    (IntermediateField.subset_adjoin k _ ⟨Fin.natAdd N i, by simp⟩)

theorem isCompatibleIsometry_apply_param (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsCompatibleIsometry Z g) (i : Fin N) : g (a i) = a i := by
  rw [hg.2.1 _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.param_mem_adjoinParams_append (Y := Y) i)]
  simpa using Y.Θp.map_param (Fin.castAdd X.e i)

theorem isCompatibleIsometry_apply_shiftVar (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsCompatibleIsometry Z g) (i : Fin X.e) : g (Y.c i) = Y.c i := by
  rw [hg.2.1 _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.shiftVar_mem_adjoinParams_append (Y := Y) i)]
  simpa using Y.Θp.map_param (Fin.natAdd N i)

theorem apply_distinguishedVar_of_isCompatibleIsometry (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsCompatibleIsometry Z g) : g Y.u = Y.u := by
  have hu : Y.u ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := (le_sup_right : _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩)
  have hQ : Y.u ∈ Y.Q.fieldRange := ⟨⟨Y.u, hu⟩, Y.Q_u _ rfl⟩
  rw [hg.2.1 _ ((le_sup_left : Y.Q.fieldRange ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c)) hQ)]
  exact Y.pushedFamily_apply_pushedVar.2

theorem inSameUnitBall_refl (π : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x π) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InSameUnitBall Z.R₁.x π π := by
  refine ⟨fun f => by simp, fun i f hf => ?_⟩
  rw [sub_self, norm_zero, hπ.2 i f hf]
  exact norm_pos_iff.2 (Z.R₁.boundaryCoord_ne_zero i)

theorem liesOver_unique (π : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (P P' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z π P) (h' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z π P') :
    P = P' := by
  have h2 : P.2 = P'.2 := funext fun i => by
    rw [← h.2 i ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z i⟩ rfl, ← h'.2 i ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z i⟩ rfl]
  have h1 : P.1 = P'.1 := by
    ext z
    have hall := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_equalizerSubalgebra_of_eq_centerSubalgebra P.1 P'.1 rfl (S := X.C₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a))
      (sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)) z z.2
    · obtain ⟨hz, e⟩ := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_equalizerSubalgebra_iff _ _).1 hall
      exact e
    · refine (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_equalizerSubalgebra_iff _ _).2 ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hf, ?_⟩
      have h3 : f ∈ X.C₃.R := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_secondChart_ring X hf)
      rw [h.1.1 ⟨f, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z h3⟩ ⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hf⟩ ⟨_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extensionEmbedding_mem_chart_ring Z h3)⟩ hf rfl rfl,
        h'.1.1 ⟨f, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z h3⟩ ⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hf⟩ ⟨_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extensionEmbedding_mem_chart_ring Z h3)⟩ hf rfl rfl]
    · rintro _ ⟨i, rfl⟩
      refine (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_equalizerSubalgebra_iff _ _).2 ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i, ?_⟩
      rw [h.1.2 i ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i⟩ ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing Z.R₁ i⟩ rfl rfl,
        h'.1.2 i ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i⟩ ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing Z.R₁ i⟩ rfl rfl]
  exact Prod.ext h1 h2

theorem exists_liesOver (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) [CompleteSpace Ω]
    (hGaussAdjoin : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val a 1) (hGQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x π) : ∃ P, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z π P := by
  refine ⟨((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extendedChartTwoPoint hB Z hGaussAdjoin hGQ π).comp (Subalgebra.inclusion Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart), fun i => π ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z i⟩),
    ⟨⟨fun f f₀ f₁ hf e0 e1 => ?_, fun i f₀ f₁ e0 e1 => ?_⟩, fun i f hf => ?_⟩⟩
  · have h2 : (f : Ω) ∈ X.C₂.R := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_secondChart_ring X hf
    have hS : (f₀ : Ω) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoAdjoinA X := (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a))) (e0 ▸ h2)
    show Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extendedChartTwoPoint hB Z hGaussAdjoin hGQ π ⟨f₀, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart f₀.2⟩ = π f₁
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extendedChartTwoPoint_of_mem_chartTwoAdjoinA hB Z hGaussAdjoin hGQ π _ hS]
    have e2 : (⟨(f₀ : Ω), hS⟩ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoAdjoinA X) = ⟨(f : Ω), (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a))) h2⟩ :=
      Subtype.ext e0.symm
    rw [e2, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoAdjoinPoint_of_mem_secondChart Z hGaussAdjoin π _ h2]
    congr 1
    apply Subtype.ext
    rw [e1]
    show Z.Qb _ = Z.Qb f
    congr 1
  · have hS : (f₀ : Ω) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoAdjoinA X := (le_sup_right (a := X.C₂.R) (b := Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a)))
      (e0 ▸ Algebra.subset_adjoin ⟨i, rfl⟩)
    show Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extendedChartTwoPoint hB Z hGaussAdjoin hGQ π ⟨f₀, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart f₀.2⟩ = π f₁
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extendedChartTwoPoint_of_mem_chartTwoAdjoinA hB Z hGaussAdjoin hGQ π _ hS]
    have e2 : (⟨(f₀ : Ω), hS⟩ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoAdjoinA X) = ⟨a i, e0 ▸ hS⟩ := Subtype.ext e0
    rw [e2, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoAdjoinPoint_param Z hGaussAdjoin π i]
    exact congrArg π (Subtype.ext e1.symm)
  · exact congrArg π (Subtype.ext hf)

theorem norm_sub_le_max (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

def IsRelativelyClose (z z' : Ω) : Prop := ‖z' - z‖ < ‖z‖

theorem norm_eq_of_isRelativelyClose {z z' : Ω} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose z z') : ‖z'‖ = ‖z‖ := by
  have e : z' = z + (z' - z) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h), max_eq_left h.le]

theorem isRelativelyClose_mul {z z' y y' : Ω} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose z z') (h' : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose y y') : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose (z * y) (z' * y') := by
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose at *
  have e : z' * y' - z * y = z' * (y' - y) + (z' - z) * y := by ring
  rw [e, norm_mul]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.norm_eq_of_isRelativelyClose h]
    exact mul_lt_mul_of_pos_left h' (lt_of_le_of_lt (norm_nonneg _) h)
  · rw [norm_mul]
    exact mul_lt_mul_of_pos_right h (lt_of_le_of_lt (norm_nonneg _) h')

theorem isRelativelyClose_one : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose (1 : Ω) 1 := by simp [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose]

theorem isRelativelyClose_pow {z z' : Ω} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose z z') (n : ℕ) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose (z ^ n) (z' ^ n) := by
  induction n with
  | zero => simpa using Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isRelativelyClose_one
  | succ n ih => rw [pow_succ, pow_succ]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isRelativelyClose_mul ih h

theorem isRelativelyClose_prod {ι : Type*} (S : Finset ι) (z z' : ι → Ω) (h : ∀ i ∈ S, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose (z i) (z' i)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose (∏ i ∈ S, z i) (∏ i ∈ S, z' i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isRelativelyClose_one
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isRelativelyClose_mul (h i (Finset.mem_insert_self _ _)) (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem isRelativelyClose_of_mul {f f' v v' : Ω} (hf0 : f ≠ 0) (hv : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose v v') (hfv : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose (f * v) (f' * v')) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose f f' := by
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose at *
  have hv0 : 0 < ‖v‖ := lt_of_le_of_lt (norm_nonneg _) hv
  have e : (f' - f) * v' = (f' * v' - f * v) - f * (v' - v) := by ring
  have h1 : ‖(f' - f) * v'‖ < ‖f‖ * ‖v‖ := by
    rw [e]
    refine lt_of_le_of_lt (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.norm_sub_le_max _ _) (max_lt ?_ ?_)
    · rw [← norm_mul]; exact hfv
    · rw [norm_mul]; exact mul_lt_mul_of_pos_left hv (norm_pos_iff.2 hf0)
  rw [norm_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.norm_eq_of_isRelativelyClose hv] at h1
  exact lt_of_mul_lt_mul_right h1 hv0.le

theorem exists_groundValuationRing_mul_eq_of_ne_zero {γ : k} (hγ : γ ≠ 0) :
    ∃ c₁ c₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω), (c₁ : k) ≠ 0 ∧ (c₂ : k) ≠ 0 ∧ (c₁ : k) * γ = c₂ := by
  by_cases h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω γ) ≤ 1
  · exact ⟨1, ⟨γ, h⟩, one_ne_zero, hγ, one_mul γ⟩
  · refine ⟨⟨γ⁻¹, ?_⟩, 1, inv_ne_zero hγ, one_ne_zero, inv_mul_cancel₀ hγ⟩
    show Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω γ⁻¹) ≤ 1
    rw [map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))

theorem coe_algebraMap_groundValuationRing {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) :
    ((algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) B c : B) : Ω) = algebraMap k Ω (c : k) := rfl

theorem algHom_algebraMap_groundValuationRing {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (π : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) : π (algebraMap _ B c) = algebraMap k Ω (c : k) := by
  rw [π.commutes]; rfl

theorem isRelativelyClose_self {z : Ω} (hz : z ≠ 0) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose z z := by
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose; rw [sub_self, norm_zero]; exact norm_pos_iff.2 hz

theorem isRelativelyClose_of_isMonomial_of_inSameUnitBall (π π' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x π) (hs : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InSameUnitBall Z.R₁.x π π')
    (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) (hf : Z.R₁.IsMonomial (f : Ω)) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose (π f) (π' f) := by
  have hfn : ‖π f‖ = ‖(f : Ω)‖ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_map_eq_of_isMonomial Z.R₁ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.inv_mem_productChartRing_of_norm_eq_one Z.R₁) π (fun f => (hπ.1 f).1) hπ.2 f hf
  obtain ⟨γ, hγ, e, heR, he1, α, hfe⟩ := hf
  obtain ⟨c₁, c₂, hc₁, hc₂, hc⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.exists_groundValuationRing_mul_eq_of_ne_zero (Ω := Ω) hγ
  let G₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a := algebraMap _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) c₁
  let G₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a := algebraMap _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) c₂
  have hk0 : ∀ c : k, c ≠ 0 → algebraMap k Ω c ≠ 0 := fun c h => (map_ne_zero_iff _ (algebraMap k Ω).injective).2 h
  have hx0 := Z.R₁.boundaryCoord_ne_zero
  let Xb : Fin Z.R₁.r → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a := fun i => ⟨Z.R₁.x i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z (Z.R₁.x_mem i).1⟩
  let U : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a := ∏ i, Xb i ^ (α i).toNat
  let V : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a := ∏ i, Xb i ^ (-α i).toNat
  let E : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a := ⟨e, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z heR⟩
  have he1' : ‖e‖ = 1 := by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) he1; simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply] using this
  have hE : ‖π E‖ = 1 := by
    have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_map_eq_of_isMonomial Z.R₁ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.inv_mem_productChartRing_of_norm_eq_one Z.R₁) π (fun f => (hπ.1 f).1) hπ.2 E
      ⟨1, one_ne_zero, e, heR, he1, 0, by simp [E]⟩
    rw [this]; exact he1'
  have hrX : ∀ i, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose (π (Xb i)) (π' (Xb i)) := fun i => by
    exact hs.2 i (Xb i) rfl
  have hrE : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose (π E) (π' E) := by unfold Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose; rw [hE]; exact hs.1 E
  have hrU : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose (π U) (π' U) := by
    simp only [U, map_prod, map_pow]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isRelativelyClose_prod _ _ _ fun i _ => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isRelativelyClose_pow (hrX i) _
  have hrV : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose (π V) (π' V) := by
    simp only [V, map_prod, map_pow]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isRelativelyClose_prod _ _ _ fun i _ => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isRelativelyClose_pow (hrX i) _
  have hrG₁ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose (π G₁) (π' G₁) := by
    simp only [G₁, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.algHom_algebraMap_groundValuationRing]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isRelativelyClose_self (hk0 _ hc₁)
  have hrG₂ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsRelativelyClose (π G₂) (π' G₂) := by
    simp only [G₂, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.algHom_algebraMap_groundValuationRing]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isRelativelyClose_self (hk0 _ hc₂)
  have key : f * G₁ * V = G₂ * E * U := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, U, V, E, Xb, G₁, G₂, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.coe_algebraMap_groundValuationRing, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    rw [hfe, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ToricSubalgebra.prod_zpow_eq_div _ hx0 α, ← hc, map_mul]
    have hV0' : ∏ i, Z.R₁.x i ^ (-α i).toNat ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx0 i)
    field_simp
  have hEU := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isRelativelyClose_mul (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isRelativelyClose_mul hrG₂ hrE) hrU
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← key, map_mul, map_mul, map_mul, map_mul] at hEU
  have hf0 : π f ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfn
    have : (f : Ω) ≠ 0 := by
      rw [hfe]; exact mul_ne_zero (mul_ne_zero (hk0 _ hγ) (by intro h; rw [h, norm_zero] at he1'; exact zero_ne_one he1'))
        (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i))
    exact this (norm_eq_zero.1 hfn.symm)
  have hG0 : π G₁ ≠ 0 := by simp only [G₁, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.algHom_algebraMap_groundValuationRing]; exact hk0 _ hc₁
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isRelativelyClose_of_mul hf0 hrG₁ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isRelativelyClose_of_mul (mul_ne_zero hf0 hG0) hrV hEU)

theorem norm_mul_sub_lt_one_of_inSameUnitBall (π π' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x π) (hs : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InSameUnitBall Z.R₁.x π π')
    (P P' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (hP : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z π P) (hP' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z π' P') (c c' : Fin X.e → Ω) (hc : ∀ i, ‖c i * P.2 0‖ ≤ 1)
    (hcc : ∀ i, ‖(c - c') i‖₊ * Y.ru < 1) : ∀ i, ‖c' i * P'.2 0 - c i * P.2 0‖ < 1 := by
  intro i
  have hu := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isRelativelyClose_of_isMonomial_of_inSameUnitBall π π' hπ hs ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z 0, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z 0⟩ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isMonomial_variables Z 0)
  rw [hP.2 0 _ rfl, hP'.2 0 _ rfl] at hu
  have hun : ‖P.2 0‖ = ‖Y.u‖ := by
    rw [← hP.2 0 ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z 0, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z 0⟩ rfl,
      Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_map_eq_of_isMonomial Z.R₁ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.inv_mem_productChartRing_of_norm_eq_one Z.R₁) π (fun f => (hπ.1 f).1) hπ.2 _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isMonomial_variables Z 0)]
    simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_zero]
  have e : c' i * P'.2 0 - c i * P.2 0 = (c' i - c i) * P'.2 0 + c i * (P'.2 0 - P.2 0) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.norm_eq_of_isRelativelyClose hu, hun, norm_sub_rev]
    have h1 := hcc i
    have h2 : ‖Y.u‖ = (Y.ru : ℝ) := by rw [← Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.nnnorm_distinguishedVar Y]; rfl
    rw [h2]
    have : ((‖(c - c') i‖₊ * Y.ru : ℝ≥0) : ℝ) < 1 := by exact_mod_cast h1
    simpa using this
  · by_cases h0 : c i = 0
    · simp [h0]
    · rw [norm_mul]
      calc ‖c i‖ * ‖P'.2 0 - P.2 0‖ < ‖c i‖ * ‖P.2 0‖ := mul_lt_mul_of_pos_left hu (norm_pos_iff.2 h0)
        _ = ‖c i * P.2 0‖ := (norm_mul _ _).symm
        _ ≤ 1 := hc i

end
end CompatibleIsometry
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
