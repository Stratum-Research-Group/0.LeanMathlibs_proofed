import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.AlgHomRingHomCorrespondence
import Desingularization.LogResolution.StableChartRefinement.LetterWords
import Desingularization.LogResolution.ValuationCharts.AtlasOfChartsTrivialValuation
import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
import Desingularization.LogResolution.StableChartRefinement.StableChartsCofinal
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialDenominators
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussTuples
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogDerivativeMatrix
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.ValuationCharts.CenterLocalization
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.LogResolution.ValuationCharts.LogValues
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ValuationNormedField
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianNormBounds
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}
variable {κg : Subfield Ω}

theorem mem_of_mem_centerRing (C : ValuationChart (normValuation Ω) K) : ∀ f ∈ C.R, f ∈ K := by
  obtain ⟨κ, B, ⟨-, -, hB⟩, hR⟩ := C.aff
  intro f hf
  have hf' : f ∈ (C.R : Set Ω) := hf
  rw [hR] at hf'
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  have hBK : ∀ b ∈ B, b ∈ K := fun b hb => (hB b).2 ⟨b, hb, 1, one_mem _, by simp⟩
  exact div_mem (hBK g hg) (hBK h hh)

theorem mem_adjoinTuple_of_mem_centerSubalgebraAdjoin (C : ValuationChart (normValuation Ω) K) : ∀ x ∈ centerSubalgebraSupAdjoin C a, x ∈ adjoinTuple K a := by
  have h1 : C.R ⊔ Algebra.adjoin k (Set.range a) ≤ (adjoinTuple K a).toSubalgebra := by
    refine sup_le (fun f hf => ?_) ?_
    · exact (le_sup_left : K ≤ adjoinTuple K a) (mem_of_mem_centerRing C f hf)
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact (le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)
  rintro x ⟨g, hg, h, hh, -, rfl⟩
  exact div_mem (h1 hg) (h1 hh)

theorem centerRing_le_centerSubalgebraAdjoin (C : ValuationChart (normValuation Ω) K) : C.R ≤ centerSubalgebraSupAdjoin C a := fun f hf =>
  ⟨f, Algebra.mem_sup_left hf, 1, one_mem _, by simp, by simp⟩

structure ProductChartAtlas (κg : Subfield Ω) (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) where
  𝒜 : ChartAtlas k (adjoinTuple K a) (adjoinValuation K a)
  eG : 𝒜.ι ≃ {C : ValuationChart (normValuation Ω) K // C.IsCenterOfFiniteType κg}
  same' : ∀ i, HasSameElements (𝒜.R i) (centerSubalgebraSupAdjoin (eG i).1 a)
  memX' : ∀ i (x : adjoinTuple K a), x ∈ 𝒜.X i ↔ (x : Ω) ∈ Set.range (eG i).1.x
  le_iff' : ∀ i j, 𝒜.le i j ↔ (eG i).1.IsDominatedBy (eG j).1
  gr_iff : ∀ c, c ∈ 𝒜.gr ↔ (c : Ω) ∈ κg
  full : IsFull (normValuation Ω) K
  gLE : ∀ C C' : ValuationChart (normValuation Ω) K, C.IsCenterOfFiniteType κg → C.IsDominatedBy C' → C'.IsCenterOfFiniteType κg

theorem nonempty_setup [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hV : IsValuedFunctionFieldOverGround κg K) (hE : HasLocalMonomialization κg (normValuation Ω) K) (hF : IsFull (normValuation Ω) K)
    (hG : IsGaussTuple (normValuation Ω) K.val a 1) : Nonempty (ProductChartAtlas κg K a) := by
  obtain ⟨𝒜, eA, hR, hX, hle, hgr⟩ := Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.existsAtlasOfCharts k Ω (normValuation Ω) K N a hV.1.1 hE hF hG
  exact ⟨⟨𝒜, eA, fun i => ⟨fun f => hR i f, fun x hx => mem_adjoinTuple_of_mem_centerSubalgebraAdjoin (eA i).1 x hx⟩, hX, hle, hgr, hF,
    fun _ _ h h' => isCenterOfFiniteType_of_isDominatedBy h h'⟩⟩

namespace ProductChartAtlas
variable (S : ProductChartAtlas κg K a)

abbrev chart (i : S.𝒜.ι) : ValuationChart (normValuation Ω) K := (S.eG i).1

abbrev index (C : ValuationChart (normValuation Ω) K) [h : Fact (C.IsCenterOfFiniteType κg)] : S.𝒜.ι := S.eG.symm ⟨C, h.out⟩

theorem chart_index (C : ValuationChart (normValuation Ω) K) [h : Fact (C.IsCenterOfFiniteType κg)] : S.chart (S.index C) = C :=
  congrArg Subtype.val (S.eG.apply_symm_apply ⟨C, h.out⟩)

theorem isCenterOfFiniteType_chart (i : S.𝒜.ι) : (S.chart i).IsCenterOfFiniteType κg := (S.eG i).2

theorem chartRing_eq_centerSubalgebraAdjoin (i : S.𝒜.ι) : HasSameElements (S.𝒜.R i) (centerSubalgebraSupAdjoin (S.chart i) a) := S.same' i

theorem mem_coordSet_iff (i : S.𝒜.ι) (x : adjoinTuple K a) : x ∈ S.𝒜.X i ↔ (x : Ω) ∈ Set.range (S.chart i).x := S.memX' i x

theorem chartIndex_le_iff_isDominatedBy (i j : S.𝒜.ι) : S.𝒜.le i j ↔ (S.chart i).IsDominatedBy (S.chart j) := S.le_iff' i j

theorem groundField_eq : S.𝒜.gr = groundComapSubfield κg (adjoinTuple K a) := Subfield.ext S.gr_iff

theorem isDominatedBy_refl (_S : ProductChartAtlas κg K a) (C : ValuationChart (normValuation Ω) K) : C.IsDominatedBy C := ValuationChart.IsDominatedBy.refl C

theorem isDominatedBy_trans (_S : ProductChartAtlas κg K a) {C₁ C₂ C₃ : ValuationChart (normValuation Ω) K} (h₁ : C₁.IsDominatedBy C₂) (h₂ : C₂.IsDominatedBy C₃) : C₁.IsDominatedBy C₃ :=
  h₁.trans h₂

theorem chartRing_index_eq_centerSubalgebraAdjoin (C : ValuationChart (normValuation Ω) K) [Fact (C.IsCenterOfFiniteType κg)] : HasSameElements (S.𝒜.R (S.index C)) (centerSubalgebraSupAdjoin C a) := by
  have h := S.chartRing_eq_centerSubalgebraAdjoin (S.index C)
  rw [S.chart_index] at h
  exact h

theorem mem_coordSet_index_iff (C : ValuationChart (normValuation Ω) K) [Fact (C.IsCenterOfFiniteType κg)] (x : adjoinTuple K a) : x ∈ S.𝒜.X (S.index C) ↔ (x : Ω) ∈ Set.range C.x := by
  rw [S.mem_coordSet_iff, S.chart_index]

theorem le_of_isDominatedBy {i j : S.𝒜.ι} (h : (S.chart i).IsDominatedBy (S.chart j)) : S.𝒜.le i j := (S.chartIndex_le_iff_isDominatedBy i j).2 h

theorem mem_points_iff_isPoint (i : S.𝒜.ι) (Q : centerSubalgebraSupAdjoin (S.chart i) a →ₐ[k] Ω) :
    ringHomOfAlgHom (S.chartRing_eq_centerSubalgebraAdjoin i) Q ∈ S.𝒜.centredPoints Ω i ↔ IsCentredPoint (centerSubalgebraSupAdjoin (S.chart i) a) (S.chart i).x Q := by
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun f => ?_, fun l f hf => ?_⟩
    · have := h2 ((S.chartRing_eq_centerSubalgebraAdjoin i).ringEquiv.symm f)
      refine ⟨this.1, fun hf1 => this.2 ?_⟩
      change ‖(f : Ω)‖₊ < 1; exact_mod_cast hf1
    · have hx : ((S.chartRing_eq_centerSubalgebraAdjoin i).ringEquiv.symm f : adjoinTuple K a) ∈ S.𝒜.X i := (S.mem_coordSet_iff i _).2 ⟨l, hf.symm⟩
      have := h3 _ hx
      have e : (⟨_, (S.𝒜.X_mem i _ hx).1⟩ : S.𝒜.R i) = (S.chartRing_eq_centerSubalgebraAdjoin i).ringEquiv.symm f := rfl
      rw [e, ringHomOfAlgHom_apply, RingEquiv.apply_symm_apply] at this
      have h5 : adjoinValuation K a ((S.chartRing_eq_centerSubalgebraAdjoin i).ringEquiv.symm f : adjoinTuple K a) = ‖(f : Ω)‖₊ := rfl
      rw [← hf]
      have h6 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (this.trans h5)
      simpa using h6
  · rintro ⟨h1, h2⟩
    refine ⟨fun c => ?_, fun f => ?_, fun x hx => ?_⟩
    · exact compatible_ringHomOfAlgHom (S.chartRing_eq_centerSubalgebraAdjoin i) Q c _ (by simp)
    · have := h1 ((S.chartRing_eq_centerSubalgebraAdjoin i).ringEquiv f)
      refine ⟨this.1, fun hf1 => this.2 ?_⟩
      have : ‖((f : adjoinTuple K a) : Ω)‖₊ < 1 := hf1
      exact_mod_cast this
    · obtain ⟨l, hl⟩ := (S.mem_coordSet_iff i x).1 hx
      have := h2 l ((S.chartRing_eq_centerSubalgebraAdjoin i).ringEquiv ⟨x, (S.𝒜.X_mem i x hx).1⟩) (by simp [hl])
      rw [ringHomOfAlgHom_apply]
      change ‖Q _‖₊ = ‖(x : Ω)‖₊
      rw [← hl]; exact NNReal.eq (by simpa using this)

end ProductChartAtlas
end Desingularization.LogResolution.PushedBall.ChartPointTower
