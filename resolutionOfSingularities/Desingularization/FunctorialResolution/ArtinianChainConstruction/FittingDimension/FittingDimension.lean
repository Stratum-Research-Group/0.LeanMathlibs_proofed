import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.DimensionIdempotents
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.ReesPowerMembership
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GoodSetups.BaseChangeOfCharts
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExceptionalGenerator
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingValueAtArcs
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.KaehlerRank.BlowupChartAlgebras
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.ChartEquivalences
import Desingularization.FunctorialResolution.NormalizedChartIdeals.Idempotents
import Desingularization.FunctorialResolution.NormalizedChartIdeals.ReesRestriction
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.FittingDimension
open Polynomial

universe u

section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.degreeZeroElement_eq_reesElement {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {x : K} (hx : x ∈ Q.piece 0) : _root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q x = Q.generator hx := by
  unfold _root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement
  rw [dif_pos hx]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.isIdempotentElem_reesElement {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {x : K} (hx : x ∈ Q.piece 0) (hidem : IsIdempotentElem x) :
    IsIdempotentElem (Q.generator hx) :=
  Subtype.ext (by simp [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.generator, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial, AddMonoidAlgebra.single_mul_single, hidem.eq])

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.sum_degreeZeroElement_eq_one (k : Type u) [Field k] [Algebra k A] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {s : Finset ℕ} {e : ℕ → K}
    (hD : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e) : ∑ D ∈ s, _root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D) = 1 := by
  apply Subtype.ext
  have h1 : ∀ D ∈ s, ((_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D) : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) =
      AddMonoidAlgebra.singleAddHom 0 (e D) := fun D hD' => by
    rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.degreeZeroElement_eq_reesElement (hD.1 D hD').1]
    rfl
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl h1, ← map_sum, hD.2.2.1,
    Subalgebra.coe_one]
  rfl

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.degreeZeroElement_annihilates_fittingIdeal (k : Type u) [Field k] [Algebra k A] (hft : Algebra.FiniteType k A) (𝔈 : Submodule A K)
    (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (hQ : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS) (s : Finset ℕ) (e : ℕ → K) (hD : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e)
    {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    ∀ D ∈ s, (∀ j < D, ∀ x ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q h₁ h₂ j,
        algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D)) * x = 0) ∧
      (∀ j, D ≤ j → ∃ N : ℕ,
        algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D)) * Q.chartParameter h₁ h₂ ^ N ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q h₁ h₂ j) := by
  intro D hD'
  have he := (hD.1 D hD').1
  have hidem := (hD.1 D hD').2
  rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.degreeZeroElement_eq_reesElement he]
  haveI := hft
  haveI : IsReduced K := hQ.2.1
  letI ik : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A _).comp (algebraMap k A)).toAlgebra
  letI ik' : Algebra k ((_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictAway Q (e D)).Chart (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.algebraMap_mem_restrictAway Q (e D) h₁) (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.algebraMap_mem_restrictAway Q (e D) h₂)) :=
    ((algebraMap A _).comp (algebraMap k A)).toAlgebra
  have hrel := (hD.2.2.2 D hD' (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictAway Q (e D)) (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictAway_isRestriction Q (e D))) n n' _ _ (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.algebraMap_mem_restrictAway Q (e D) h₁)
    (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.algebraMap_mem_restrictAway Q (e D) h₂)
  haveI : IsReduced (Q.Chart h₁ h₂) := _root_.Desingularization.FunctorialResolution.GoodSetups.isReduced_chart Q h₁ h₂
  have hfg : letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂); Algebra.FiniteType k[X] (Q.Chart h₁ h₂) := by
    letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
    have hFG : Q.bigradedAlgebra.FG := hQ.2.2.2.2.2.2.1
    haveI : Algebra.FiniteType A Q.bigradedAlgebra := (Subalgebra.fg_iff_finiteType _).1 hFG
    haveI : Algebra.FiniteType A (Q.Chart h₁ h₂) := inferInstance
    haveI : IsScalarTower k A (Q.Chart h₁ h₂) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : Algebra.FiniteType k (Q.Chart h₁ h₂) :=
      Algebra.FiniteType.trans (S := A) inferInstance inferInstance
    haveI : IsScalarTower k k[X] (Q.Chart h₁ h₂) := IsScalarTower.of_algebraMap_eq fun c => by
      rw [show algebraMap k[X] (Q.Chart h₁ h₂) (algebraMap k k[X] c) =
        Polynomial.aeval (Q.chartParameter h₁ h₂) (algebraMap k k[X] c) from rfl, Polynomial.algebraMap_apply,
        Polynomial.aeval_C]
      rfl
    exact Algebra.FiniteType.of_restrictScalars_finiteType k k[X] _
  exact _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.fitting_idempotent_facts_of_localization (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictChart Q (e D) h₁ h₂) (fun a => _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictChart_algebraMap_base Q (e D) h₁ h₂ (algebraMap k A a)) _ _ _
    (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictChart_chartParameter Q (e D) h₁ h₂) (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictChart_elem_idempotent Q h₁ h₂ he hidem) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.isIdempotentElem_reesElement he hidem |>.map _)
    (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.rees_chart_exceptionalGenerator_mem_nonZeroDivisors h₁ h₂) (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictChart_isLocalization Q h₁ h₂ he hidem) hfg D hrel.2

end

section

variable {K : Type u} [CommRing K]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.awayLift_algebraMap (b : K) (hb : IsUnit b) (a : K) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions b hb (algebraMap K (Localization.Away b) a) = a :=
  IsLocalization.Away.lift_eq _ _ a

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.algebraMap_ringInverse_eq_invSelf (b : K) (hb : IsUnit b) :
    algebraMap K (Localization.Away b) (Ring.inverse b) = IsLocalization.Away.invSelf b :=
  (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.invSelf_eq_algebraMap_ringInverse b hb).symm

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.awayLift_invSelf (b : K) (hb : IsUnit b) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions b hb (IsLocalization.Away.invSelf b) = Ring.inverse b := by
  rw [← _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.algebraMap_ringInverse_eq_invSelf b hb, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.awayLift_algebraMap]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.awayLift_algebraMap_mul_invSelf_pow (b : K) (hb : IsUnit b) (a : K) (j : ℕ) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions b hb (algebraMap K (Localization.Away b) a * IsLocalization.Away.invSelf b ^ j) =
      a * Ring.inverse b ^ j := by
  rw [map_mul, map_pow, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.awayLift_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.awayLift_invSelf]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.algebraMap_awayLift (b : K) (hb : IsUnit b) (y : Localization.Away b) :
    algebraMap K (Localization.Away b) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions b hb y) = y := by
  have h : (algebraMap K (Localization.Away b)).comp (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions b hb) = RingHom.id _ :=
    IsLocalization.ringHom_ext (Submonoid.powers b) (RingHom.ext fun a => by
      simp only [RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.awayLift_algebraMap, RingHom.id_apply])
  exact congrArg (fun φ : Localization.Away b →+* _ => φ y) h

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.mem_chart_iff {mc : ℕ} (cc : Fin mc → K) (𝔟 : Submodule A K)
    (h𝔟 : Submodule.span A (Set.range cc) = 𝔟) (b : K) (hb : IsUnit b) (z : K) :
    z ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b ↔ algebraMap K (Localization.Away b) z ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b := by
  rw [← h𝔟, _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.mem_normalizedChart_iff (A := A) (Set.range cc) b hb,
    ← _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv_apply (A := A) b hb, AlgEquiv.symm_apply_apply]
  rfl

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.degreeRatioSet_eq_chart (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔈 : Submodule A K) (IS : Ideal A) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {mc : ℕ}
    (cc : Fin mc → K) (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) {c c' : K}
    (hc : c ∈ 𝔈) (hc' : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) (hu : IsUnit (c * c')) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c' = (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') : Set K) := by
  ext z
  constructor
  · rintro ⟨j, x, hx, rfl⟩
    exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.diagonal_piece_mul_inverse_pow_mem A K Q 𝔈 IS hQ mc cc hspan (c * c') j x hx
  · intro hz
    have h1 := (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.mem_chart_iff cc _ hspan (c * c') hu z).1 hz
    have hf : c * c' ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) := Submodule.mul_mem_mul hc hc'
    obtain ⟨j, x, hx, hy⟩ := (_root_.Desingularization.FunctorialResolution.KaehlerRank.mem_normalizedBlowupChartAway_iff _ hf _).1 h1
    refine ⟨j, x, (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.mem_diagonal_piece_iff_isIntegralOver A K Q 𝔈 IS hQ j x).2 hx, ?_⟩
    rw [← _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.awayLift_algebraMap (c * c') hu z, hy, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.awayLift_algebraMap_mul_invSelf_pow]

end

end

section

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.sum_degreeZeroElements_eq_one : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.DimensionIdempotentsSumToOne.{u} := fun k _ _ _ _ _ _ _ _ _ _ hD => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.sum_degreeZeroElement_eq_one k hD

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.degreeZeroElement_mul_chartFittingIdeal : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.DimensionIdempotentsAnnihilateFitting.{u} := fun k _ _ _ _ _ _ _ hft 𝔈 IS Q hQ s e hD _ _ _ _ h₁ h₂ =>
  _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.degreeZeroElement_annihilates_fittingIdeal k hft 𝔈 IS Q hQ s e hD h₁ h₂

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.degreeRatioSet_eq_chart : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesDiagonalSetEqBlowupChart.{u} := fun _ _ _ _ _ Q 𝔈 IS hQ _ cc hspan _ _ hc hc' hu =>
  _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.degreeRatioSet_eq_chart Q 𝔈 IS hQ cc hspan hc hc' hu

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.FittingDimension
