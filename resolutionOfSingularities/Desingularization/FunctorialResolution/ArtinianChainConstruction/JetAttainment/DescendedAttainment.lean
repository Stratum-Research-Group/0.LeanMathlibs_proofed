import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartBoundsFromArcs
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.ChartMembership
import Desingularization.FunctorialResolution.ArtinianChainConstruction.DescendedAttainmentFromLift
import Desingularization.FunctorialResolution.ArtinianChainConstruction.JetBoundGluing
import Desingularization.FunctorialResolution.ArtinianChainConstruction.JetBounds
import Desingularization.FunctorialResolution.ArtinianChainConstruction.LocalJetAttainment
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.ReesPowerMembership
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.FormalTubes.ArcNorms.LocalizedArcs
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.GoodSetups.BaseChangeOfCharts
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExceptionalGenerator
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingValueAtArcs
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.KaehlerRank.BlowupChartAlgebras
import Desingularization.FunctorialResolution.NormalizedChartCompatibility.WeightedFittingIdeals
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedChartIdeals.ChartImage
import Desingularization.FunctorialResolution.NormalizedChartIdeals.FittingNilpotence
import Desingularization.FunctorialResolution.NormalizedChartIdeals.Idempotents
import Desingularization.FunctorialResolution.NormalizedChartIdeals.ReesRestriction
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.ValuativeIdealBounds.AttainmentOnGeneratorCharts
import Desingularization.FunctorialResolution.ValuativeIdealBounds.ChartLifting.ChartLifting
import Desingularization.FunctorialResolution.ValuativeIdealBounds.LiftAndDescent
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.JetAttainment.DescendedAttainment
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

open Polynomial

noncomputable section

section

variable (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]

private theorem degreeZeroElement_eq {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {x : K} (hx : x ∈ Q.piece 0) : _root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q x = Q.generator hx := by
  unfold _root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement; rw [dif_pos hx]

private theorem isIdempotentElem_reesElement {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {x : K} (hx : x ∈ Q.piece 0) (hidem : IsIdempotentElem x) :
    IsIdempotentElem (Q.generator hx) :=
  Subtype.ext (by simp [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.generator, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial, AddMonoidAlgebra.single_mul_single, hidem.eq])

private theorem sum_degreeZeroElement_eq_one {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {s : Finset ℕ} {e : ℕ → K} (hD : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e) :
    ∑ D ∈ s, _root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D) = 1 := by
  apply Subtype.ext
  have h1 : ∀ D ∈ s, ((_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D) : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) =
      AddMonoidAlgebra.singleAddHom 0 (e D) := fun D hD' => by rw [degreeZeroElement_eq (hD.1 D hD').1]; rfl
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl h1, ← map_sum, hD.2.2.1, Subalgebra.coe_one]
  rfl

private theorem degreeZeroElement_fitting_facts [IsReduced K] (hft : Algebra.FiniteType k A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (hFG : Q.bigradedAlgebra.FG)
    (s : Finset ℕ) (e : ℕ → K) (hD : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    ∀ D ∈ s, (∀ j < D, ∀ x ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q h₁ h₂ j,
        algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D)) * x = 0) ∧
      (∀ j, D ≤ j → ∃ N : ℕ,
        algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D)) * Q.chartParameter h₁ h₂ ^ N ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q h₁ h₂ j) := by
  intro D hD'
  have he := (hD.1 D hD').1
  have hidem := (hD.1 D hD').2
  rw [degreeZeroElement_eq he]
  haveI := hft
  letI ik : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A _).comp (algebraMap k A)).toAlgebra
  letI ik' : Algebra k ((_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictAway Q (e D)).Chart (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.algebraMap_mem_restrictAway Q (e D) h₁) (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.algebraMap_mem_restrictAway Q (e D) h₂)) :=
    ((algebraMap A _).comp (algebraMap k A)).toAlgebra
  have hrel := (hD.2.2.2 D hD' (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictAway Q (e D)) (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictAway_isRestriction Q (e D))) n n' _ _ (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.algebraMap_mem_restrictAway Q (e D) h₁)
    (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.algebraMap_mem_restrictAway Q (e D) h₂)
  haveI : IsReduced (Q.Chart h₁ h₂) := _root_.Desingularization.FunctorialResolution.GoodSetups.isReduced_chart Q h₁ h₂
  have hfg : letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂); Algebra.FiniteType k[X] (Q.Chart h₁ h₂) := by
    letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
    haveI : Algebra.FiniteType A Q.bigradedAlgebra := (Subalgebra.fg_iff_finiteType _).1 hFG
    haveI : Algebra.FiniteType A (Q.Chart h₁ h₂) := inferInstance
    haveI : IsScalarTower k A (Q.Chart h₁ h₂) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : Algebra.FiniteType k (Q.Chart h₁ h₂) := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
    haveI : IsScalarTower k k[X] (Q.Chart h₁ h₂) := IsScalarTower.of_algebraMap_eq fun c => by
      rw [show algebraMap k[X] (Q.Chart h₁ h₂) (algebraMap k k[X] c) =
        Polynomial.aeval (Q.chartParameter h₁ h₂) (algebraMap k k[X] c) from rfl, Polynomial.algebraMap_apply,
        Polynomial.aeval_C]
      rfl
    exact Algebra.FiniteType.of_restrictScalars_finiteType k k[X] _
  exact _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.fitting_idempotent_facts_of_localization (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictChart Q (e D) h₁ h₂) (fun a => _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictChart_algebraMap_base Q (e D) h₁ h₂ (algebraMap k A a)) _ _ _
    (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictChart_chartParameter Q (e D) h₁ h₂) (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictChart_elem_idempotent Q h₁ h₂ he hidem) (isIdempotentElem_reesElement he hidem |>.map _)
    (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.rees_chart_exceptionalGenerator_mem_nonZeroDivisors h₁ h₂) (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictChart_isLocalization Q h₁ h₂ he hidem) hfg D hrel.2

private theorem exists_pow_parameter_mem_weightedFittingIdeal [IsReduced K] (hft : Algebra.FiniteType k A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (hFG : Q.bigradedAlgebra.FG)
    (s : Finset ℕ) (e : ℕ → K) (hD : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    ∃ N : ℕ, Q.chartParameter h₁ h₂ ^ N ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e := by
  have hF := degreeZeroElement_fitting_facts k hft Q hFG s e hD h₁ h₂
  unfold _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal
  exact _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.exists_pow_mem_sum_span_idempotent_mul s (fun D => algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D))) (Q.chartParameter h₁ h₂)
    (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q h₁ h₂)
    (fun D hD' => by rw [degreeZeroElement_eq (hD.1 D hD').1]; exact (isIdempotentElem_reesElement (hD.1 D hD').1 (hD.1 D hD').2).map _)
    (by rw [← map_sum, sum_degreeZeroElement_eq_one k hD, map_one]) (fun D hD' => (hF D hD').2)

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K)

private theorem centre_pow_mem {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) (j : ℕ) :
    (c * c') ^ j ∈ Q.piece (j, j) := by
  have h := _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.ChartLifting.pow_mem_graded Q (Q.mul_mem_piece _ _ _ _ hc hc') j
  have e : j • (((0 + 1, 0) : ℕ × ℕ) + (0, 0 + 1)) = (j, j) := by ext <;> simp
  rw [e] at h; exact h

private theorem reesElement_centre_pow {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) (j : ℕ) :
    Q.generator (centre_pow_mem Q hc hc' j) = (Q.generator hc * Q.generator hc') ^ j := by
  rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedGenerator_mul Q hc hc', _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.ChartLifting.homogeneousElement_pow Q]
  exact _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.homogeneousElement_congr Q (by ext <;> simp) rfl _ _

private theorem le_integralClosureOfBlowupAlgebra (X : Subalgebra A K) (G : Set K) (g : K) : X ≤ _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (X : Set K) G g := fun x hx =>
  (integralClosure (Algebra.adjoin A ((X : Set K) ∪ (fun n => n * Ring.inverse g) '' G)) K).algebraMap_mem
    ⟨x, Algebra.subset_adjoin (Or.inl hx)⟩

private theorem mul_inverse_mem_integralClosure (X : Set K) (G : Set K) (g : K) {n : K} (hn : n ∈ G) :
    n * Ring.inverse g ∈ _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) X G g :=
  (integralClosure (Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)) K).algebraMap_mem
    ⟨_, Algebra.subset_adjoin (Or.inr ⟨n, hn, rfl⟩)⟩

private theorem exists_chart_representation {𝔈 : Submodule A K} {IS : Ideal A} (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {c c' : K} {hc : c ∈ Q.piece (0 + 1, 0)}
    {hc' : c' ∈ Q.piece (0, 0 + 1)} (hc𝔈 : c ∈ 𝔈) (hc'𝔈 : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) (hu : IsUnit (c * c'))
    {ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc'} (hX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ)
    (y : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')) :
    ∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)),
      ρ y = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j ∧
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (y : Localization.Away (c * c')) * (c * c') ^ j = x := by
  have hf : c * c' ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) := Submodule.mul_mem_mul hc𝔈 hc'𝔈
  obtain ⟨j, x, hx, hy⟩ := (_root_.Desingularization.FunctorialResolution.KaehlerRank.mem_normalizedBlowupChartAway_iff _ hf _).1 y.2
  have hxM : x ∈ Q.piece (j, j) := (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.mem_piece_iff_isIntegralOver Q 𝔈 IS hQ j x).2 hx
  refine ⟨j, x, hxM, hX.2.1 j x hxM y hy, ?_⟩
  rw [hy, map_mul, map_pow, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.awayToFractions_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.awayToFractions_invSelf, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu,
    one_pow, mul_one]

private theorem point_on_chart {𝔈 : Submodule A K} {IS : Ideal A} (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {mc : ℕ} (cc : Fin mc → K)
    (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0))
    (hc' : c' ∈ Q.piece (0, 0 + 1)) (hu : IsUnit (c * c'))
    {κ : Type u} [Field κ] (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) {Xs : Subalgebra A K} (hXs : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') ≤ Xs)
    (P₀ : Xs →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (hO : _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀) : IsUnit (P.eval (Q.generator hc * Q.generator hc')) := by
  obtain ⟨n, n', m₁, m₂, h₁, h₂, hPu⟩ := P.eval_spec
  set N := (n + 1) * (n' + 1) with hN
  have hμ' := Q.mul_mem_piece _ _ _ _ (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.ChartLifting.pow_mem_graded Q h₁ (n' + 1)) (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.ChartLifting.pow_mem_graded Q h₂ (n + 1))
  have hD : (n' + 1) • ((n + 1, 0) : ℕ × ℕ) + (n + 1) • ((0, n' + 1) : ℕ × ℕ) = (N, N) := by
    ext <;> simp [hN] <;> ring
  have hμ : m₁ ^ (n' + 1) * m₂ ^ (n + 1) ∈ Q.piece (N, N) := hD ▸ hμ'
  have evμ : P.eval (Q.generator hμ) = P.eval (Q.generator h₁) ^ (n' + 1) * P.eval (Q.generator h₂) ^ (n + 1) := by
    rw [← _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.homogeneousElement_congr Q hD rfl hμ' hμ, ← _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedGenerator_mul Q (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.ChartLifting.pow_mem_graded Q h₁ (n' + 1)) (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.ChartLifting.pow_mem_graded Q h₂ (n + 1)), ← _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.ChartLifting.homogeneousElement_pow Q h₁,
      ← _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.ChartLifting.homogeneousElement_pow Q h₂, map_mul, map_pow, map_pow]
  have uμ : IsUnit (P.eval (Q.generator hμ)) := by
    rw [evμ]; exact ((isUnit_of_mul_isUnit_left hPu).pow _).mul ((isUnit_of_mul_isUnit_right hPu).pow _)
  have hf : m₁ ^ (n' + 1) * m₂ ^ (n + 1) * Ring.inverse (c * c') ^ N ∈ Xs :=
    hXs (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.mul_inverse_pow_mem_generatedAlgebra Q 𝔈 IS hQ cc hspan (c * c') N hμ)
  have hfz : m₁ ^ (n' + 1) * m₂ ^ (n + 1) * Ring.inverse (c * c') ^ N *
      (c * c') ^ N = m₁ ^ (n' + 1) * m₂ ^ (n + 1) := by
    rw [mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow, mul_one]
  obtain ⟨ν, xa, xb, ha, hb, hrep, hne⟩ := hO.2 ⟨_, hf⟩
  have hrep' : m₁ ^ (n' + 1) * m₂ ^ (n + 1) * Ring.inverse (c * c') ^ N * xb = xa := hrep
  have hK : xa * (c * c') ^ N = xb * (m₁ ^ (n' + 1) * m₂ ^ (n + 1)) := by
    calc xa * (c * c') ^ N = (m₁ ^ (n' + 1) * m₂ ^ (n + 1) * Ring.inverse (c * c') ^ N *
          (c * c') ^ N) * xb := by rw [← hrep']; ring
      _ = _ := by rw [hfz, mul_comm]
  have hel := congrArg P.eval (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.ChartLifting.homogeneousElement_mul_eq Q ha (centre_pow_mem Q hc hc' N) hb hμ rfl hK)
  rw [RingHom.map_mul P.eval (Q.generator ha), RingHom.map_mul P.eval (Q.generator hb)] at hel
  have hz0 : P.eval (Q.generator (centre_pow_mem Q hc hc' N)) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hel; exact mul_ne_zero hne uμ.ne_zero hel.symm
  have h1 := hO.1 ⟨_, hf⟩ (N, N) _ _ hμ (centre_pow_mem Q hc hc' N) hfz hz0
  have hn1 : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P.eval (Q.generator (centre_pow_mem Q hc hc' N))) = 1 := by
    have e := congrArg _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm h1
    rw [_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.isUnit_iff_hahnNorm_eq_one.1 uμ] at e
    have := _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one (P₀ ⟨_, hf⟩); have := _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg (P₀ ⟨_, hf⟩)
    have := _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one (P.eval (Q.generator (centre_pow_mem Q hc hc' N))); have := _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg (P.eval (Q.generator (centre_pow_mem Q hc hc' N)))
    nlinarith
  have hU := _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.isUnit_iff_hahnNorm_eq_one.2 hn1
  rw [reesElement_centre_pow Q hc hc' N, map_pow] at hU
  exact (isUnit_pow_iff (by positivity)).1 hU

private theorem eval_chart_eq_mul_of_mem {𝔈 : Submodule A K} {IS : Ideal A} (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {c c' : K} {hc : c ∈ Q.piece (0 + 1, 0)}
    {hc' : c' ∈ Q.piece (0, 0 + 1)} (hc𝔈 : c ∈ 𝔈) (hc'𝔈 : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) (hu : IsUnit (c * c'))
    {ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc'} (hX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ)
    {κ : Type u} [Field κ] (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (φ : Q.Chart hc hc' →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
    (hφ : ∀ s, P.eval s = φ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') s)) (hW : IsUnit (P.eval (Q.generator hc * Q.generator hc')))
    {Xs : Subalgebra A K} (P₀ : Xs →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (hO : _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀) (a g : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c'))
    (hgu : IsUnit (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c'))))
    (hau : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (a : Localization.Away (c * c')) *
      Ring.inverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c'))) ∈ Xs) :
    (φ (ρ g) ≠ 0 → φ (ρ a) = P₀ ⟨_, hau⟩ * φ (ρ g)) ∧ (φ (ρ g) = 0 → φ (ρ a) = 0) := by
  obtain ⟨j₁, x₁, h₁, hρa, hKa⟩ := exists_chart_representation Q hQ hc𝔈 hc'𝔈 hu hX a
  obtain ⟨j₂, x₂, h₂, hρg, hKg⟩ := exists_chart_representation Q hQ hc𝔈 hc'𝔈 hu hX g
  set W := P.eval (Q.generator hc * Q.generator hc') with hWdef
  set V := φ (IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc')) with hVdef
  have hVW : V * W = 1 := _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.ChartLifting.eval_inverse_mul Q hc hc' P φ hφ
  have ea : φ (ρ a) * W ^ j₁ = P.eval (Q.generator h₁) := _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.ChartLifting.eval_chartElement Q hc hc' P φ hφ h₁ hρa
  have eg : φ (ρ g) * W ^ j₂ = P.eval (Q.generator h₂) := _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.ChartLifting.eval_chartElement Q hc hc' P φ hφ h₂ hρg
  set ta := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (a : Localization.Away (c * c'))
  set tg := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c'))
  have hug : ta * Ring.inverse tg * tg = ta := by rw [mul_assoc, Ring.inverse_mul_cancel _ hgu, mul_one]
  have key : ta * Ring.inverse tg * (x₂ * (c * c') ^ j₁) = x₁ * (c * c') ^ j₂ := by
    rw [← hKa, ← hKg]
    calc ta * Ring.inverse tg * (tg * (c * c') ^ j₂ * (c * c') ^ j₁) =
          ta * Ring.inverse tg * tg * (c * c') ^ j₂ * (c * c') ^ j₁ := by ring
      _ = _ := by rw [hug]; ring
  have hW1 : ∀ j, IsUnit (W ^ j) := fun j => hW.pow j
  have m₂₁ : x₂ * (c * c') ^ j₁ ∈ Q.piece (j₁ + j₂, j₁ + j₂) := by
    have := Q.mul_mem_piece _ _ _ _ h₂ (centre_pow_mem Q hc hc' j₁)
    rwa [show ((j₂, j₂) : ℕ × ℕ) + (j₁, j₁) = (j₁ + j₂, j₁ + j₂) by ext <;> simp [add_comm]] at this
  have m₁₂ : x₁ * (c * c') ^ j₂ ∈ Q.piece (j₁ + j₂, j₁ + j₂) := by
    have := Q.mul_mem_piece _ _ _ _ h₁ (centre_pow_mem Q hc hc' j₂)
    rwa [show ((j₁, j₁) : ℕ × ℕ) + (j₂, j₂) = (j₁ + j₂, j₁ + j₂) by ext <;> simp] at this
  have e21 : P.eval (Q.generator m₂₁) = P.eval (Q.generator h₂) * W ^ j₁ := by
    rw [hWdef, ← map_pow P.eval (Q.generator hc * Q.generator hc') j₁, ← reesElement_centre_pow Q hc hc' j₁, ← RingHom.map_mul P.eval, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedGenerator_mul Q]
    exact congrArg P.eval (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.homogeneousElement_congr Q (by ext <;> simp [add_comm]) rfl _ _)
  have e12 : P.eval (Q.generator m₁₂) = P.eval (Q.generator h₁) * W ^ j₂ := by
    rw [hWdef, ← map_pow P.eval (Q.generator hc * Q.generator hc') j₂, ← reesElement_centre_pow Q hc hc' j₂, ← RingHom.map_mul P.eval, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedGenerator_mul Q]
  constructor
  · intro hg0
    have hne : P.eval (Q.generator m₂₁) ≠ 0 := by
      rw [e21, ← eg]; exact mul_ne_zero (mul_ne_zero hg0 (hW1 j₂).ne_zero) (hW1 j₁).ne_zero
    have E := hO.1 ⟨_, hau⟩ _ _ _ m₁₂ m₂₁ key hne
    rw [e21, e12, ← ea, ← eg] at E
    have hp : V ^ j₁ * W ^ j₁ = 1 := by rw [← mul_pow, hVW, one_pow]
    have hq : V ^ j₂ * W ^ j₂ = 1 := by rw [← mul_pow, hVW, one_pow]
    linear_combination (V ^ j₁ * V ^ j₂) * E + (P₀ ⟨_, hau⟩ * φ (ρ g) - φ (ρ a)) * (V ^ j₂ * W ^ j₂) * hp +
      (P₀ ⟨_, hau⟩ * φ (ρ g) - φ (ρ a)) * hq
  · intro hg0
    obtain ⟨ν, xa, xb, ha, hb, hrep, hne⟩ := hO.2 ⟨_, hau⟩
    have hrep' : ta * Ring.inverse tg * xb = xa := hrep
    have hK : xa * (x₂ * (c * c') ^ j₁) = xb * (x₁ * (c * c') ^ j₂) := by
      rw [← hrep', ← key]; ring
    have hel := congrArg P.eval (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.ChartLifting.homogeneousElement_mul_eq Q ha m₂₁ hb m₁₂ rfl hK)
    rw [RingHom.map_mul P.eval (Q.generator ha), RingHom.map_mul P.eval (Q.generator hb), e21, e12, ← eg, hg0, zero_mul, zero_mul,
      mul_zero] at hel
    have h1 : P.eval (Q.generator h₁) = 0 := by
      rcases mul_eq_zero.1 hel.symm with h | h
      · exact absurd h hne
      · rcases mul_eq_zero.1 h with h' | h'
        · exact h'
        · exact absurd h' (hW1 j₂).ne_zero
    rw [← ea] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h (hW1 j₁).ne_zero

end

end

end

section

noncomputable section

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.lift_to_normalized_charts : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ArcLiftsToCharts.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP
    mc cc hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgn toR Tch κ _ _ hκ P t P₀ hG hO
  letI : Algebra k (Q.Chart hc hc') := _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra hc hc'
  letI : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) :=
    ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp
      (algebraMap k (Q.Chart hc hc'))).toAlgebra
  haveI := hft
  haveI : IsArtinianRing K := hR.1
  haveI : IsReduced K := hR.2.1
  have hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS := hR.2.2.1
  have hXs : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') ≤ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g := le_integralClosureOfBlowupAlgebra _ _ _
  have hW := point_on_chart Q hQ cc hspan hc hc' hu P hXs P₀ hO
  set φ : Q.Chart hc hc' →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ := IsLocalization.Away.lift (Q.generator hc * Q.generator hc') hW with hφdef
  have hφ : ∀ x, P.eval x = φ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') x) := fun x =>
    (IsLocalization.Away.lift_eq (Q.generator hc * Q.generator hc') hW x).symm
  have hgu : IsUnit (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c'))) := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.isUnit_of_mem_nonZeroDivisors hgn
  have memU : ∀ a ∈ Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e),
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (a : Localization.Away (c * c')) *
        Ring.inverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c'))) ∈
        _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g := fun a ha =>
    mul_inverse_mem_integralClosure _ _ _ (Set.mem_image_of_mem _ ha)
  have hrl := fun a ha => eval_chart_eq_mul_of_mem Q hQ hc𝔈 hc'𝔈 hu hXX P φ hφ hW P₀ hO a g hgu (memU a ha)
  have hFG : Q.bigradedAlgebra.FG := hR.2.2.2.2.2.2.1
  have hdesc := _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.map_comap_weightedFittingIdeal Q hc hc' k hFG s e ρ hXX.2.2
  have hspanφ : ∀ (B : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ → Prop), B 0 → (∀ x y, B (φ x) → B (φ y) → B (φ (x + y))) →
      (∀ r x, B (φ x) → B (φ (r * x))) → (∀ a ∈ Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e), B (φ (ρ a))) →
      ∀ x ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e, B (φ x) := by
    intro B h0 hadd hmul hgen x hx
    rw [← hdesc] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      exact hgen a ha
    | zero => rw [map_zero]; exact h0
    | add x y _ _ hx hy => exact hadd x y hx hy
    | smul r x _ hx => exact hmul r x hx
  have hT : φ (Q.chartParameter hc hc') = t := _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.eval_chartParameter hc hc' P hG.2.1 φ hφ
  have hg0 : φ (ρ g) ≠ 0 := by
    intro h0
    obtain ⟨N, hN⟩ := exists_pow_parameter_mem_weightedFittingIdeal k hft Q hFG s e hD hc hc'
    have hz := hspanφ (fun z => z = 0) rfl (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
      (fun r x hx => by rw [map_mul, hx, mul_zero]) (fun a ha => (hrl a ha).2 h0) _ hN
    rw [map_pow, hT] at hz
    have := hG.2.2.2.1
    rw [pow_eq_zero_iff', _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_eq_zero_iff.2 hz.1] at *
    exact lt_irrefl _ this
  have hB : ∀ x ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (φ x) ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (φ (ρ g)) := by
    refine hspanφ (fun z => _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm z ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (φ (ρ g))) (by rw [_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_zero]; exact _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _)
      (fun x y hx hy => by rw [map_add]; exact (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_add_le_max _ _).trans (max_le hx hy))
      (fun r x hx => by
        rw [map_mul, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul]
        calc _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (φ r) * _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (φ x) ≤ 1 * _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (φ x) := mul_le_mul_of_nonneg_right (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one _) (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact hx)
      (fun a ha => by
        rw [(hrl a ha).1 hg0, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul]
        calc _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ _) * _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (φ (ρ g)) ≤ 1 * _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (φ (ρ g)) := mul_le_mul_of_nonneg_right (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one _) (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _)
          _ = _ := one_mul _)
  let φk : Q.Chart hc hc' →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ :=
    { φ with
      commutes' := fun r => by
        show φ (algebraMap A (Q.Chart hc hc') (algebraMap k A r)) = _
        rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart hc hc'), ← hφ]
        exact hG.1 r }
  have hs : φk (ρ g) ≠ 0 := hg0
  have hS : ∀ x ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g),
      ∃ c₀, _root_.Desingularization.FunctorialResolution.FormalTubes.ArcNorms.localizedArc φk (ρ g) hs x = algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (FractionRing (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) c₀ := by
    refine _root_.Desingularization.FunctorialResolution.FormalTubes.ArcNorms.localizedArc_mem_range_of_mem_adjoin φk hs _ ?_
    rintro _ ⟨a, ha, rfl⟩
    have := _root_.Desingularization.FunctorialResolution.FormalTubes.ArcNorms.localizedArc_mem_range_of_hahnNorm_le φk hs a 1 (by rw [pow_one]; exact hB a ha)
    rwa [pow_one] at this
  have hz : ∀ z : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g), ∃ c₀,
      _root_.Desingularization.FunctorialResolution.FormalTubes.ArcNorms.localizedArc φk (ρ g) hs (z : Localization.Away (ρ g)) = algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (FractionRing (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) c₀ :=
    fun z => _root_.Desingularization.FunctorialResolution.FormalTubes.ArcNorms.localizedArc_mem_range_of_isIntegral φk hs _ hS _ ((Subalgebra.mem_restrictScalars (R := Q.Chart hc hc')).1 z.2)
  have hinj : Function.Injective (algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (FractionRing (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ))) := IsFractionRing.injective _ _
  let R₀ := (algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (FractionRing (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ))).range
  let eq : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ ≃+* R₀ := RingEquiv.ofBijective (algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (FractionRing (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ))).rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), (algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (FractionRing (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ))).rangeRestrict_surjective⟩
  let Yr : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g) →+* R₀ :=
    ((_root_.Desingularization.FunctorialResolution.FormalTubes.ArcNorms.localizedArc φk (ρ g) hs).comp (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)).val.toRingHom).codRestrict R₀
      (fun z => by
        obtain ⟨c₀, hc₀⟩ := hz z
        exact ⟨c₀, hc₀.symm⟩)
  let θ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g) →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ := eq.symm.toRingHom.comp Yr
  have hθ : ∀ z, algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (FractionRing (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (θ z) =
      _root_.Desingularization.FunctorialResolution.FormalTubes.ArcNorms.localizedArc φk (ρ g) hs (z : Localization.Away (ρ g)) := by
    intro z
    have h1 : ((eq (θ z) : R₀) : FractionRing (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) = algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (FractionRing (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (θ z) := rfl
    have h2 : eq (θ z) = Yr z := by simp [θ]
    rw [← h1, h2]
    rfl
  have hθφ : ∀ x, θ (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) x) = φ x := by
    intro x
    apply hinj
    rw [hθ]
    exact _root_.Desingularization.FunctorialResolution.FormalTubes.ArcNorms.localizedArc_algebraMap φk hs x
  let η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g) →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ :=
    { θ with
      commutes' := fun r => by
        show θ (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))
          (algebraMap k (Q.Chart hc hc') r)) = _
        rw [hθφ]; exact φk.commutes r }
  refine ⟨η, fun x => ?_⟩
  show P.eval x = θ (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))
    (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') x))
  rw [hθφ, hφ]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jet_attainment_of_lift : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsAttainBoundOfLiftAndDescent.{u} := fun hV hPt hF hLi hDe =>
  _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.second_charts_attain_bound_of_local hV (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.local_jet_attainment_of_point_localization hPt (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.descended_attainment_of_lift hF hLi hDe))

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jet_attainment_of_steps : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsAttainBoundOfDescent.{u} := fun hV hPt hF hDe => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jet_attainment_of_lift hV hPt hF _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.lift_to_normalized_charts hDe

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.descended_attainment : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebraAttainsBoundOfArcs.{u} := fun hF hDe => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.descended_attainment_of_lift hF _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.lift_to_normalized_charts hDe

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.JetAttainment.DescendedAttainment
