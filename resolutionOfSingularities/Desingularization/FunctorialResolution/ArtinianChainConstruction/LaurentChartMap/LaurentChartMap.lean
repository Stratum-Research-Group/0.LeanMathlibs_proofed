import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.FittingDimension
import Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedChartRegularity
import Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedChartRegularityFromParts
import Desingularization.FunctorialResolution.BlowupChartTransport.ChartPointEquations
import Desingularization.FunctorialResolution.BlowupChartTransport.ChartRegularityByDescent
import Desingularization.FunctorialResolution.BlowupChartTransport.RingEquivalences
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChainConstruction.LaurentTorus.LaurentTorus
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSets
import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingValueAtArcs
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.LaurentDescent.MultiLaurentLocalization
import Desingularization.FunctorialResolution.LaurentDescent.RegularityDescent
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedChartIdeals.FittingNilpotence
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PointLifting.GradedPowers
import Desingularization.FunctorialResolution.SmoothPairIndependence.GoodPoints
import Desingularization.FunctorialResolution.ValuativeIdealBounds.EmbeddingRelation
import Desingularization.FunctorialResolution.ValuativeIdealBounds.NonZeroDivisorsAndSpans
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.LaurentChartMap
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

open AddMonoidAlgebra in
private lemma weightedFittingIdeal_map_le (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (hFG : Q.bigradedAlgebra.FG)
    {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1))
    (s : Finset ℕ) (e : ℕ → K) (he : ∀ D ∈ s, e D ∈ Q.piece 0) :
    (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e).map (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction Q hc hc') ≤
      (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e).map (algebraMap _ (AddMonoidAlgebra (Q.Chart hc hc') (ℤ × ℤ))) := by
  unfold _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal
  revert he
  induction s using Finset.induction_on with
  | empty => intro _; rw [Finset.sum_empty, Submodule.zero_eq_bot, Ideal.map_bot]; exact bot_le
  | @insert D s hD ih =>
    intro he
    rw [Finset.sum_insert hD]
    refine _root_.Desingularization.FunctorialResolution.ChainConstruction.LaurentTorus.add_map_coaction_le _ (_root_.Desingularization.FunctorialResolution.ChainConstruction.LaurentTorus.mul_map_coaction_le _ ?_ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.map_chartCoaction_exceptional_mul_fitting_le Q hc hc' k hFG D))
      (ih (fun D' hD' => he D' (Finset.mem_insert_of_mem hD')))
    refine _root_.Desingularization.FunctorialResolution.ChainConstruction.LaurentTorus.span_map_coaction_le_of_invariant _ _ ?_
    have h0 : e D ∈ Q.piece ((0 : ℕ), (0 : ℕ)) := he D (Finset.mem_insert_self D s)
    have hel : _root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D) = Q.generator h0 := by
      unfold _root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement; rw [dif_pos (he D (Finset.mem_insert_self D s))]
    rw [hel]
    simpa only [pow_zero, mul_one] using _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_degreeZero_element Q hc hc' h0

end

end

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.exists_laurentEquiv_normalizedBlowupChart : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedChartLaurentDecomposition.{u} := by
  intro k _ A K _ _ _ _ _ 𝔈 IS Q hFG s e he c c' hc hc' ρ hX g
  have hU₁ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.isUnit_firstGenerator Q hc hc'
  have hU₂ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.isUnit_secondGenerator Q hc hc'
  exact _root_.Desingularization.FunctorialResolution.ChainConstruction.LaurentTorus.exists_laurent_equiv (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_isTorusCoaction Q hc hc') hU₁.unit hU₂.unit
    (by rw [IsUnit.unit_spec]; exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_firstGenerator Q hc hc') (by rw [IsUnit.unit_spec]; exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_secondGenerator Q hc hc')
    ρ hX.1 (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_eq_single_zero_iff Q hc hc' ρ hX.2.2) _ (weightedFittingIdeal_map_le k Q hFG hc hc' s e he) g

section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {c c' : K}
  (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1))

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.awayMapNormalizedChart {R : Type u} [CommRing R] (ρ : R →+* Q.Chart hc hc') (I : Ideal (Q.Chart hc hc')) (g : R) :
    _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g →+* _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) :=
  ((Localization.awayMap ρ g).comp (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g).val.toRingHom).codRestrict _
    (fun y => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.awayMap_mem_normalizedBlowupChartSubalgebra ρ I g y y.2)

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.awayMapNormalizedChart_coe {R : Type u} [CommRing R] (ρ : R →+* Q.Chart hc hc') (I : Ideal (Q.Chart hc hc')) (g : R)
    (y : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g) :
    ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.awayMapNormalizedChart hc hc' ρ I g y : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) : Localization.Away (ρ g)) = Localization.awayMap ρ g y := rfl

private theorem exists_point_over {R : Type u} [CommRing R] (ρ : R →+* Q.Chart hc hc') (I : Ideal (Q.Chart hc hc')) (g : R)
    (tK : Localization.Away g →+* K)
    (hE : ∀ (y : Localization.Away g) {ν : ℕ × ℕ} {xa xb : K} (ha : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν), tK y * xb = xa →
      Localization.awayMap ρ g y * algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (algebraMap Q.bigradedAlgebra _ (Q.generator hb)) =
        algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (algebraMap Q.bigradedAlgebra _ (Q.generator ha)))
    (hE' : ∀ y : Localization.Away g, ∃ (ν : ℕ × ℕ) (xa xb : K) (_ : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν),
      tK y * xb = xa ∧ ∃ (m : ℕ) (w : Q.Chart hc hc'), IsUnit w ∧
        algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb) = ρ g ^ m * w)
    {Xg : Subalgebra A K} (φ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g ≃+* Xg)
    (hφ : ∀ y, (φ y : K) = tK (y : Localization.Away g))
    {κ : Type u} [Field κ] (η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ))
    (hPη : ∀ x, P.eval x = η (algebraMap (Q.Chart hc hc') _ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') x)))
    (hg0 : η (algebraMap (Q.Chart hc hc') _ (ρ g)) ≠ 0) :
    _root_.Desingularization.FunctorialResolution.PointLiesOver P ((η.comp (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.awayMapNormalizedChart hc hc' ρ I g)).comp (φ.symm : Xg →+* _)) := by
  have hy : ∀ f : Xg, tK ((φ.symm f : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g) : Localization.Away g) = (f : K) :=
    fun f => by rw [← hφ, RingEquiv.apply_symm_apply]
  refine ⟨fun f ν xa xb ha hb hfx _ => ?_, fun f => ?_⟩
  · have hE1 := hE ((φ.symm f : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g) : Localization.Away g) ha hb
      (by rw [hy]; exact hfx)
    have hN : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.awayMapNormalizedChart hc hc' ρ I g (φ.symm f) *
        algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) (algebraMap Q.bigradedAlgebra _ (Q.generator hb)) =
        algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) (algebraMap Q.bigradedAlgebra _ (Q.generator ha)) :=
      Subtype.ext (by rw [MulMemClass.coe_mul]; exact hE1)
    rw [hPη, hPη, ← hN, map_mul]
    rfl
  · have h := hE' ((φ.symm f : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g) : Localization.Away g)
    obtain ⟨ν, xa, xb, ha, hb, hrep, m, w, hw, hel⟩ := h
    refine ⟨ν, xa, xb, ha, hb, by rwa [hy] at hrep, ?_⟩
    rw [hPη, hel, map_mul (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g))),
      map_pow (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g))), map_mul η, map_pow η]
    exact mul_ne_zero (pow_ne_zero _ hg0) ((hw.map _).map η).ne_zero

private theorem chartAwayMap_embedding_relation {R : Type u} [CommRing R] (ρ : R →+* Q.Chart hc hc') (I : Ideal (Q.Chart hc hc')) (g : R)
    (tK : Localization.Away g →+* K)
    (hE : ∀ (y : Localization.Away g) {ν : ℕ × ℕ} {xa xb : K} (ha : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν), tK y * xb = xa →
      Localization.awayMap ρ g y * algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (algebraMap Q.bigradedAlgebra _ (Q.generator hb)) =
        algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (algebraMap Q.bigradedAlgebra _ (Q.generator ha)))
    (hE' : ∀ y : Localization.Away g, ∃ (ν : ℕ × ℕ) (xa xb : K) (_ : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν),
      tK y * xb = xa ∧ ∃ (m : ℕ) (w : Q.Chart hc hc'), IsUnit w ∧
        algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb) = ρ g ^ m * w)
    (y : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g) (r : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g))
    (hr : _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.EmbeddingRelation ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g))).comp (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')))
      (tK (y : Localization.Away g)) r) : r = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.awayMapNormalizedChart hc hc' ρ I g y := by
  have h := hE' (y : Localization.Away g)
  obtain ⟨ν, xa, xb, ha, hb, hrep, m, w, hw, hel⟩ := h
  have hE1 := hE (y : Localization.Away g) ha hb hrep
  have h1 := congrArg (fun z : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) => (z : Localization.Away (ρ g))) (hr ν xa xb ha hb hrep)
  simp only [RingHom.comp_apply, MulMemClass.coe_mul] at h1
  have hU : IsUnit (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (algebraMap Q.bigradedAlgebra _ (Q.generator hb))) := by
    rw [hel, map_mul (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g))),
      map_pow (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)))]
    exact ((IsLocalization.Away.algebraMap_isUnit (ρ g)).pow m).mul (hw.map _)
  apply Subtype.ext
  rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.awayMapNormalizedChart_coe]
  exact hU.mul_left_inj.1 (h1.trans hE1.symm)

private theorem chartMap_ne_zero_of_chartT_ne_zero {R : Type u} [CommRing R] (ρ : R →+* Q.Chart hc hc') (I : Ideal (Q.Chart hc hc')) (g : R)
    {N : ℕ} (hN : Q.chartParameter hc hc' ^ N ∈ I) {κ : Type u} [Field κ] (η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
    (hT : η (algebraMap (Q.Chart hc hc') _ (Q.chartParameter hc hc')) ≠ 0) :
    η (algebraMap (Q.Chart hc hc') _ (ρ g)) ≠ 0 := by
  set z : Localization.Away (ρ g) :=
    algebraMap (Q.Chart hc hc') _ (Q.chartParameter hc hc' ^ N) * IsLocalization.Away.invSelf (ρ g) with hz
  have hzB : z ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I (ρ g) := Algebra.subset_adjoin ⟨_, hN, rfl⟩
  have hzN : z ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) := isIntegral_algebraMap (R := _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I (ρ g)) (x := ⟨z, hzB⟩)
  have e : algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) (ρ g) * ⟨z, hzN⟩ =
      algebraMap (Q.Chart hc hc') _ (Q.chartParameter hc hc') ^ N := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    show algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ g) * z =
      algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (Q.chartParameter hc hc') ^ N
    rw [hz, map_pow (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)))]
    have hi := IsLocalization.Away.mul_invSelf (S := Localization.Away (ρ g)) (ρ g)
    linear_combination (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (Q.chartParameter hc hc') ^ N) * hi
  intro h0
  apply pow_ne_zero N hT
  rw [← map_pow, ← e, map_mul, h0, zero_mul]

private theorem algebraMap_reesElement_shift_eq_chartT_mul {n n' : ℕ} {x : K} (h : x ∈ Q.piece (n, n' + 1)) :
    algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator (Q.piece_step n n' h)) =
      Q.chartParameter hc hc' * algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator h) := by
  have eS : Q.generator (Q.piece_step n n' h) * (Q.generator hc * Q.generator hc') = Q.generator (Q.piece_step 0 0 hc') * Q.generator hc * Q.generator h := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, _root_.Desingularization.FunctorialResolution.BlowupChartTransport.coe_gradedElement, AddMonoidAlgebra.single_mul_single]
    congr 1
    · ext <;> (simp; try ring)
    · ring
  have w := IsLocalization.Away.mul_invSelf (S := Q.Chart hc hc') (Q.generator hc * Q.generator hc')
  have eS' := congrArg (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) eS
  unfold _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.chartParameter
  simp only [map_mul] at eS' w ⊢
  linear_combination (IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc')) * eS' -
    algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator (Q.piece_step n n' h)) * w

private theorem mul_ofIdeal_le (𝔈 : Submodule A K) (IS : Ideal A) : 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ≤ 𝔈 := by
  refine Submodule.mul_le.2 fun m hm n hn => ?_
  obtain ⟨i, -, rfl⟩ := hn
  rw [Algebra.linearMap_apply, mul_comm, ← Algebra.smul_def]
  exact 𝔈.smul_mem i hm

private theorem exists_chartT_eq {𝔈 : Submodule A K} {IS : Ideal A} (hc'𝔈 : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) (hu : IsUnit (c * c'))
    {ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc'} (hXX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ) :
    ∃ (r₀ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')) (v : Q.Chart hc hc'),
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (r₀ : Localization.Away (c * c')) = c' * Ring.inverse c ∧ Q.chartParameter hc hc' = ρ r₀ * v := by
  have hx1 : c' * c' ∈ Q.piece (1, 1) := _root_.Desingularization.FunctorialResolution.PointLifting.mul_mem_graded Q (Q.piece_step 0 0 hc') hc'
  have hc'E : c' ∈ 𝔈 := mul_ofIdeal_le 𝔈 IS hc'𝔈
  have hA : algebraMap K (Localization.Away (c * c')) (c' * c') * IsLocalization.Away.invSelf (c * c') ∈
      Algebra.adjoin A {x | ∃ g ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS),
        x = algebraMap K (Localization.Away (c * c')) g * IsLocalization.Away.invSelf (c * c')} :=
    Algebra.subset_adjoin ⟨_, Submodule.mul_mem_mul hc'E hc'𝔈, rfl⟩
  have hmem : algebraMap K (Localization.Away (c * c')) (c' * c') * IsLocalization.Away.invSelf (c * c') ^ 1 ∈
      _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') := by
    rw [pow_one]
    exact isIntegral_algebraMap (R := Algebra.adjoin A _) (x := ⟨_, hA⟩)
  refine ⟨⟨_, hmem⟩, algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc) ^ 2 *
    IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc'), ?_, ?_⟩
  · show _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu _ = _
    rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.awayLift_algebraMap_mul_invSelf_pow, pow_one]
    have hc1 := Ring.mul_inverse_cancel _ (isUnit_of_mul_isUnit_left hu)
    have hcc := Ring.mul_inverse_cancel _ hu
    linear_combination (-(c' * c' * Ring.inverse (c * c'))) * hc1 + (c' * Ring.inverse c) * hcc
  · rw [hXX.2.1 1 _ hx1 ⟨_, hmem⟩ rfl]
    have eS : Q.generator hx1 = Q.generator (Q.piece_step 0 0 hc') * Q.generator hc' := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, _root_.Desingularization.FunctorialResolution.BlowupChartTransport.coe_gradedElement, AddMonoidAlgebra.single_mul_single]
      rfl
    have w := IsLocalization.Away.mul_invSelf (S := Q.Chart hc hc') (Q.generator hc * Q.generator hc')
    rw [map_mul] at w
    rw [eS]
    unfold _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.chartParameter
    simp only [map_mul]
    linear_combination (-(algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator (Q.piece_step 0 0 hc')) *
      algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc'))) * w

end

end

section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private theorem chartAwayLift_algebraMap_eq (𝔈 : Submodule A K) (IS : Ideal A) (c c' : K) (hu : IsUnit (c * c'))
    (g : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c'))
    (hgu : IsUnit (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')))) (z : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu (algebraMap _ (Localization.Away g) z) = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (z : Localization.Away (c * c')) :=
  IsLocalization.Away.lift_eq _ _ _

private theorem chartAwayLift_injective (𝔈 : Submodule A K) (IS : Ideal A) (c c' : K) (hu : IsUnit (c * c'))
    (g : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c'))
    (hgu : IsUnit (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')))) :
    Function.Injective (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (Submonoid.powers g) y
  have h1 := congrArg (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu) hrs
  rw [map_mul, hy, zero_mul, chartAwayLift_algebraMap_eq] at h1
  have hr : r = 0 := Subtype.ext (by
    rw [← _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.algebraMap_awayLift (c * c') hu (r : Localization.Away (c * c')), ← h1, map_zero]; rfl)
  rw [hr, map_zero] at hrs
  exact (IsLocalization.map_units (Localization.Away g) s).mul_left_eq_zero.1 hrs

private theorem exists_chartT_pow_mem_weightedFittingIdeal_of_rDatum (k : Type u) [Field k] [Algebra k A] (hft : Algebra.FiniteType k A) (𝔈 : Submodule A K)
    (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS) (s : Finset ℕ) (e : ℕ → K) (hD : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e)
    {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    ∃ N : ℕ, Q.chartParameter h₁ h₂ ^ N ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e := by
  have hF := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.degreeZeroElement_mul_chartFittingIdeal k A K hft 𝔈 IS Q hR s e hD h₁ h₂
  unfold _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal
  exact _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.exists_pow_mem_sum_span_idempotent_mul s (fun D => algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D))) (Q.chartParameter h₁ h₂)
    (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q h₁ h₂)
    (fun D hD' => by
      rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.degreeZeroElement_eq_reesElement (hD.1 D hD').1]; exact (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.isIdempotentElem_reesElement (hD.1 D hD').1 (hD.1 D hD').2).map _)
    (by rw [← map_sum, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.sum_degreeZeroElement_eq_one k hD, map_one]) (fun D hD' => (hF D hD').2)

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {c c' : K}
  (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1))

private theorem mem_span_of_awayMap_relations {k : Type u} [Field k] [Algebra k A] {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)]
    (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ)
    {R : Type u} [CommRing R] (ρ : R →+* Q.Chart hc hc') (I : Ideal (Q.Chart hc hc')) (g : R)
    [Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g))]
    (hkN : ∀ c0 : k, algebraMap k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) c0 =
      algebraMap (Q.Chart hc hc') _ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (algebraMap A Q.bigradedAlgebra (algebraMap k A c0))))
    (tK : Localization.Away g →+* K)
    (hE : ∀ (y : Localization.Away g) {ν : ℕ × ℕ} {xa xb : K} (ha : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν), tK y * xb = xa →
      Localization.awayMap ρ g y * algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (algebraMap Q.bigradedAlgebra _ (Q.generator hb)) =
        algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (algebraMap Q.bigradedAlgebra _ (Q.generator ha)))
    (hE' : ∀ y : Localization.Away g, ∃ (ν : ℕ × ℕ) (xa xb : K) (_ : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν),
      tK y * xb = xa ∧ ∃ (m : ℕ) (w : Q.Chart hc hc'), IsUnit w ∧
        algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb) = ρ g ^ m * w)
    {Xg : Subalgebra A K} (φ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g ≃+* Xg)
    (hφ : ∀ y, (φ y : K) = tK (y : Localization.Away g)) {N : ℕ} (hN : Q.chartParameter hc hc' ^ N ∈ I)
    (y : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g) (hy : tK (y : Localization.Away g) ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d Xg) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.awayMapNormalizedChart hc hc' ρ I g y ∈ _root_.Desingularization.FunctorialResolution.jetIdealSet S Ach J d
        ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g))).comp (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')))
        (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) (Q.chartParameter hc hc')) := by
  intro κ _ _ hκ η ht0 ht1 P hPη i₀ y' hy'
  obtain ⟨hf, H⟩ := hy
  have hTne : η (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) (Q.chartParameter hc hc')) ≠ 0 := by
    intro h0; rw [h0] at ht0; simp [_root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm] at ht0
  have hg0 := chartMap_ne_zero_of_chartT_ne_zero hc hc' ρ I g hN (η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) hTne
  have hOver := exists_point_over hc hc' ρ I g tK hE hE' φ hφ (η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) P hPη hg0
  have hk : ∀ c0 : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c0)) = algebraMap k (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) c0 := by
    intro c0
    rw [hPη, ← AlgHom.commutes η c0, hkN]
    rfl
  have hT : P.HasParameter (η (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) (Q.chartParameter hc hc'))) := by
    intro n n' x hx
    rw [hPη, hPη]
    show η (algebraMap (Q.Chart hc hc') _ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator (Q.piece_step n n' hx)))) =
      _ * η (algebraMap (Q.Chart hc hc') _ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx)))
    rw [algebraMap_reesElement_shift_eq_chartT_mul hc hc' hx, map_mul (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g))), map_mul η]
  have hGood := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.goodPoint_of_parameter Q S P _ hk hT ht0 ht1
  have := H κ hκ P _ _ hGood hOver i₀ y' hy'
  have hφy : (φ.symm : Xg →+* _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g) ⟨_, hf⟩ = y := by
    show φ.symm ⟨_, hf⟩ = y
    rw [RingEquiv.symm_apply_eq]; exact Subtype.ext (hφ y).symm
  have e2 : (((η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ).comp (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.awayMapNormalizedChart hc hc' ρ I g)).comp
      (φ.symm : Xg →+* _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g)) ⟨_, hf⟩ =
        (η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.awayMapNormalizedChart hc hc' ρ I g y) :=
    congrArg (fun z => (η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.awayMapNormalizedChart hc hc' ρ I g z)) hφy
  exact le_of_eq_of_le (congrArg _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm e2).symm this

end

end

section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K}

private theorem span_eq_of_ringEquiv {N0 N1 : Type u} [CommRing N0] [CommRing N1] (awN : N0 →+* N1) (toR : Q.bigradedAlgebra →+* N1)
    (tK : N0 → K) {Xg : Subalgebra A K} (φ : N0 ≃+* Xg) (hφ : ∀ y, (φ y : K) = tK y) (JV : Set K) (Psi : Set N1)
    (G : Finset Xg) (hG : ∀ h ∈ G, (h : K) ∈ JV)
    (hsub : ∀ f ∈ Psi, f ∈ Ideal.span {r : N1 | ∃ h ∈ G, _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.EmbeddingRelation toR (h : K) r})
    (hemb : ∀ (y : N0) (r : N1), _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.EmbeddingRelation toR (tK y) r → r = awN y)
    (hmem : ∀ y : N0, tK y ∈ JV → awN y ∈ Psi) :
    Ideal.span Psi = (Ideal.span {y : N0 | tK y ∈ JV}).map awN := by
  apply le_antisymm
  · refine Ideal.span_le.2 fun f hf => ?_
    refine (Ideal.span_le.2 ?_) (hsub f hf)
    rintro r ⟨h, hhG, hr⟩
    have hyh : tK (φ.symm h) = (h : K) := by rw [← hφ, RingEquiv.apply_symm_apply]
    rw [← hyh] at hr
    rw [hemb _ r hr]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (show tK (φ.symm h) ∈ JV from hyh ▸ hG h hhG))
  · rw [Ideal.map_span]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact Ideal.subset_span (hmem y hy)

private theorem normalizedBlowupRegularOver_of_laurentEquiv {N0 N1 : Type u} [CommRing N0] [CommRing N1] [IsNoetherianRing N0] (awN : N0 →+* N1)
    (Θ : N1 ≃+* AddMonoidAlgebra N0 (Fin 2 →₀ ℤ))
    (hcomp : ∀ y, Θ (awN y) = algebraMap N0 (AddMonoidAlgebra N0 (Fin 2 →₀ ℤ)) y) (Y : Set N0) (Tch : N1)
    (hFR : _root_.Desingularization.FunctorialResolution.NormalizedBlowupRegularOver ((Ideal.span Y).map awN) Tch) (t₀ : N0) (v : N1) (hT : Tch = awN t₀ * v) :
    _root_.Desingularization.FunctorialResolution.NormalizedBlowupRegularOver (Ideal.span Y) t₀ := by
  have hReg := _root_.Desingularization.FunctorialResolution.BlowupChartTransport.nregOver_map_ringEquiv Θ hFR
  rw [Ideal.map_span, Ideal.map_span, Set.image_image, Set.image_congr (fun y _ => hcomp y)] at hReg
  have hdvd : algebraMap N0 (AddMonoidAlgebra N0 (Fin 2 →₀ ℤ)) t₀ ∣ Θ Tch :=
    ⟨Θ v, by rw [hT, map_mul Θ, hcomp]⟩
  refine _root_.Desingularization.FunctorialResolution.LaurentDescent.normalized_regularity_descends_from_laurent _ 2 _ t₀ ?_
  rw [Ideal.map_span]
  exact _root_.Desingularization.FunctorialResolution.BlowupChartTransport.nregOver_of_dvd hReg hdvd

end

end

section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {c c' : K}
  (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1))

private theorem exists_chartT_eq_awayMap_mul {𝔈 : Submodule A K} {IS : Ideal A} (hc'𝔈 : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) (hu : IsUnit (c * c'))
    {ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc'} (hXX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ)
    (g : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')) (hgu : IsUnit (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c'))))
    (I : Ideal (Q.Chart hc hc')) (t₀ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g)
    (ht₀ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu (t₀ : Localization.Away g) = c' * Ring.inverse c) :
    ∃ v : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g),
      algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) (Q.chartParameter hc hc') = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.awayMapNormalizedChart hc hc' ρ I g t₀ * v := by
  obtain ⟨r₀, v, hr₀K, hTv⟩ := exists_chartT_eq hc hc' hc'𝔈 hu hXX
  have ht₀r : (t₀ : Localization.Away g) = algebraMap _ (Localization.Away g) r₀ := by
    apply chartAwayLift_injective 𝔈 IS c c' hu g hgu
    rw [chartAwayLift_algebraMap_eq, hr₀K]; exact ht₀
  refine ⟨algebraMap (Q.Chart hc hc') _ v, ?_⟩
  apply Subtype.ext
  rw [MulMemClass.coe_mul, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.awayMapNormalizedChart_coe, ht₀r, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.awayMap_algebraMap, hTv]
  exact map_mul (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g))) _ _

end

end

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jacobianIdeal_normalizedBlowupRegularOver : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedChartRegularOfParts.{u} := by
  intro hX hF hDe hKE hKE' hXF k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ' F ι Λ _ _ Ach ci cj hh J k₀ d
    s e hR hU1 hU2 hD hFF hP mc cc hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgu t₀ ht₀
  have hgnz : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')) ∈ nonZeroDivisors K := hgu.mem_nonZeroDivisors
  have hφ0 := hX k p A K hft hred 𝔈 IS Q q m S T6 hρ' F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc
    hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgu
  refine hφ0.elim fun φ hφ => ?_
  have hE := hKE A K Q 𝔈 IS hR.2.2.1 c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hgu
  have hE' := hKE' A K Q 𝔈 IS hR.2.2.1 c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hgu
  have := hft
  have hΘ0 := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.exists_laurentEquiv_normalizedBlowupChart k A K 𝔈 IS Q hR.2.2.2.2.2.2.1 s e (fun D hD' => (hD.1 D hD').1) c c' hc hc' ρ hXX g
  refine hΘ0.elim fun Θ hΘ => ?_
  have hG0 := hDe k p A K hft hred 𝔈 IS Q q m S T6 hρ' F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc
    cc hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgnz
  refine hG0.elim fun G hGs => ?_
  have hFR := (hF k p A K hft hred 𝔈 IS Q q m S T6 hρ' F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc hspan
    hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg).1
  have hN0 := exists_chartT_pow_mem_weightedFittingIdeal_of_rDatum k hft 𝔈 IS Q hR s e hD hc hc'
  refine hN0.elim fun N hN => ?_
  have hv0 := exists_chartT_eq_awayMap_mul hc hc' hc'𝔈 hu hXX g hgu (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) t₀ ht₀
  refine hv0.elim fun v hTch => ?_
  have hNX : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) :=
    _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.isNoetherianRing_of_fg k hft _ (hXF k p A K hft hred 𝔈 IS Q q m S T6 hρ' F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2
      hD hFF hP mc cc hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgnz)
  have hN0' : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e)) g) :=
    isNoetherianRing_of_ringEquiv _ φ.symm
  letI : Algebra k (Q.Chart hc hc') := _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra hc hc'
  letI : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) :=
    ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp
      (algebraMap k (Q.Chart hc hc'))).toAlgebra
  have hEq := span_eq_of_ringEquiv (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.awayMapNormalizedChart hc hc' ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) g)
    ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')))
    (fun y => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu (y : Localization.Away g)) φ hφ
    (_root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g))
    (_root_.Desingularization.FunctorialResolution.jetIdealSet S Ach J d ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp
        (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')))
      (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) (Q.chartParameter hc hc'))) G hGs.1 hGs.2
    (chartAwayMap_embedding_relation hc hc' ρ _ g (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu) hE hE')
    (mem_span_of_awayMap_relations hc hc' S Ach J d ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) g (fun _ => rfl) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu) hE hE' φ hφ hN)
  rw [hEq] at hFR
  exact normalizedBlowupRegularOver_of_laurentEquiv (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.awayMapNormalizedChart hc hc' ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) g) Θ
    (fun y => (hΘ y (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.awayMapNormalizedChart hc hc' ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) g y) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.awayMapNormalizedChart_coe hc hc' ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) g y)).trans
      (_root_.Desingularization.FunctorialResolution.LaurentDescent.algebraMap_multiLaurent_eq_single (n := 2) y).symm) _ _ hFR t₀ v hTch

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.LaurentChartMap.LaurentChartMap
