import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingIdealImages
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
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.KaehlerRank.BlowupChartAlgebras
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedChartIdeals.ChartImage
import Desingularization.FunctorialResolution.NormalizedChartIdeals.FittingNilpotence
import Desingularization.FunctorialResolution.NormalizedChartIdeals.Idempotents
import Desingularization.FunctorialResolution.NormalizedChartIdeals.ReesRestriction
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.ChartExceptionalDivisor
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealPowers.NormalizedIdealPowers
open Polynomial

universe u

section

noncomputable section

section

variable (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]

private theorem reesElement_eq_degreeZeroElement {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {x : K} (hx : x ∈ Q.piece 0) : _root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q x = Q.generator hx := by
  unfold _root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement
  rw [dif_pos hx]

private theorem reesElement_isIdempotentElem {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {x : K} (hx : x ∈ Q.piece 0) (hidem : IsIdempotentElem x) :
    IsIdempotentElem (Q.generator hx) :=
  Subtype.ext (by simp [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.generator, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial, AddMonoidAlgebra.single_mul_single, hidem.eq])

private theorem degreeZeroElement_sum_eq_one {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {s : Finset ℕ} {e : ℕ → K} (hD : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e) :
    ∑ D ∈ s, _root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D) = 1 := by
  apply Subtype.ext
  have h1 : ∀ D ∈ s, ((_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D) : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) =
      AddMonoidAlgebra.singleAddHom 0 (e D) := fun D hD' => by
    rw [reesElement_eq_degreeZeroElement (hD.1 D hD').1]
    rfl
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl h1, ← map_sum, hD.2.2.1,
    Subalgebra.coe_one]
  rfl

private theorem degreeZeroElement_annihilates_chartFitting [IsReduced K] (hft : Algebra.FiniteType k A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (hFG : Q.bigradedAlgebra.FG)
    (s : Finset ℕ) (e : ℕ → K) (hD : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    ∀ D ∈ s, (∀ j < D, ∀ x ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q h₁ h₂ j,
        algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D)) * x = 0) ∧
      (∀ j, D ≤ j → ∃ N : ℕ,
        algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D)) * Q.chartParameter h₁ h₂ ^ N ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q h₁ h₂ j) := by
  intro D hD'
  have he := (hD.1 D hD').1
  have hidem := (hD.1 D hD').2
  rw [reesElement_eq_degreeZeroElement he]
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
    haveI : Algebra.FiniteType k (Q.Chart h₁ h₂) :=
      Algebra.FiniteType.trans (S := A) inferInstance inferInstance
    haveI : IsScalarTower k k[X] (Q.Chart h₁ h₂) := IsScalarTower.of_algebraMap_eq fun c => by
      rw [show algebraMap k[X] (Q.Chart h₁ h₂) (algebraMap k k[X] c) =
        Polynomial.aeval (Q.chartParameter h₁ h₂) (algebraMap k k[X] c) from rfl, Polynomial.algebraMap_apply,
        Polynomial.aeval_C]
      rfl
    exact Algebra.FiniteType.of_restrictScalars_finiteType k k[X] _
  exact _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.fitting_idempotent_facts_of_localization (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictChart Q (e D) h₁ h₂) (fun a => _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictChart_algebraMap_base Q (e D) h₁ h₂ (algebraMap k A a)) _ _ _
    (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictChart_chartParameter Q (e D) h₁ h₂) (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictChart_elem_idempotent Q h₁ h₂ he hidem) (reesElement_isIdempotentElem he hidem |>.map _)
    (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.rees_chart_exceptionalGenerator_mem_nonZeroDivisors h₁ h₂) (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.restrictChart_isLocalization Q h₁ h₂ he hidem) hfg D hrel.2

private theorem weightedFittingIdeal_eq_normalizedChartIdeal [IsReduced K] (hft : Algebra.FiniteType k A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (hFG : Q.bigradedAlgebra.FG)
    (s : Finset ℕ) (e : ℕ → K) (hD : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e = _root_.Desingularization.FunctorialResolution.normalizedChartIdeal k Q h₁ h₂ := by
  have hF := degreeZeroElement_annihilates_chartFitting k hft Q hFG s e hD h₁ h₂
  unfold _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal _root_.Desingularization.FunctorialResolution.normalizedChartIdeal
  exact _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.sum_idempotent_fitting_eq_span_mul_sup_annihilator s (fun D => algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D))) (Q.chartParameter h₁ h₂)
    (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q h₁ h₂) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.rees_chart_exceptionalGenerator_mem_nonZeroDivisors h₁ h₂)
    (fun D hD' => by
      rw [reesElement_eq_degreeZeroElement (hD.1 D hD').1]
      exact (reesElement_isIdempotentElem (hD.1 D hD').1 (hD.1 D hD').2).map _)
    (by rw [← RingHom.map_finsetSum, degreeZeroElement_sum_eq_one k hD, RingHom.map_one])
    (fun D hD' => (hF D hD').1) (fun D hD' => (hF D hD').2)

private theorem exists_chartT_pow_mem_weightedFittingIdeal [IsReduced K] (hft : Algebra.FiniteType k A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (hFG : Q.bigradedAlgebra.FG)
    (s : Finset ℕ) (e : ℕ → K) (hD : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    ∃ N : ℕ, Q.chartParameter h₁ h₂ ^ N ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e := by
  have hF := degreeZeroElement_annihilates_chartFitting k hft Q hFG s e hD h₁ h₂
  unfold _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal
  exact _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.exists_pow_mem_sum_span_idempotent_mul s (fun D => algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D))) (Q.chartParameter h₁ h₂)
    (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q h₁ h₂)
    (fun D hD' => by
      rw [reesElement_eq_degreeZeroElement (hD.1 D hD').1]
      exact (reesElement_isIdempotentElem (hD.1 D hD').1 (hD.1 D hD').2).map _)
    (by rw [← RingHom.map_finsetSum, degreeZeroElement_sum_eq_one k hD, RingHom.map_one]) (fun D hD' => (hF D hD').2)

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private theorem isIntegralOverSubmodule_of_mem {N : Submodule A K} {x : K} (hx : x ∈ N) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x := by
  refine ⟨0, fun i => if i = 1 then -x else 0, fun i => ?_, ?_⟩
  · by_cases h : i = 1
    · subst h
      simp only [if_true, pow_one]
      exact N.neg_mem hx
    · simp only [h, if_false]
      exact zero_mem _
  · simp

private theorem algebraMap_ringInverse (f : K) (hf : IsUnit f) :
    algebraMap K (Localization.Away f) (Ring.inverse f) = IsLocalization.Away.invSelf f := by
  have h0 : Ring.inverse f * f = 1 := Ring.inverse_mul_cancel f hf
  calc algebraMap K (Localization.Away f) (Ring.inverse f)
      = algebraMap K (Localization.Away f) (Ring.inverse f) *
          (algebraMap K (Localization.Away f) f * IsLocalization.Away.invSelf f) := by
        rw [IsLocalization.Away.mul_invSelf, mul_one]
    _ = algebraMap K (Localization.Away f) (Ring.inverse f * f) * IsLocalization.Away.invSelf f := by
        rw [map_mul, mul_assoc]
    _ = _ := by rw [h0, map_one, one_mul]

private theorem algebraMap_mem_chart_away {mc : ℕ} (cc : Fin mc → K) {f : K} (hf : IsUnit f) {z : K}
    (hz : z ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc f) :
    algebraMap K (Localization.Away f) z ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (Submodule.span A (Set.range cc)) f := by
  let ιA : K →ₐ[A] Localization.Away f := IsScalarTower.toAlgHom A K (Localization.Away f)
  let S : Subalgebra A K :=
    Algebra.adjoin A (Set.range (algebraMap A K) ∪ (fun n => n * Ring.inverse f) '' Set.range cc)
  let S' : Subalgebra A (Localization.Away f) := Algebra.adjoin A {x | ∃ g ∈ Submodule.span A (Set.range cc),
    x = algebraMap K (Localization.Away f) g * IsLocalization.Away.invSelf f}
  have h1 : S ≤ S'.comap ιA := by
    show Algebra.adjoin A _ ≤ _
    rw [Algebra.adjoin_le_iff]
    rintro x (⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · exact (S'.comap ιA).algebraMap_mem a
    · show ιA _ ∈ S'
      refine Algebra.subset_adjoin ⟨cc i, Submodule.subset_span ⟨i, rfl⟩, ?_⟩
      show algebraMap K (Localization.Away f) (cc i * Ring.inverse f) = _
      rw [map_mul, algebraMap_ringInverse f hf]
  have hz' : IsIntegral S z := by
    have := hz
    unfold _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra at this
    rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at this
    exact this
  unfold _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  let φ₀ : S →+* S' := ((ιA.comp S.val).codRestrict S' fun s => h1 s.2).toRingHom
  exact IsIntegral.map_of_comp_eq φ₀ ιA.toRingHom (RingHom.ext fun s => rfl) hz'

private theorem ratioSet_eq_chart (𝔈 : Submodule A K) (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {mc : ℕ}
    (cc : Fin mc → K) (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) {c c' : K}
    (hc𝔈 : c ∈ 𝔈) (hc'𝔈 : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) (hu : IsUnit (c * c')) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c' = (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') : Set K) := by
  have hcc : c * c' ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) := Submodule.mul_mem_mul hc𝔈 hc'𝔈
  ext z
  constructor
  · rintro ⟨j, x, hx, rfl⟩
    exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.mul_inverse_pow_mem_generatedAlgebra Q 𝔈 IS hQ cc hspan (c * c') j hx
  · intro hz
    have hL := algebraMap_mem_chart_away cc hu hz
    rw [hspan] at hL
    obtain ⟨j, x, hx, hyx⟩ := (_root_.Desingularization.FunctorialResolution.KaehlerRank.mem_normalizedBlowupChartAway_iff _ hcc _).1 hL
    refine ⟨j, x, (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.mem_piece_iff_isIntegralOver Q 𝔈 IS hQ j x).2 hx, ?_⟩
    have h2 := congrArg (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu) hyx
    rwa [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.awayToFractions_algebraMap, map_mul, map_pow, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.awayToFractions_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.awayToFractions_invSelf] at h2

end

section

variable (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]

private theorem normalizedSet_eq_normalizedIdealSet [IsReduced K] (hft : Algebra.FiniteType k A) (𝔈 : Submodule A K) (IS : Ideal A)
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (hFG : Q.bigradedAlgebra.FG) (s : Finset ℕ) (e : ℕ → K) (hD : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e)
    {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) (hc𝔈 : c ∈ 𝔈) (hc'𝔈 : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)
    (hu : IsUnit (c * c')) (ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc')
    (hρ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.centerSet k Q c c' hc hc' = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fittingIdealImage k Q 𝔈 IS s e c c' hc hc' hu ρ := by
  have hcc : c * c' ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) := Submodule.mul_mem_mul hc𝔈 hc'𝔈
  unfold _root_.Desingularization.FunctorialResolution.FiberPointConstruction.centerSet _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fittingIdealImage
  rw [weightedFittingIdeal_eq_normalizedChartIdeal k hft Q hFG s e hD hc hc']
  ext z
  constructor
  · rintro ⟨j, x, hx, rfl, hmem⟩
    refine ⟨⟨algebraMap K _ x * IsLocalization.Away.invSelf (c * c') ^ j,
      (_root_.Desingularization.FunctorialResolution.KaehlerRank.mem_normalizedBlowupChartAway_iff _ hcc _).2 ⟨j, x, (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.mem_piece_iff_isIntegralOver Q 𝔈 IS hQ j x).1 hx, rfl⟩⟩, ?_, ?_⟩
    · show ρ _ ∈ _root_.Desingularization.FunctorialResolution.normalizedChartIdeal k Q hc hc'
      rw [hρ.2.1 j x hx _ rfl]
      exact hmem
    · show _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (algebraMap K _ x * IsLocalization.Away.invSelf (c * c') ^ j) = _
      rw [map_mul, map_pow, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.awayToFractions_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.awayToFractions_invSelf]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, x, hx, hyx⟩ := (_root_.Desingularization.FunctorialResolution.KaehlerRank.mem_normalizedBlowupChartAway_iff _ hcc _).1 y.2
    have hxM := (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.mem_piece_iff_isIntegralOver Q 𝔈 IS hQ j x).2 hx
    refine ⟨j, x, hxM, ?_, ?_⟩
    · show _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (y : Localization.Away (c * c')) = _
      rw [hyx, map_mul, map_pow, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.awayToFractions_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.awayToFractions_invSelf]
    · rw [← hρ.2.1 j x hxM y hyx]
      exact hy

private theorem exists_pow_subset_normalizedIdeal_of_dimData [IsReduced K] (hft : Algebra.FiniteType k A) (𝔈 : Submodule A K) (IS : Ideal A)
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (hFG : Q.bigradedAlgebra.FG) (s : Finset ℕ) (e : ℕ → K) (hD : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e)
    {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) (hu : IsUnit (c * c'))
    (ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc') (hρ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ) :
    ∃ h : ℕ, ∀ x ∈ IS ^ h, algebraMap A K x ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fittingIdealImage k Q 𝔈 IS s e c c' hc hc' hu ρ := by
  obtain ⟨N, hN⟩ := exists_chartT_pow_mem_weightedFittingIdeal k hft Q hFG s e hD hc hc'
  refine ⟨N, fun x hx => ?_⟩
  have hx0 : algebraMap A K x ∈ Q.piece (0, 0) :=
    (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.mem_piece_iff_isIntegralOver Q 𝔈 IS hQ 0 _).2 (by
      rw [pow_zero]
      exact isIntegralOverSubmodule_of_mem (Submodule.mem_one.2 ⟨x, rfl⟩))
  refine ⟨algebraMap A _ x, ?_, ?_⟩
  · show ρ (algebraMap A _ x) ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e
    rw [hρ.2.1 0 _ hx0 _ (by rw [pow_zero, mul_one, Subalgebra.coe_algebraMap,
      IsScalarTower.algebraMap_apply A K (Localization.Away (c * c'))]), pow_zero, mul_one]
    have hel : Q.generator hx0 = algebraMap A Q.bigradedAlgebra x := Subtype.ext rfl
    rw [hel, ← IsScalarTower.algebraMap_apply]
    have hmap : algebraMap A (Q.Chart hc hc') x ∈ Ideal.span {Q.chartParameter hc hc' ^ N} := by
      rw [← Ideal.span_singleton_pow, ← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.chart_map_ideal_eq_span hc hc' hQ, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hx
    exact (Ideal.span_singleton_le_iff_mem _).2 hN hmap
  · show _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu ((algebraMap A (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')) x :
      _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')) : Localization.Away (c * c')) = algebraMap A K x
    rw [Subalgebra.coe_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.awayToFractions_algebraMap_base]

end

end

end

section

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.exists_pow_subset_normalizedIdeal : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterPowerInFittingIdealImage.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ' F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD hFF hP mc cc
    hspan hunit c c' hc hc' hc𝔈 hc'𝔈 hu ρ hρ
  haveI : IsReduced K := hR.2.1
  exact exists_pow_subset_normalizedIdeal_of_dimData k hft 𝔈 IS Q hR.2.2.1 hR.2.2.2.2.2.2.1 s e hD hc hc' hu ρ hρ

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedSet_eq_and_ratioSet_eq : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingIdealImageEqCenterSet.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ' F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD hFF hP mc cc
    hspan hunit c c' hc hc' hc𝔈 hc'𝔈 hu ρ hρ
  haveI : IsReduced K := hR.2.1
  exact ⟨normalizedSet_eq_normalizedIdealSet k hft 𝔈 IS Q hR.2.2.1 hR.2.2.2.2.2.2.1 s e hD hc hc' hc𝔈 hc'𝔈 hu ρ hρ,
    ratioSet_eq_chart 𝔈 IS Q hR.2.2.1 cc hspan hc𝔈 hc'𝔈 hu⟩

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealPowers.NormalizedIdealPowers
