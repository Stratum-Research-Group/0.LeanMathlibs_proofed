import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingImageCompatibility
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.ReesDiagonals
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.KaehlerRank.BlowupChartAlgebras
import Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartSets
import Desingularization.FunctorialResolution.NormalizedChartCompatibility.LaurentEmbedding
import Desingularization.FunctorialResolution.NormalizedChartCompatibility.WeightedFittingIdeals
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.NormalizedIdealCompatibility
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

open AddMonoidAlgebra

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K)

section

variable {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1))
  {b b' : K} (hb : b ∈ Q.piece (0 + 1, 0)) (hb' : b' ∈ Q.piece (0, 0 + 1))

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.overlapMap_algebraMap (hu : IsUnit (c * c')) (hub : IsUnit (b * b')) (z : Q.Chart hb hb') :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.doubleChartToLaurent Q hc hc' hb hb' hu hub (algebraMap (Q.Chart hb hb') (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q hc hc' hb hb') z) = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent Q hb hb' hub z :=
  IsLocalization.lift_eq (M := Submonoid.powers (algebraMap Q.bigradedAlgebra (Q.Chart hb hb') (Q.generator hc * Q.generator hc')))
    (S := _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q hc hc' hb hb') _ z

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.overlapMap_inclusion (hu : IsUnit (c * c')) (hub : IsUnit (b * b')) (z : Q.Chart hc hc') :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.doubleChartToLaurent Q hc hc' hb hb' hu hub (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.toChartOverlap Q hc hc' hb hb' z) = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent Q hc hc' hu z := by
  have H : (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.doubleChartToLaurent Q hc hc' hb hb' hu hub).comp (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.toChartOverlap Q hc hc' hb hb') = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent Q hc hc' hu := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Q.generator hc * Q.generator hc'))
    refine RingHom.ext fun s => ?_
    simp only [RingHom.comp_apply]
    rw [_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.toChartOverlap_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.overlapMap_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent_algebraMap]
  exact DFunLike.congr_fun H z

end

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.awayToFractions_algebraMap (f : K) (hf : IsUnit f) (z : K) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions f hf (algebraMap K (Localization.Away f) z) = z := by
  unfold _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions
  exact IsLocalization.lift_eq _ z

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.awayToFractions_algebraMap_base (f : K) (hf : IsUnit f) (a : A) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions f hf (algebraMap A (Localization.Away f) a) = algebraMap A K a := by
  rw [IsScalarTower.algebraMap_apply A K (Localization.Away f), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.awayToFractions_algebraMap]

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.awayToFractions_invSelf (f : K) (hf : IsUnit f) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions f hf (IsLocalization.Away.invSelf f) = Ring.inverse f := by
  have h0 := congrArg (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions f hf) (IsLocalization.Away.mul_invSelf f (S := Localization.Away f))
  rw [map_mul, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.awayToFractions_algebraMap, map_one] at h0
  have h1 : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions f hf (IsLocalization.Away.invSelf f) * (hf.unit : K) = 1 := by
    rw [hf.unit_spec, mul_comm]; exact h0
  rw [Ring.inverse_of_isUnit hf]
  exact Units.eq_inv_of_mul_eq_one_right h1

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.mem_piece_iff_isIntegralOver (𝔈 : Submodule A K) (IS : Ideal A) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (k : ℕ) (x : K) :
    x ∈ Q.piece (k, k) ↔ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule ((𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) ^ k) x := by
  rw [← SetLike.mem_coe, hQ.2 (k, k)]
  show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (𝔈 ^ (k + k) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ k) x ↔ _
  rw [mul_pow, mul_pow, ← mul_assoc, ← pow_add]

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.mul_inverse_mem_adjoin {mc : ℕ} (cc : Fin mc → K) (f : K) {g : K} (hg : g ∈ Submodule.span A (Set.range cc)) :
    g * Ring.inverse f ∈ Algebra.adjoin A (Set.range (algebraMap A K) ∪ (fun n => n * Ring.inverse f) '' Set.range cc) := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Subalgebra.add_mem _ hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ hx a

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.mem_generatedAlgebra_of_mem_adjoin {mc : ℕ} (cc : Fin mc → K) (f : K) {z : K}
    (hz : z ∈ Algebra.adjoin A (Set.range (algebraMap A K) ∪ (fun n => n * Ring.inverse f) '' Set.range cc)) :
    z ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc f := by
  unfold _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_algebraMap (R := Algebra.adjoin A (Set.range (algebraMap A K) ∪
    (fun n => n * Ring.inverse f) '' Set.range cc)) (A := K) (x := ⟨z, hz⟩)

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.awayToFractions_mem {mc : ℕ} (cc : Fin mc → K) (f : K) (hf : IsUnit f) (y : Localization.Away f)
    (hy : y ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (Submodule.span A (Set.range cc)) f) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions f hf y ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc f := by
  have hsub : ∀ z ∈ Algebra.adjoin A {x | ∃ g ∈ Submodule.span A (Set.range cc),
      x = algebraMap K (Localization.Away f) g * IsLocalization.Away.invSelf f},
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions f hf z ∈ Algebra.adjoin A (Set.range (algebraMap A K) ∪
        (fun n => n * Ring.inverse f) '' Set.range cc) := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      rw [map_mul, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.awayToFractions_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.awayToFractions_invSelf]
      exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.mul_inverse_mem_adjoin cc f hg
    | algebraMap a => rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.awayToFractions_algebraMap_base]; exact Subalgebra.algebraMap_mem _ a
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  let φ := ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions f hf).comp (Algebra.adjoin A {x | ∃ g ∈ Submodule.span A (Set.range cc),
      x = algebraMap K (Localization.Away f) g * IsLocalization.Away.invSelf f}).val.toRingHom).codRestrict
    (Algebra.adjoin A (Set.range (algebraMap A K) ∪
        (fun n => n * Ring.inverse f) '' Set.range cc)) (fun z => hsub z z.2)
  have hint := hy
  unfold _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway at hint
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hint
  have := IsIntegral.map_of_comp_eq φ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions f hf) (RingHom.ext fun _ => rfl) hint
  unfold _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact this

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.mul_inverse_pow_mem_generatedAlgebra (𝔈 : Submodule A K) (IS : Ideal A) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {mc : ℕ} (cc : Fin mc → K)
    (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (f : K) (hf : IsUnit f)
    (hf𝔟 : f ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (n : ℕ) {x : K} (hx : x ∈ Q.piece (n, n)) :
    x * Ring.inverse f ^ n ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc f := by
  have hy := (_root_.Desingularization.FunctorialResolution.KaehlerRank.mem_normalizedBlowupChartAway_iff _ hf𝔟
    (algebraMap K _ x * IsLocalization.Away.invSelf f ^ n)).2 ⟨n, x, (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.mem_piece_iff_isIntegralOver Q 𝔈 IS hQ n x).1 hx, rfl⟩
  rw [← hspan] at hy
  have := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.awayToFractions_mem cc f hf _ hy
  rwa [map_mul, map_pow, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.awayToFractions_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.awayToFractions_invSelf] at this

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.chartMap_comp_chart (𝔈 : Submodule A K) (IS : Ideal A) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0))
    (hc' : c' ∈ Q.piece (0, 0 + 1)) (hf : c * c' ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (hu : IsUnit (c * c'))
    (ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc') (hX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ)
    (y : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent Q hc hc' hu (ρ y) = single 0 (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (y : Localization.Away (c * c'))) := by
  obtain ⟨k, x, hx, hy⟩ := (_root_.Desingularization.FunctorialResolution.KaehlerRank.mem_normalizedBlowupChartAway_iff _ hf _).1 y.2
  have hxM : x ∈ Q.piece (k, k) := (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.mem_piece_iff_isIntegralOver Q 𝔈 IS hQ k x).2 hx
  have hK : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (y : Localization.Away (c * c')) * (c * c') ^ k = x := by
    rw [hy, map_mul, map_pow, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.awayToFractions_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.awayToFractions_invSelf, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow,
      mul_one]
  have hinv : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent Q hc hc' hu (IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc')) * single (1, 1) (c * c') = 1 := by
    rw [← _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.laurent_el_mul_el Q hc hc', ← _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent_algebraMap Q hc hc' hu, ← map_mul, mul_comm (IsLocalization.Away.invSelf _) _,
      IsLocalization.Away.mul_invSelf, map_one]
  have hU : IsUnit ((single (1, 1) (c * c') : AddMonoidAlgebra K (ℤ × ℤ)) ^ k) :=
    (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.isUnit_single_of_isUnit _ hu).pow k
  rw [hX.2.1 k x hxM y hy, map_mul, map_pow, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent_algebraMap, _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.toLaurent_elem]
  apply hU.mul_right_cancel
  rw [mul_assoc, ← mul_pow, hinv, one_pow, mul_one, single_pow, single_mul_single, zero_add, hK]
  congr 1
  ext <;> simp [_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.castPairHom_apply]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.overlapMap_coeff_zero_mem (𝔈 : Submodule A K) (IS : Ideal A) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {mc : ℕ} (cc : Fin mc → K)
    (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) {c c' b b' : K}
    (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) (hb : b ∈ Q.piece (0 + 1, 0)) (hb' : b' ∈ Q.piece (0, 0 + 1))
    (hf : c * c' ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (hu : IsUnit (c * c')) (hub : IsUnit (b * b'))
    (β : _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q hc hc' hb hb') :
    (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.doubleChartToLaurent Q hc hc' hb hb' hu hub β).coeff 0 ∈
      Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (b * b') : Set K)) := by
  obtain ⟨⟨z, m⟩, hzm⟩ := IsLocalization.surj
    (Submonoid.powers (algebraMap Q.bigradedAlgebra (Q.Chart hb hb') (Q.generator hc * Q.generator hc'))) β
  obtain ⟨⟨s, m2⟩, hsm⟩ := IsLocalization.surj (Submonoid.powers (Q.generator hb * Q.generator hb')) z
  have hzm' : β * algebraMap (Q.Chart hb hb') (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q hc hc' hb hb') (m : Q.Chart hb hb') =
      algebraMap (Q.Chart hb hb') (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q hc hc' hb hb') z := hzm
  have hsm' : z * algebraMap Q.bigradedAlgebra (Q.Chart hb hb') (m2 : Q.bigradedAlgebra) = algebraMap Q.bigradedAlgebra (Q.Chart hb hb') s := hsm
  obtain ⟨a, ha⟩ := m.2
  obtain ⟨n, hn⟩ := m2.2
  have E1 := congrArg (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.doubleChartToLaurent Q hc hc' hb hb' hu hub) hzm'
  rw [map_mul, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.overlapMap_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.overlapMap_algebraMap, ← ha, map_pow, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.laurent_el_mul_el] at E1
  have E2 := congrArg (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent Q hb hb' hub) hsm'
  rw [map_mul, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent_algebraMap, ← hn, map_pow, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.laurent_el_mul_el] at E2
  set C := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.doubleChartToLaurent Q hc hc' hb hb' hu hub β with hC
  have hS : (single (1, 1) (c * c') : AddMonoidAlgebra K (ℤ × ℤ)) ^ a * single (1, 1) (b * b') ^ n =
      single (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.castPairHom (a + n, a + n)) ((c * c') ^ a * (b * b') ^ n) := by
    rw [single_pow, single_pow, single_mul_single]
    congr 1
    ext <;> simp [_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.castPairHom_apply]
  have E : C * single (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.castPairHom (a + n, a + n)) ((c * c') ^ a * (b * b') ^ n) = _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.toLaurent Q s := by
    rw [← hS, ← mul_assoc, E1, E2]
  have E3 : (C * single (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.castPairHom (a + n, a + n)) ((c * c') ^ a * (b * b') ^ n)).coeff
      (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.castPairHom (a + n, a + n)) = (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.toLaurent Q s).coeff (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.castPairHom (a + n, a + n)) := by rw [E]
  rw [coeff_mul_single_apply, add_neg_cancel, _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.toLaurent_coeff] at E3
  have hx := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.coeff_mem_reesGradedPiece Q s.2 (a + n, a + n)
  set x := (s : AddMonoidAlgebra K (ℕ × ℕ)).coeff (a + n, a + n)
  have M1 := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.mul_inverse_pow_mem_generatedAlgebra Q 𝔈 IS hQ cc hspan (c * c') hu hf (a + n) hx
  have M2 := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.mem_generatedAlgebra_of_mem_adjoin (A := A) cc (b * b') (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.mul_inverse_mem_adjoin (A := A) cc (b * b') (g := c * c') (by rw [hspan]; exact hf))
  have hfu := Ring.mul_inverse_cancel _ hu
  have hgu := Ring.mul_inverse_cancel _ hub
  have key : C.coeff 0 = (x * Ring.inverse (c * c') ^ (a + n)) * ((c * c') * Ring.inverse (b * b')) ^ n := by
    calc C.coeff 0 = C.coeff 0 * ((c * c') * Ring.inverse (c * c')) ^ a *
          ((b * b') * Ring.inverse (b * b')) ^ n := by
          rw [hfu, hgu, one_pow, one_pow, mul_one, mul_one]
      _ = (C.coeff 0 * ((c * c') ^ a * (b * b') ^ n)) *
          Ring.inverse (c * c') ^ a * Ring.inverse (b * b') ^ n := by ring
      _ = x * Ring.inverse (c * c') ^ a * Ring.inverse (b * b') ^ n := by rw [E3]
      _ = x * Ring.inverse (c * c') ^ a * ((c * c') * Ring.inverse (c * c')) ^ n *
          Ring.inverse (b * b') ^ n := by rw [hfu, one_pow, mul_one]
      _ = _ := by ring
  rw [key]
  have M1' : x * Ring.inverse (c * c') ^ (a + n) ∈
      Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (b * b') : Set K)) :=
    Algebra.subset_adjoin (Set.mem_union_left _ (SetLike.mem_coe.2 M1))
  have M2' : (c * c') * Ring.inverse (b * b') ∈
      Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (b * b') : Set K)) :=
    Algebra.subset_adjoin (Set.mem_union_right _ (SetLike.mem_coe.2 M2))
  exact mul_mem M1' (pow_mem M2' n)

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.normalizedSet_subset_span (k : Type u) [Field k] [Algebra k A] (hft : Algebra.FiniteType k A) (𝔈 : Submodule A K) (IS : Ideal A)
    (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (hSS : Q.bigradedAlgebra.FG) (s : Finset ℕ) (e : ℕ → K) {mc : ℕ} (cc : Fin mc → K)
    (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS))
    (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) (hc𝔈 : c ∈ 𝔈) (hc'𝔈 : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)
    (hu : IsUnit (c * c')) (ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc')
    (hX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ)
    (b b' : K) (hb : b ∈ Q.piece (0 + 1, 0)) (hb' : b' ∈ Q.piece (0, 0 + 1)) (hb𝔈 : b ∈ 𝔈) (hb'𝔈 : b' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)
    (hub : IsUnit (b * b')) (ρb : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (b * b') →+* Q.Chart hb hb')
    (hXb : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS b b' hb hb' ρb) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fittingIdealImage k Q 𝔈 IS s e c c' hc hc' hu ρ ⊆
      Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (b * b') : Set K)))
        (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fittingIdealImage k Q 𝔈 IS s e b b' hb hb' hub ρb) := by
  haveI := hft
  have hf : c * c' ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) := Submodule.mul_mem_mul hc𝔈 hc'𝔈
  have hfb : b * b' ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) := Submodule.mul_mem_mul hb𝔈 hb'𝔈
  rintro _ ⟨y, hy, rfl⟩
  beta_reduce
  have hw : _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.toChartOverlap Q hc hc' hb hb' (ρ y) ∈
      (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hb hb' s e).map (algebraMap (Q.Chart hb hb') (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q hc hc' hb hb')) := by
    rw [← _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.map_weightedFittingIdeal_toChartOverlap Q hc hc' hb hb' k hft hSS s e]
    exact Ideal.mem_map_of_mem _ hy
  rw [← _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.map_comap_weightedFittingIdeal Q hb hb' k hSS s e ρb hXb.2.2, Ideal.map_map, Ideal.map, ← Ideal.submodule_span_eq] at hw
  obtain ⟨N, f, g, hsum⟩ := Submodule.mem_span_set'.1 hw
  have hg : ∀ i, ∃ m ∈ Ideal.comap ρb (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hb hb' s e),
      ((algebraMap (Q.Chart hb hb') (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q hc hc' hb hb')).comp ρb) m = (g i : _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q hc hc' hb hb') :=
    fun i => (g i).2
  choose mm hmm hmg using hg
  have E := congrArg (fun z => (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.doubleChartToLaurent Q hc hc' hb hb' hu hub z).coeff 0) hsum
  simp only [map_sum, coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at E
  rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.overlapMap_inclusion, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.chartMap_comp_chart Q 𝔈 IS hQ hc hc' hf hu ρ hX, coeff_single, Finsupp.single_eq_same] at E
  rw [← E]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← hmg i, smul_eq_mul, map_mul, RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.overlapMap_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.chartMap_comp_chart Q 𝔈 IS hQ hb hb' hfb hub ρb hXb,
    _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.coeff_zero_mul_single_zero]
  have hC := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.overlapMap_coeff_zero_mem Q 𝔈 IS hQ cc hspan hc hc' hb hb' hf hu hub (f i)
  exact Submodule.smul_mem _ (⟨_, hC⟩ : Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') : Set K) ∪
    (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (b * b') : Set K))) (Submodule.subset_span ⟨mm i, hmm i, rfl⟩)

end

end

section

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalized_ideals_compatible : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingIdealImagesCompatible.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD hFF hP mc cc
    hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hX b b' hb hb' hb𝔈 hb'𝔈 hub ρb hXb
  have hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS := hR.2.2.1
  have hSS : Q.bigradedAlgebra.FG := hR.2.2.2.2.2.2.1
  apply le_antisymm
  · rw [Submodule.span_le]
    exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.normalizedSet_subset_span Q k hft 𝔈 IS hQ hSS s e cc hspan c c' hc hc' hc𝔈 hc'𝔈 hu ρ hX b b' hb hb' hb𝔈 hb'𝔈 hub ρb hXb
  · rw [Submodule.span_le, Set.union_comm]
    exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.normalizedSet_subset_span Q k hft 𝔈 IS hQ hSS s e cc hspan b b' hb hb' hb𝔈 hb'𝔈 hub ρb hXb c c' hc hc' hc𝔈 hc'𝔈 hu ρ hX

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealCompatibility.NormalizedIdealCompatibility
