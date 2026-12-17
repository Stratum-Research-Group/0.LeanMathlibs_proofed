import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.ChartMembership
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.FittingDimension
import Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealPowers.NormalizedIdealPowers
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ValuationBoundedSets
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PointLifting.GradedPowers
import Desingularization.FunctorialResolution.PointLifting.WeightEvaluation
import Desingularization.FunctorialResolution.SmoothPairIndependence.GoodPoints
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.BlowupChartClosure
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.IntegralClosureGenerators.ExtendedChartPointLifts
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IntegralClosureGenerators.generator_mem_integralClosureOfBlowupAlgebra {Xs G : Set K} {g x : K} (hx : x ∈ Xs ∪ (fun n => n * Ring.inverse g) '' G) :
    x ∈ _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) Xs G g := _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.generator_mem_blowupChart hx

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IntegralClosureGenerators.mem_integralClosureOfBlowupAlgebra_of_isIntegral (Xs G : Set K) (g : K) :
    ∀ z : K, IsIntegral (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) Xs G g) z → z ∈ _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) Xs G g :=
  _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.blowupChart_integrallyClosed Xs G g

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IntegralClosureGenerators.integralClosureOfBlowupAlgebra_le {Xs G : Set K} {g : K} {Y : Subalgebra A K} (hY : ∀ z : K, IsIntegral Y z → z ∈ Y)
    (hgen : Xs ∪ (fun n => n * Ring.inverse g) '' G ⊆ Y) : _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) Xs G g ≤ Y :=
  _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.blowupChart_le hY hgen

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IntegralClosureGenerators.algebraMap_mem_ofIdeal {IS : Ideal A} {t : A} (ht : t ∈ IS) : algebraMap A K t ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) IS :=
  Submodule.mem_map_of_mem ht

end

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.extendedChart_point_lift : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ArcPointLiftsFromChartAlgebra.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hRD hE1 hE2 hD hFF
    hP mc cc hspan hunit c c' hc hc' hc𝔈 hc'𝔈 hu ρ hρX g hg hgnz κ _ _ hκ η hk gS hgS hgSu hηgS hT ht1
  have : IsArtinianRing K := hRD.1
  have hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS := hRD.2.2.1
  have h1 : c * Ring.inverse c = 1 := Ring.mul_inverse_cancel _ (isUnit_of_mul_isUnit_left hu)
  have h1' : c' * Ring.inverse c' = 1 := Ring.mul_inverse_cancel _ (isUnit_of_mul_isUnit_right hu)
  have hinv : Ring.inverse (c * c') = Ring.inverse c * Ring.inverse c' := _root_.Desingularization.FunctorialResolution.PointLifting.ringInverse_mul_eq h1 h1' hu
  have hDM : c * c' ∈ Q.piece (1, 1) := _root_.Desingularization.FunctorialResolution.PointLifting.mul_mem_graded Q hc hc'
  have hXX : ∀ z, z ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') ↔
      ∃ (j : ℕ) (x : K), x ∈ Q.piece (j, j) ∧ z = x * Ring.inverse (c * c') ^ j := by
    intro z
    rw [← SetLike.mem_coe, ← _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.degreeRatioSet_eq_chart Q 𝔈 IS hQ cc hspan hc𝔈 hc'𝔈 hu]
    exact Iff.rfl
  have hXKle : (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') : Set K) ⊆ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g :=
    fun z hz => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IntegralClosureGenerators.generator_mem_integralClosureOfBlowupAlgebra (Or.inl hz)
  have hgen : ∀ ν x, x ∈ Q.piece ν → x * (Ring.inverse c ^ ν.1 * Ring.inverse c' ^ ν.2)
      ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g := by
    rintro ⟨n, n'⟩ x hx
    apply hXKle
    rw [SetLike.mem_coe, hXX]
    refine ⟨n + n', x * c ^ n' * c' ^ n, ?_, ?_⟩
    · have := _root_.Desingularization.FunctorialResolution.PointLifting.mul_mem_graded Q (_root_.Desingularization.FunctorialResolution.PointLifting.mul_mem_graded Q hx (_root_.Desingularization.FunctorialResolution.PointLifting.pow_mem_graded_left Q hc n')) (_root_.Desingularization.FunctorialResolution.PointLifting.pow_mem_graded_right Q hc' n)
      have e : ((n + n' + 0, n' + 0 + n) : ℕ × ℕ) = (n + n', n + n') := Prod.ext (by simp) (by simp; omega)
      rwa [e] at this
    · rw [hinv]
      calc x * (Ring.inverse c ^ n * Ring.inverse c' ^ n')
          = x * (Ring.inverse c ^ n * Ring.inverse c' ^ n') *
            ((c * Ring.inverse c) ^ n' * (c' * Ring.inverse c') ^ n) := by
            simp only [h1, h1', one_pow, mul_one]
        _ = _ := by ring
  have htk : ∀ y : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c'),
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (y : Localization.Away (c * c')) ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') :=
    fun y => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.awayLift_mem_chart cc hspan (c * c') hu y
  have hg'XK := htk g
  have hg'u : IsUnit (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c'))) :=
    IsArtinianRing.isUnit_of_mem_nonZeroDivisors hgnz
  have hg'X := hXKle hg'XK
  have hle : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g ≤
      _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c')) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c'))) := by
    apply _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IntegralClosureGenerators.integralClosureOfBlowupAlgebra_le (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.localization_integrallyClosed (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IntegralClosureGenerators.mem_integralClosureOfBlowupAlgebra_of_isIntegral _ _ _) hg'XK hg'u)
    refine Set.union_subset (fun z hz => _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mem_localization_of_mem hz) ?_
    rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mem_localization_of_mem (htk y)) (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.inverse_mem_localization _ _)
  have hgc : c * algebraMap A K gS ∈ Q.piece (0, 0 + 1) :=
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.mem_reesDegree_zero_one hQ (Submodule.mul_mem_mul hc𝔈 (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IntegralClosureGenerators.algebraMap_mem_ofIdeal hgS))
  have hw := hgen (0, 0 + 1) _ hgc
  have e3 : (⟨algebraMap A K gS, Subalgebra.algebraMap_mem _ gS⟩ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) =
      ⟨_, hT⟩ * ⟨_, hw⟩ := Subtype.ext (by
    show algebraMap A K gS = c' * Ring.inverse c * (c * algebraMap A K gS * (Ring.inverse c ^ 0 * Ring.inverse c' ^ 1))
    linear_combination (-(algebraMap A K gS * (c' * Ring.inverse c'))) * h1 - algebraMap A K gS * h1')
  have htne : η ⟨_, hT⟩ ≠ 0 := by
    have := hηgS; rw [e3, map_mul] at this; exact left_ne_zero_of_mul this
  have hpow := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.exists_pow_subset_normalizedIdeal k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hRD hD hFF hP mc cc
    hspan hunit c c' hc hc' hc𝔈 hc'𝔈 hu ρ hρX
  refine hpow.elim fun hpw hhpw => ?_
  have hN : algebraMap A K (gS ^ hpw) ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fittingIdealImage k Q 𝔈 IS s e c c' hc hc' hu ρ :=
    hhpw _ (Ideal.pow_mem_pow hgS hpw)
  have hr : algebraMap A K (gS ^ hpw) * Ring.inverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')))
      ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IntegralClosureGenerators.generator_mem_integralClosureOfBlowupAlgebra (Or.inr ⟨_, hN, rfl⟩)
  have hηg : η ⟨_, hg'X⟩ ≠ 0 := by
    have e1 : (⟨algebraMap A K (gS ^ hpw), Subalgebra.algebraMap_mem _ _⟩ :
        _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) = ⟨_, hg'X⟩ * ⟨_, hr⟩ := Subtype.ext (by
      show _ = _ * (_ * _); rw [mul_left_comm, Ring.mul_inverse_cancel _ hg'u, mul_one])
    have e2 : (⟨algebraMap A K (gS ^ hpw), Subalgebra.algebraMap_mem _ _⟩ :
        _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) = ⟨algebraMap A K gS, Subalgebra.algebraMap_mem _ gS⟩ ^ hpw :=
      Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact map_pow _ _ _)
    have := pow_ne_zero hpw hηgS
    rw [← map_pow, ← e2, e1, map_mul] at this
    exact left_ne_zero_of_mul this
  have ht0 : 0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨_, hT⟩) := by unfold _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm; rw [if_neg htne]; exact Real.exp_pos _
  refine ⟨_root_.Desingularization.FunctorialResolution.PointLifting.mkPoint Q _ _ _ hgen η hc hc' (_root_.Desingularization.FunctorialResolution.PointLifting.isUnit_evalRees Q _ _ _ hgen η hc hc' h1 h1'), ?_, ?_⟩
  · exact _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.goodPoint_of_parameter Q S _ _ (_root_.Desingularization.FunctorialResolution.PointLifting.mkPoint_algebraMap_field Q _ _ _ hgen η hc hc' _ hk) (_root_.Desingularization.FunctorialResolution.PointLifting.mkPoint_isParameter Q _ _ _ hgen η hc hc' _ h1' hT)
      ht0 ht1
  · refine ⟨_root_.Desingularization.FunctorialResolution.PointLifting.mkPoint_eval_of_mul Q _ _ _ hgen η hc hc' _, fun f => ?_⟩
    obtain ⟨N, hNf⟩ := _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.exists_pow_mul_mem_of_mem_localization hg'XK hg'u (hle f.2)
    obtain ⟨i, y, hy, hw⟩ := (hXX _).1 (Subalgebra.pow_mem _ hg'XK N)
    obtain ⟨j, x, hx, hfx⟩ := (hXX _).1 hNf
    have hDu := Ring.mul_inverse_cancel _ hu
    have hui : ((c * c') * Ring.inverse (c * c')) ^ i = 1 := by rw [hDu, one_pow]
    have huj : ((c * c') * Ring.inverse (c * c')) ^ j = 1 := by rw [hDu, one_pow]
    have hxb : y * (c * c') ^ j ∈ Q.piece (i + j, i + j) := _root_.Desingularization.FunctorialResolution.PointLifting.mul_mem_graded Q hy (_root_.Desingularization.FunctorialResolution.PointLifting.pow_mem_graded_diag Q hDM j)
    have hxa : x * (c * c') ^ i ∈ Q.piece (i + j, i + j) := by
      have := _root_.Desingularization.FunctorialResolution.PointLifting.mul_mem_graded Q hx (_root_.Desingularization.FunctorialResolution.PointLifting.pow_mem_graded_diag Q hDM i); rwa [add_comm j i] at this
    refine ⟨(i + j, i + j), _, _, hxa, hxb, ?_, ?_⟩
    · linear_combination (-((f : K) * y * (c * c') ^ j)) * hui -
        ((f : K) * (c * c') ^ j * (c * c') ^ i) * hw +
        ((c * c') ^ i * (c * c') ^ j) * hfx + (x * (c * c') ^ i) * huj
    · rw [_root_.Desingularization.FunctorialResolution.PointLifting.mkPoint_el]
      intro h0; apply pow_ne_zero N hηg; rw [← map_pow, ← h0]; congr 1; apply Subtype.ext
      rw [SubmonoidClass.coe_pow]
      show _ = y * (c * c') ^ j * (Ring.inverse c ^ (i + j) * Ring.inverse c' ^ (i + j))
      rw [← mul_pow, ← hinv, hw]
      linear_combination (-(y * Ring.inverse (c * c') ^ i)) * huj

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.IntegralClosureGenerators.ExtendedChartPointLifts
