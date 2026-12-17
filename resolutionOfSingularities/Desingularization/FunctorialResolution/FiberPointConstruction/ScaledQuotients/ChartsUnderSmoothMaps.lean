import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.ChartFiniteness
import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.DegreeCoefficients
import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.IntegralClosureIdeals
import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.ReesFractions
import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.TensorBaseChange
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SmoothPairIndependence.AdjoiningInverses
namespace Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.ChartsUnderSmoothMaps
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

open scoped nonZeroDivisors

noncomputable section

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} {QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB} {𝔈B : Submodule B KB} {IS' : Ideal B}

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.firstGenerator_mem_reesComponent_one_one (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)
    (hcc : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (j : Fin C.chartCount) : C.chartGenerator j ∈ Q.piece (1, 1) := by
  show _ ∈ (Q.piece (1, 1) : Set K)
  rw [hQ.2]
  show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (𝔈 ^ (1 + 1) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ 1) _
  rw [pow_one, pow_two, mul_assoc, ← hcc]
  exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.isIntegralOverSubmodule_of_mem (Submodule.subset_span ⟨j, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.map_firstChart_of_smooth (k : Type u) [Field k] [PerfectField k] [Algebra k A] [Algebra.FiniteType k A] [Algebra A B]
    [Algebra.Smooth A B] [IsArtinianRing KB] (φ : K →+* KB) (hbc : _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ Q QB) (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS)
    (hRB : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum QB 𝔈B IS') (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)
    (hcc : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (i : Fin C.chartCount) (hu : IsUnit (C.chartGenerator i)) :
    (∀ y ∈ Algebra.adjoin B (φ '' (C.chartAlgebra i : Set K)),
      IsIntegral (Algebra.adjoin B ((fun n => n * φ (Ring.inverse (C.chartGenerator i))) '' Set.range (fun j => φ (C.chartGenerator j)))) y) ∧
    (∀ n ∈ Set.range (fun j => φ (C.chartGenerator j)), n * φ (Ring.inverse (C.chartGenerator i)) ∈ Algebra.adjoin B (φ '' (C.chartAlgebra i : Set K))) ∧
    (∀ y, IsIntegral (Algebra.adjoin B (φ '' (C.chartAlgebra i : Set K))) y → y ∈ Algebra.adjoin B (φ '' (C.chartAlgebra i : Set K))) ∧
    φ (C.chartGenerator i) * φ (Ring.inverse (C.chartGenerator i)) = 1 ∧ (Algebra.adjoin B (φ '' (C.chartAlgebra i : Set K))).FG ∧
    (∀ m ∈ Q.piece (1, 1), φ m * φ (Ring.inverse (C.chartGenerator i)) ∈ Algebra.adjoin B (φ '' (C.chartAlgebra i : Set K))) := by
  haveI : IsArtinianRing K := hR.1
  haveI : IsReduced K := hR.2.1
  haveI := Algebra.FiniteType.isNoetherianRing k A
  have hinj := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField_injective hbc.1 hbc (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_fraction_of_reesDatum hR)
  have hfgB : (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.blowupChartAdjoin A C.chartGenerator (C.chartGenerator i)).FG :=
    ⟨((Set.finite_range _).image _).toFinset, by rw [Set.Finite.coe_toFinset, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.adjoin_image_mul_inverse_eq_blowupChartAdjoin]⟩
  obtain ⟨h1, h2⟩ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.integralClosure_blowupChart_map_of_smooth φ hbc.1 hinj (Set.range (algebraMap A K)) (Set.range C.chartGenerator) (C.chartGenerator i)
    (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.isNoetherianRing_of_fg _ hfgB) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.isLocalization_of_exists_unit_denominator _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_unit_fraction_blowupChartAdjoin hR C hcc i hu)) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_unit_fraction_map_firstChart hbc hR hRB C hcc i hu)
  have hφa : ∀ x : A, φ (algebraMap A K x) = algebraMap B KB (algebraMap A B x) := fun x => RingHom.congr_fun hbc.1 x
  have hbase : Algebra.adjoin B (φ '' (Set.range (algebraMap A K) ∪
      (fun n => n * Ring.inverse (C.chartGenerator i)) '' Set.range C.chartGenerator)) ≤
      Algebra.adjoin B ((fun n => n * φ (Ring.inverse (C.chartGenerator i))) '' Set.range (fun j => φ (C.chartGenerator j))) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, (⟨b, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩), rfl⟩
    · rw [hφa]; exact Subalgebra.algebraMap_mem _ _
    · refine Algebra.subset_adjoin ⟨φ (C.chartGenerator j), ⟨j, rfl⟩, ?_⟩
      simp only [map_mul]
  refine ⟨fun y hy => ?_, ?_, h2, ?_, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.adjoin_image_fg_of_fg φ hbc.1 _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.firstChart_fg_and_isNoetherianRing k hR C hcc i hu).1, ?_⟩
  · have h1' : Algebra.adjoin B (φ '' (C.chartAlgebra i : Set K)) = _ := h1
    rw [h1'] at hy
    exact _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.isIntegral_of_subset _ _ (fun x hx => hbase hx) hy
  · rintro _ ⟨j, rfl⟩
    refine Algebra.subset_adjoin ⟨C.chartGenerator j * Ring.inverse (C.chartGenerator i), ?_, map_mul _ _ _⟩
    exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.blowupChartAdjoin_le_firstChart C i (Algebra.subset_adjoin (Set.mem_union_right _ ⟨_, ⟨j, rfl⟩, rfl⟩))
  · rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
  · intro m hm
    rw [← map_mul]
    refine Algebra.subset_adjoin ⟨m * Ring.inverse (C.chartGenerator i), ?_, rfl⟩
    have := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mul_inverse_pow_mem_firstChart_of_mem_reesComponent hR.2.2.1 C hcc i 1 hm
    rwa [pow_one] at this

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.map_secondChart_of_smooth (k : Type u) [Field k] [PerfectField k] [Algebra k A] [Algebra.FiniteType k A] [Algebra A B]
    [Algebra.Smooth A B] [IsArtinianRing KB] (φ : K →+* KB) (hbc : _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ Q QB) (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS)
    (hRB : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum QB 𝔈B IS') (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)
    (hcc : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (i : Fin C.chartCount) (hu : IsUnit (C.chartGenerator i))
    (l : Fin (C.centerCount i)) (hnz : C.centerGenerator i l ∈ K⁰) :
    (∀ y ∈ Algebra.adjoin B (φ '' (C.secondChartAlgebra i l : Set K)),
      IsIntegral (Algebra.adjoin B (φ '' (C.chartAlgebra i : Set K) ∪
        (fun n => n * φ (Ring.inverse (C.centerGenerator i l))) '' (φ '' Set.range (C.centerGenerator i)))) y) ∧
    φ '' (C.chartAlgebra i : Set K) ⊆ Algebra.adjoin B (φ '' (C.secondChartAlgebra i l : Set K)) ∧
    (∀ n ∈ φ '' Set.range (C.centerGenerator i),
      n * φ (Ring.inverse (C.centerGenerator i l)) ∈ Algebra.adjoin B (φ '' (C.secondChartAlgebra i l : Set K))) ∧
    (∀ y, IsIntegral (Algebra.adjoin B (φ '' (C.secondChartAlgebra i l : Set K))) y →
      y ∈ Algebra.adjoin B (φ '' (C.secondChartAlgebra i l : Set K))) ∧
    φ (C.centerGenerator i l) * φ (Ring.inverse (C.centerGenerator i l)) = 1 ∧
    (Algebra.adjoin B (φ '' (C.secondChartAlgebra i l : Set K))).FG := by
  haveI : IsArtinianRing K := hR.1
  haveI : IsReduced K := hR.2.1
  have hinj := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField_injective hbc.1 hbc (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_fraction_of_reesDatum hR)
  have hfin := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.secondChart_fg_and_isNoetherianRing k hR C hcc i hu l
  have hXX' : (C.chartAlgebra i : Set K) ⊆ C.secondChartAlgebra i l := fun x hx =>
    _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.adjoin_le_normalizedBlowup _ _ _ (Algebra.subset_adjoin (Set.mem_union_left _ hx))
  have hrat := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_unit_fraction_mono (Algebra.adjoin_mono (Set.image_mono hXX')) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_unit_fraction_map_firstChart hbc hR hRB C hcc i hu)
  obtain ⟨h1, h2⟩ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.integralClosure_blowupChart_map_of_smooth φ hbc.1 hinj (C.chartAlgebra i : Set K) (Set.range (C.centerGenerator i)) (C.centerGenerator i l)
    hfin.2.2.1 hfin.2.2.2 hrat
  have hu' : IsUnit (C.centerGenerator i l) := IsArtinianRing.isUnit_of_mem_nonZeroDivisors hnz
  have hbase : φ '' ((C.chartAlgebra i : Set K) ∪ (fun n => n * Ring.inverse (C.centerGenerator i l)) '' Set.range (C.centerGenerator i)) =
      φ '' (C.chartAlgebra i : Set K) ∪ (fun n => n * φ (Ring.inverse (C.centerGenerator i l))) '' (φ '' Set.range (C.centerGenerator i)) := by
    simp only [Set.image_union, Set.image_image, map_mul]
  rw [hbase] at h1
  refine ⟨fun y hy => ?_, ?_, ?_, h2, ?_, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.adjoin_image_fg_of_fg φ hbc.1 _ hfin.1⟩
  · have h1' : Algebra.adjoin B (φ '' (C.secondChartAlgebra i l : Set K)) = _ := h1
    rw [h1'] at hy; exact hy
  · rintro _ ⟨x, hx, rfl⟩; exact Algebra.subset_adjoin ⟨x, hXX' hx, rfl⟩
  · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨C.centerGenerator i j * Ring.inverse (C.centerGenerator i l),
      _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.adjoin_le_normalizedBlowup _ _ _ (Algebra.subset_adjoin (Set.mem_union_right _ ⟨_, ⟨j, rfl⟩, rfl⟩)), map_mul _ _ _⟩
  · rw [← map_mul, Ring.mul_inverse_cancel _ hu', map_one]

end

section

variable {B L : Type u} [CommRing B] [CommRing L] [Algebra B L]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.ratios_mem_and_le_adjoin_of_isIntegral (E₁ E₂ : Subalgebra B L) {H₁ : Set L} {h₁ h₂ ih₁ ih₂ : L}
    (hh₁ : h₁ ∈ H₁) (e₁ : h₁ * ih₁ = 1) (e₂ : h₂ * ih₂ = 1)
    (hE₁ : ∀ y ∈ E₁, IsIntegral (Algebra.adjoin B ((fun n => n * ih₁) '' H₁)) y)
    (m₂ : ∀ n ∈ H₁, n * ih₂ ∈ E₂) (hw : h₂ * ih₁ ∈ E₁)
    (hcl₂ : ∀ y, IsIntegral E₂ y → y ∈ E₂) :
    h₁ * ih₂ ∈ E₂ ∧ h₂ * ih₁ ∈ E₁ ∧ (h₁ * ih₂) * (h₂ * ih₁) = 1 ∧
      E₁ ≤ Algebra.adjoin B ((E₂ : Set L) ∪ {h₂ * ih₁}) := by
  have hu : h₁ * ih₂ ∈ E₂ := m₂ _ hh₁
  have huw : (h₁ * ih₂) * (h₂ * ih₁) = 1 := by linear_combination (h₁ * ih₁) * e₂ + e₁
  refine ⟨hu, hw, huw, fun y hy => ?_⟩
  refine _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.mem_adjoin_inv_of_isIntegral E₂ hcl₂ hu huw y (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.isIntegral_of_subset _ _ ?_ (hE₁ y hy))
  intro x hx
  refine Algebra.adjoin_le ?_ hx
  rintro _ ⟨n, hn, rfl⟩
  have : n * ih₁ = (n * ih₂) * (h₂ * ih₁) := by linear_combination (-(n * ih₁)) * e₂
  show n * ih₁ ∈ _
  rw [this]
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_union_left _ (m₂ _ hn)))
    (Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton _)))

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mul_mem_of_mem_span_of_forall_mul_mem (E : Subalgebra B L) {S : Set L} {ih : L} (hS : ∀ m ∈ S, m * ih ∈ E) {x : L}
    (hx : x ∈ Submodule.span B S) : x * ih ∈ E := by
  induction hx using Submodule.span_induction with
  | mem z hz => exact hS z hz
  | zero => rw [zero_mul]; exact zero_mem _
  | add z z' _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul b z _ h => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ h b

end

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.ChartsUnderSmoothMaps
