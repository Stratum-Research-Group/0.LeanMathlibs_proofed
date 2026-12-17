import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.EtaleValuationBounds
import Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ReesDegrees
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IntegralityUnderBaseChange
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.KaehlerRank.BlowupChartAlgebras
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RelativeIntegralClosure
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.ChartEquivalences
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SmoothPairIndependence.MaximalNormGenerators
namespace Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.RefinedCharts
universe u

section

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ScalesInto (R : Subalgebra A K) (w : K) (N : Submodule A K) : Prop := ∀ a ∈ N, w * a ∈ R

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.scalesInto_mul {R : Subalgebra A K} {w₁ w₂ : K} {N₁ N₂ : Submodule A K} (h₁ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ScalesInto R w₁ N₁) (h₂ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ScalesInto R w₂ N₂) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ScalesInto R (w₁ * w₂) (N₁ * N₂) := by
  intro a ha
  refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [show w₁ * w₂ * (x * y) = (w₁ * x) * (w₂ * y) by ring]
    exact R.mul_mem (h₁ x hx) (h₂ y hy)
  · rw [mul_add]
    exact R.add_mem hx hy

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.scalesInto_one (R : Subalgebra A K) : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ScalesInto R 1 1 := by
  intro a ha
  obtain ⟨b, rfl⟩ := Submodule.mem_one.1 ha
  rw [one_mul]
  exact R.algebraMap_mem b

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.scalesInto_pow {R : Subalgebra A K} {w : K} {N : Submodule A K} (h : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ScalesInto R w N) :
    ∀ j : ℕ, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ScalesInto R (w ^ j) (N ^ j)
  | 0 => by rw [pow_zero, pow_zero]; exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.scalesInto_one R
  | j + 1 => by rw [pow_succ, pow_succ]; exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.scalesInto_mul (scalesInto_pow h j) h

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.scalesInto_one_ofIdeal (R : Subalgebra A K) (I : Ideal A) : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ScalesInto R 1 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal I) := by
  rintro _ ⟨a, -, rfl⟩
  rw [one_mul]
  exact R.algebraMap_mem a

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mul_mem_of_isIntegralOverSubmodule {R : Subalgebra A K} (hR : ∀ z : K, IsIntegral R z → z ∈ R) {N : Submodule A K} {w : K}
    (hw : ∀ j, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ScalesInto R (w ^ j) (N ^ j)) {x : K} (hx : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x) : w * x ∈ R := by
  obtain ⟨d, a, ha, he⟩ := hx
  apply hR
  refine _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.isIntegral_of_monic_equation (fun j => (⟨w ^ j * a j, hw j _ (ha j)⟩ : R)) (n := d) ?_
  show (w * x) ^ (d + 1) + ∑ j ∈ Finset.range (d + 1), (w ^ (j + 1) * a (j + 1)) * (w * x) ^ (d - j) = 0
  have h : (w * x) ^ (d + 1) + ∑ j ∈ Finset.range (d + 1), (w ^ (j + 1) * a (j + 1)) * (w * x) ^ (d - j) =
      w ^ (d + 1) * (x ^ (d + 1) + ∑ j ∈ Finset.range (d + 1), a (j + 1) * x ^ (d - j)) := by
    rw [mul_add, Finset.mul_sum, mul_pow]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ d := by simp at hj; omega
    rw [mul_pow, show w ^ (d + 1) = w ^ (j + 1) * w ^ (d - j) by rw [← pow_add]; congr 1; omega]
    ring
  rw [h, he, mul_zero]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.isIntegralOverSubmodule_of_mem {N : Submodule A K} {x : K} (hx : x ∈ N) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x :=
  ⟨0, fun j => if j = 1 then -x else 0, fun j => by
    show (if j = 1 then -x else 0) ∈ N ^ j
    split_ifs with h
    · subst h; rw [pow_one]; exact N.neg_mem hx
    · exact Submodule.zero_mem _, by simp⟩

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.scalesInto_ratio {𝔈 : Submodule A K} {IS : Ideal A} (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)
    (hspan : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (i : Fin C.chartCount) {u : K} {g : A}
    (hu : u ∈ 𝔈) (hg : g ∈ IS) : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ScalesInto (C.chartAlgebra i) (u * algebraMap A K g * Ring.inverse (C.chartGenerator i)) 𝔈 := by
  intro e he
  have hd : e * (u * algebraMap A K g) ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) :=
    Submodule.mul_mem_mul he (Submodule.mul_mem_mul hu ⟨g, hg, rfl⟩)
  have := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ratio_mem_chart C hspan i hd
  rw [show u * algebraMap A K g * Ring.inverse (C.chartGenerator i) * e = e * (u * algebraMap A K g) * Ring.inverse (C.chartGenerator i) by
    ring]
  exact this

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ratio_mul_mem_chart {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)
    (hspan : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (i : Fin C.chartCount) {u : K} {g : A}
    (hu : u ∈ 𝔈) (hg : g ∈ IS) (ν : ℕ × ℕ) {x : K} (hx : x ∈ Q.piece ν) :
    (u * algebraMap A K g * Ring.inverse (C.chartGenerator i)) ^ (ν.1 + ν.2) * x ∈ C.chartAlgebra i := by
  have hx' := (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ ν x).1 hx
  have hI : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ScalesInto (C.chartAlgebra i) 1 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ ν.2) := by
    have := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.scalesInto_pow (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.scalesInto_one_ofIdeal (C.chartAlgebra i) IS) ν.2
    rwa [one_pow] at this
  have h1 := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.scalesInto_mul (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.scalesInto_pow (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.scalesInto_ratio C hspan i hu hg) (ν.1 + ν.2)) hI
  rw [mul_one] at h1
  exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mul_mem_of_isIntegralOverSubmodule (fun z hz => _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.mem_normalizedBlowup_of_isIntegral (A := A) _ _ _ hz) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.scalesInto_pow h1) hx'

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.exists_pow_mul_mem_reesDegree {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)
    (hspan : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (i : Fin C.chartCount) (hu : IsUnit (C.chartGenerator i))
    {y : K} (hy : y ∈ C.chartAlgebra i) : ∃ (k : ℕ) (x : K), x ∈ Q.piece (k, k) ∧ y * C.chartGenerator i ^ k = x := by
  have hf : C.chartGenerator i ∈ Submodule.span A (Set.range C.chartGenerator) := Submodule.subset_span ⟨i, rfl⟩
  have h1 : (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) (C.chartGenerator i) hu).symm
      (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) (C.chartGenerator i) hu y) ∈
      _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (Set.range (algebraMap A K)) (Set.range C.chartGenerator) (C.chartGenerator i) := by
    rw [AlgEquiv.symm_apply_apply]
    exact hy
  have h2 := (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.mem_normalizedChart_iff (Set.range C.chartGenerator) (C.chartGenerator i) hu _).2 h1
  obtain ⟨k, x, hx, e⟩ := (_root_.Desingularization.FunctorialResolution.KaehlerRank.mem_normalizedBlowupChartAway_iff _ hf _).1 h2
  refine ⟨k, x, ?_, ?_⟩
  · rw [← SetLike.mem_coe, hQ.2 (k, k)]
    show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule _ x
    have e' : 𝔈 ^ ((k, k).1 + (k, k).2) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ (k, k).2 = Submodule.span A (Set.range C.chartGenerator) ^ k := by
      rw [hspan, mul_pow, mul_pow, pow_add, mul_assoc]
    rw [e']
    exact hx
  · rw [_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv_apply, _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.invSelf_eq_algebraMap_ringInverse _ hu, ← map_pow,
      ← map_mul] at e
    have e2 : y = x * Ring.inverse (C.chartGenerator i) ^ k :=
      (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) (C.chartGenerator i) hu).injective
        (by rw [_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv_apply, _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv_apply]; exact e)
    rw [e2, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow, mul_one]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.exists_pow_mul_mem_chart_of_mem_refinedChart (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (i : Fin C.chartCount) (l : Fin (C.centerCount i)) (hg : C.centerGenerator i l ∈ C.chartAlgebra i)
    (hnn : ∀ m, C.centerGenerator i m ∈ C.chartAlgebra i) (hgu : IsUnit (C.centerGenerator i l)) {f : K} (hf : f ∈ C.secondChartAlgebra i l) :
    ∃ N : ℕ, C.centerGenerator i l ^ N * f ∈ C.chartAlgebra i := by
  have hE : ∀ y ∈ Algebra.adjoin A ((C.chartAlgebra i : Set K) ∪
      (fun n => n * Ring.inverse (C.centerGenerator i l)) '' Set.range (C.centerGenerator i)), ∃ n : ℕ, C.centerGenerator i l ^ n * y ∈ C.chartAlgebra i := by
    intro y hy
    have hle : Algebra.adjoin A ((C.chartAlgebra i : Set K) ∪
        (fun n => n * Ring.inverse (C.centerGenerator i l)) '' Set.range (C.centerGenerator i)) ≤ _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (C.chartAlgebra i) hg := by
      rw [Algebra.adjoin_le_iff]
      rintro z (hz | ⟨_, ⟨m, rfl⟩, rfl⟩)
      · exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_awaySubalgebra _ hg hz
      · refine ⟨1, ?_⟩
        rw [pow_one, show C.centerGenerator i l * (C.centerGenerator i m * Ring.inverse (C.centerGenerator i l)) =
          C.centerGenerator i m * (C.centerGenerator i l * Ring.inverse (C.centerGenerator i l)) by ring, Ring.mul_inverse_cancel _ hgu, mul_one]
        exact hnn m
    exact hle hy
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.exists_pow_mul_isIntegral (C.chartAlgebra i) _ hg hE hf
  exact ⟨N, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.mem_normalizedBlowup_of_isIntegral (A := A) _ _ _ hN⟩

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mem_refinedChart_of_mem_chart (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (i : Fin C.chartCount) (l : Fin (C.centerCount i)) {y : K} (hy : y ∈ C.chartAlgebra i) : y ∈ C.secondChartAlgebra i l :=
  _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.adjoin_ratios_le_normalizedBlowup (A := A) _ _ _ (Algebra.subset_adjoin (Or.inl hy))

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.RefinedCharts
