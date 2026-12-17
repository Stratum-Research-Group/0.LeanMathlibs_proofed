import Desingularization.FunctorialResolution.ChainConstruction.FiniteIntegralClosure
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.DegreeCoefficients
import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.ReesFractions
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SmoothPairIndependence.AdjoiningInverses
namespace Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.ChartFiniteness
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

open scoped nonZeroDivisors

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.integralClosure_fg_of_adjoin_finite (k : Type u) [Field k] [PerfectField k] [Algebra k A] [Algebra.FiniteType k A] [IsReduced K]
    (R₀ : Subalgebra A K) (s : Set K) (hs : s.Finite) (hR : Algebra.adjoin A s = R₀)
    (hL : IsLocalization (nonZeroDivisors R₀) K) : ((integralClosure R₀ K).restrictScalars A).FG := by
  subst hR
  letI : Algebra k (Algebra.adjoin A s) := ((algebraMap A (Algebra.adjoin A s)).comp (algebraMap k A)).toAlgebra
  haveI : IsScalarTower k A (Algebra.adjoin A s) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType A (Algebra.adjoin A s) :=
    (Subalgebra.fg_iff_finiteType _).1 ⟨hs.toFinset, by rw [hs.coe_toFinset]⟩
  have hft : Algebra.FiniteType k (Algebra.adjoin A s) := Algebra.FiniteType.trans (S := A) ‹_› ‹_›
  have hred : IsReduced (Algebra.adjoin A s) :=
    isReduced_of_injective (algebraMap (Algebra.adjoin A s) K) Subtype.val_injective
  haveI := hL
  have h := _root_.Desingularization.FunctorialResolution.ChainConstruction.integralClosure_fg k (Algebra.adjoin A s) K hft hred (⊥ : Subalgebra (Algebra.adjoin A s) K) ⟨∅, by simp⟩
  obtain ⟨t, ht⟩ := h
  have : Algebra.IsIntegral (Algebra.adjoin A s) (⊥ : Subalgebra (Algebra.adjoin A s) K) :=
    Algebra.isIntegral_of_surjective (fun b => by
      obtain ⟨r, hr⟩ := Algebra.mem_bot.1 b.2
      exact ⟨r, Subtype.ext (by rw [← hr]; rfl)⟩)
  have heq : ∀ x : K, IsIntegral (⊥ : Subalgebra (Algebra.adjoin A s) K) x ↔ IsIntegral (Algebra.adjoin A s) x :=
    fun x => ⟨fun h => isIntegral_trans x h, fun h => IsIntegral.tower_top h⟩
  classical
  refine ⟨hs.toFinset ∪ t, ?_⟩
  rw [Finset.coe_union, hs.coe_toFinset, Algebra.adjoin_union_eq_adjoin_adjoin]
  ext x
  rw [Subalgebra.mem_restrictScalars, Subalgebra.mem_restrictScalars, ht, Subalgebra.mem_restrictScalars,
    mem_integralClosure_iff, mem_integralClosure_iff]
  exact heq x

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.isNoetherianRing_of_fg [IsNoetherianRing A] (S : Subalgebra A K) (h : S.FG) : IsNoetherianRing S := by
  haveI : Algebra.FiniteType A S := (Subalgebra.fg_iff_finiteType _).1 h
  exact Algebra.FiniteType.isNoetherianRing A S

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.adjoin_image_fg_of_fg {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] [Algebra A B] (φ : K →+* KB)
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) (S : Subalgebra A K) (h : S.FG) :
    (Algebra.adjoin B (φ '' (S : Set K))).FG := by
  classical
  obtain ⟨s, hs⟩ := h
  have e : Algebra.adjoin B (φ '' (S : Set K)) = Algebra.adjoin B (φ '' (s : Set K)) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.image_mono (hs ▸ Algebra.subset_adjoin)))
    rintro _ ⟨x, hx, rfl⟩
    rw [← hs] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap a =>
      rw [show φ (algebraMap A K a) = algebraMap B KB (algebraMap A B a) from RingHom.congr_fun hφ a]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  rw [e]
  exact ⟨s.image φ, by rw [Finset.coe_image]⟩

variable {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A}

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.adjoin_image_mul_inverse_eq_blowupChartAdjoin (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (i : Fin C.chartCount) :
    Algebra.adjoin A ((fun m => m * Ring.inverse (C.chartGenerator i)) '' Set.range C.chartGenerator) = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.blowupChartAdjoin A C.chartGenerator (C.chartGenerator i) :=
  le_antisymm (Algebra.adjoin_mono Set.subset_union_right)
    (Algebra.adjoin_le (Set.union_subset (by rintro _ ⟨a, rfl⟩; exact Subalgebra.algebraMap_mem _ a)
      Algebra.subset_adjoin))

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.firstChart_fg_and_isNoetherianRing (k : Type u) [Field k] [PerfectField k] [Algebra k A] [Algebra.FiniteType k A]
    (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (hcc : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS))
    (i : Fin C.chartCount) (hu : IsUnit (C.chartGenerator i)) : (C.chartAlgebra i).FG ∧ IsNoetherianRing (C.chartAlgebra i) := by
  haveI : IsArtinianRing K := hR.1
  haveI : IsReduced K := hR.2.1
  haveI := Algebra.FiniteType.isNoetherianRing k A
  have hfg : (C.chartAlgebra i).FG := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.integralClosure_fg_of_adjoin_finite k _ _ ((Set.finite_range _).image _) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.adjoin_image_mul_inverse_eq_blowupChartAdjoin C i)
    (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.isLocalization_of_exists_unit_denominator _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_unit_fraction_blowupChartAdjoin hR C hcc i hu))
  exact ⟨hfg, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.isNoetherianRing_of_fg _ hfg⟩

abbrev _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.secondBlowupChartAdjoin (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (i : Fin C.chartCount) (l : Fin (C.centerCount i)) : Subalgebra A K :=
  Algebra.adjoin A ((C.chartAlgebra i : Set K) ∪ (fun n => n * Ring.inverse (C.centerGenerator i l)) '' Set.range (C.centerGenerator i))

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.blowupChartAdjoin_le_firstChart (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (i : Fin C.chartCount) : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.blowupChartAdjoin A C.chartGenerator (C.chartGenerator i) ≤ C.chartAlgebra i :=
  fun x hx => _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.adjoin_le_normalizedBlowup _ _ _ hx

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.firstChart_le_secondBlowupChartAdjoin (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (i : Fin C.chartCount) (l : Fin (C.centerCount i)) : C.chartAlgebra i ≤ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.secondBlowupChartAdjoin C i l :=
  fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.secondChart_fg_and_isNoetherianRing (k : Type u) [Field k] [PerfectField k] [Algebra k A] [Algebra.FiniteType k A]
    (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (hcc : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS))
    (i : Fin C.chartCount) (hu : IsUnit (C.chartGenerator i)) (l : Fin (C.centerCount i)) :
    (C.secondChartAlgebra i l).FG ∧ IsNoetherianRing (C.secondChartAlgebra i l) ∧ IsNoetherianRing (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.secondBlowupChartAdjoin C i l) ∧
      IsLocalization (nonZeroDivisors (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.secondBlowupChartAdjoin C i l)) K := by
  haveI : IsArtinianRing K := hR.1
  haveI : IsReduced K := hR.2.1
  haveI := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨s, hs⟩ := (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.firstChart_fg_and_isNoetherianRing k hR C hcc i hu).1
  have hL : IsLocalization (nonZeroDivisors (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.secondBlowupChartAdjoin C i l)) K :=
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.isLocalization_of_exists_unit_denominator _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_unit_fraction_mono ((_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.blowupChartAdjoin_le_firstChart C i).trans (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.firstChart_le_secondBlowupChartAdjoin C i l)) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_unit_fraction_blowupChartAdjoin hR C hcc i hu))
  have hR' : Algebra.adjoin A ((s : Set K) ∪ (fun n => n * Ring.inverse (C.centerGenerator i l)) '' Set.range (C.centerGenerator i)) =
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.secondBlowupChartAdjoin C i l := by
    unfold _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.secondBlowupChartAdjoin
    rw [Algebra.adjoin_union, Algebra.adjoin_union, hs, Algebra.adjoin_eq]
  have hfin : ((s : Set K) ∪ (fun n => n * Ring.inverse (C.centerGenerator i l)) '' Set.range (C.centerGenerator i)).Finite :=
    s.finite_toSet.union ((Set.finite_range _).image _)
  have hfg : (C.secondChartAlgebra i l).FG := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.integralClosure_fg_of_adjoin_finite k _ _ hfin hR' hL
  have hfg' : (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.secondBlowupChartAdjoin C i l).FG := ⟨hfin.toFinset, by rw [hfin.coe_toFinset, hR']⟩
  exact ⟨hfg, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.isNoetherianRing_of_fg _ hfg, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.isNoetherianRing_of_fg _ hfg', hL⟩

end

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.ChartFiniteness
