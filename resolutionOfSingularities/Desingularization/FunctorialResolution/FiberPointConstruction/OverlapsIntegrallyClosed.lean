import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.ChartOverlaps
import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.ChartFiniteness
import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.ChartsUnderSmoothMaps
import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.DegreeCoefficients
import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.IntegralClosureIdeals
import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.ReesFractions
import Desingularization.FunctorialResolution.GoodSetups.BaseChangeBasics
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.SmoothPairIndependence.AdjoiningInverses
import Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapLocalization
namespace Desingularization.FunctorialResolution.FiberPointConstruction.OverlapsIntegrallyClosed
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

open scoped nonZeroDivisors

noncomputable section

section

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.overlap_isIntegrallyClosed_isNoetherian_of_setup (k : Type u) [Field k] [PerfectField k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K]
    [Algebra A K] [Algebra.FiniteType k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔈 : Submodule A K) (𝔞 IS : Ideal A)
    (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (hC : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularChain 𝔞 𝔈 IS C)
    (B KB : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [CommRing KB] [Algebra B KB]
    (P : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothPair k A K Q 𝔞 IS B KB) (𝔈B : Submodule B KB) (hRB : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum P.baseData 𝔈B (IS.map P.firstMap))
    (i : Fin C.chartCount) (l : Fin (C.centerCount i)) (i' : Fin C.chartCount) (l' : Fin (C.centerCount i'))
    (hnn : Submodule.span (Algebra.adjoin B ((P.firstFractionMap '' (C.chartAlgebra i : Set K)) ∪ P.secondFractionMap '' (C.chartAlgebra i' : Set K)))
          (P.firstFractionMap '' Set.range (C.centerGenerator i)) =
        Submodule.span (Algebra.adjoin B ((P.firstFractionMap '' (C.chartAlgebra i : Set K)) ∪ P.secondFractionMap '' (C.chartAlgebra i' : Set K)))
          (P.secondFractionMap '' Set.range (C.centerGenerator i'))) :
    let Dv := Algebra.adjoin B ((P.firstFractionMap '' (C.secondChartAlgebra i l : Set K)) ∪ P.secondFractionMap '' (C.secondChartAlgebra i' l' : Set K))
    let C₁ := Algebra.adjoin B (P.firstFractionMap '' (C.secondChartAlgebra i l : Set K))
    let C₂ := Algebra.adjoin B (P.secondFractionMap '' (C.secondChartAlgebra i' l' : Set K))
    (∀ z : KB, IsIntegral Dv z → z ∈ Dv) ∧ IsNoetherianRing Dv ∧
      (letI : Algebra k Dv := ((algebraMap B Dv).comp (algebraMap k B)).toAlgebra; Algebra.FiniteType k Dv) ∧
      IsIntegrallyClosed Dv ∧
      (∃ u ∈ C₁, ∃ w ∈ Dv, u * w = 1 ∧ Dv = Algebra.adjoin B ((C₁ : Set KB) ∪ {w})) ∧
      (∃ u ∈ C₂, ∃ w ∈ Dv, u * w = 1 ∧ Dv = Algebra.adjoin B ((C₂ : Set KB) ∪ {w})) := by
  intro Dv C₁ C₂
  have hcc1 := hC.1.1
  have hcc := hC.1.2.1
  have hnnG := hC.1.2.2.1
  haveI : IsArtinianRing KB := hRB.1
  haveI := Algebra.FiniteType.isNoetherianRing k B
  have E1 := (fun (_ : Unit) => letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (P.firstMap : A →+* B); haveI : Algebra.Smooth A B := P.smooth_first
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.map_firstChart_of_smooth k P.firstFractionMap P.isBaseChange_first hR hRB C hcc1 i (hcc i)) ()
  have E2 := (fun (_ : Unit) => letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (P.secondMap : A →+* B); haveI : Algebra.Smooth A B := P.smooth_second
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.map_firstChart_of_smooth k P.secondFractionMap P.isBaseChange_second hR hRB C hcc1 i' (hcc i')) ()
  have C1 := (fun (_ : Unit) => letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (P.firstMap : A →+* B); haveI : Algebra.Smooth A B := P.smooth_first
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.map_secondChart_of_smooth k P.firstFractionMap P.isBaseChange_first hR hRB C hcc1 i (hcc i) l (hnnG i l).2) ()
  have C2 := (fun (_ : Unit) => letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (P.secondMap : A →+* B); haveI : Algebra.Smooth A B := P.smooth_second
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.map_secondChart_of_smooth k P.secondFractionMap P.isBaseChange_second hR hRB C hcc1 i' (hcc i') l' (hnnG i' l').2) ()
  have hM1 := (fun (_ : Unit) => letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (P.firstMap : A →+* B); _root_.Desingularization.FunctorialResolution.GoodSetups.isBaseChange_properties A K B KB P.firstFractionMap Q P.baseData P.isBaseChange_first) ()
  have hM2 := (fun (_ : Unit) => letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (P.secondMap : A →+* B); _root_.Desingularization.FunctorialResolution.GoodSetups.isBaseChange_properties A K B KB P.secondFractionMap Q P.baseData P.isBaseChange_second) ()
  have hrat := (fun (_ : Unit) => letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (P.firstMap : A →+* B); _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_unit_fraction_map_firstChart P.isBaseChange_first hR hRB C hcc1 i (hcc i)) ()
  have m₂ : ∀ n ∈ Set.range (fun j => P.firstFractionMap (C.chartGenerator j)),
      n * P.secondFractionMap (Ring.inverse (C.chartGenerator i')) ∈ Algebra.adjoin B (P.secondFractionMap '' (C.chartAlgebra i' : Set K)) := by
    rintro _ ⟨j, rfl⟩
    have h := hM1.1 (1, 1) _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.firstGenerator_mem_reesComponent_one_one hR.2.2.1 C hcc1 j)
    rw [hM2.2.1 (1, 1)] at h
    exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mul_mem_of_mem_span_of_forall_mul_mem _ (by rintro _ ⟨x, hx, rfl⟩; exact E2.2.2.2.2.2 x hx) h
  have m₁ : ∀ n ∈ Set.range (fun j => P.secondFractionMap (C.chartGenerator j)),
      n * P.firstFractionMap (Ring.inverse (C.chartGenerator i)) ∈ Algebra.adjoin B (P.firstFractionMap '' (C.chartAlgebra i : Set K)) := by
    rintro _ ⟨j, rfl⟩
    have h := hM2.1 (1, 1) _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.firstGenerator_mem_reesComponent_one_one hR.2.2.1 C hcc1 j)
    rw [hM1.2.1 (1, 1)] at h
    exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mul_mem_of_mem_span_of_forall_mul_mem _ (by rintro _ ⟨x, hx, rfl⟩; exact E1.2.2.2.2.2 x hx) h
  have L1 := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.ratios_mem_and_le_adjoin_of_isIntegral _ _ (H₁ := Set.range (fun j => P.firstFractionMap (C.chartGenerator j))) ⟨i, rfl⟩ E1.2.2.2.1 E2.2.2.2.1 E1.1 m₂ (m₁ _ ⟨i', rfl⟩) E2.2.2.1
  have M1 := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.ratios_mem_and_le_adjoin_of_isIntegral _ _ (H₁ := Set.range (fun j => P.secondFractionMap (C.chartGenerator j))) ⟨i', rfl⟩ E2.2.2.2.1 E1.2.2.2.1 E2.1 m₁ (m₂ _ ⟨i, rfl⟩) E1.2.2.1
  have hDv : Dv = Algebra.adjoin B ((C₁ : Set KB) ∪ C₂) := by
    simp only [Dv, C₁, C₂, Algebra.adjoin_union, Algebra.adjoin_eq]
  have hDv' : Dv = Algebra.adjoin B ((C₂ : Set KB) ∪ C₁) := by rw [hDv, Set.union_comm]
  have LT2 := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.exists_inverse_adjoin_union_eq_of_span_eq _ _ _ _ C₁ C₂ L1.1 L1.2.1 L1.2.2.1 L1.2.2.2 C1.2.1 C2.2.1
    (Set.mem_image_of_mem _ (Set.mem_range_self l)) (Set.mem_image_of_mem _ (Set.mem_range_self l'))
    C1.2.2.2.2.1 C2.2.2.2.2.1 C1.2.2.1 C2.2.2.1 C1.1 C2.2.2.2.1 hnn
  have LT1 := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.exists_inverse_adjoin_union_eq_of_span_eq _ _ _ _ C₂ C₁ M1.1 M1.2.1 M1.2.2.1 M1.2.2.2 C2.2.1 C1.2.1
    (Set.mem_image_of_mem _ (Set.mem_range_self l')) (Set.mem_image_of_mem _ (Set.mem_range_self l))
    C2.2.2.2.2.1 C1.2.2.2.2.1 C2.2.2.1 C1.2.2.1 C2.1 C1.2.2.2.1 (by rw [Set.union_comm]; exact hnn.symm)
  refine LT2.elim fun u₂ hu₂ => hu₂.2.elim fun w₂ hw₂ => LT1.elim fun u₁ hu₁ => hu₁.2.elim fun w₁ hw₁ => ?_
  have hD : Dv = Algebra.adjoin B ((C₂ : Set KB) ∪ {w₂}) := hDv.trans hw₂.2.2
  have hcl : ∀ z : KB, IsIntegral Dv z → z ∈ Dv := by
    intro z hz
    rw [hD] at hz ⊢
    exact _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.mem_adjoin_inv_of_isIntegral C₂ C2.2.2.2.1 hu₂.1 hw₂.2.1 z hz
  have hfg : Dv.FG := by
    rw [hD, Algebra.adjoin_union, Algebra.adjoin_eq]
    exact C2.2.2.2.2.2.sup ⟨{w₂}, by simp⟩
  haveI hft : Algebra.FiniteType B Dv := (Subalgebra.fg_iff_finiteType _).1 hfg
  have hE1Dv : Algebra.adjoin B (P.firstFractionMap '' (C.chartAlgebra i : Set K)) ≤ Dv :=
    (Algebra.adjoin_le C1.2.1).trans (Algebra.adjoin_mono (Set.subset_union_left))
  haveI : IsLocalization (nonZeroDivisors Dv) KB := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.isLocalization_of_exists_unit_denominator Dv (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_unit_fraction_mono hE1Dv hrat)
  refine ⟨hcl, Algebra.FiniteType.isNoetherianRing B Dv, ?_, ?_,
    ⟨u₁, hu₁.1, w₁, hDv' ▸ hw₁.1, hw₁.2.1, hDv'.trans hw₁.2.2⟩, ⟨u₂, hu₂.1, w₂, hDv ▸ hw₂.1, hw₂.2.1, hD⟩⟩
  · letI : Algebra k Dv := ((algebraMap B Dv).comp (algebraMap k B)).toAlgebra
    haveI : IsScalarTower k B Dv := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact Algebra.FiniteType.trans (S := B) ‹_› hft
  · exact (isIntegrallyClosed_iff KB).2 (fun {x} hx => ⟨⟨x, hcl x hx⟩, rfl⟩)

end

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.overlap_isIntegrallyClosed_isNoetherian : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChartOverlapsNormal.{u} := by
  intro k _ _ A K _ _ _ _ _ _ Q 𝔈 𝔞 IS hR C hC hJ B KB _ _ _ _ _ _ P 𝔈B hRB i l i' l' hnn
  have S := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.overlap_isIntegrallyClosed_isNoetherian_of_setup k A K Q 𝔈 𝔞 IS hR C hC B KB P 𝔈B hRB i l i' l' hnn
  have hcc1 := hC.1.1
  have hcc := hC.1.2.1
  have hJGm := hC.1.2.2.2.1
  refine ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1, ?_, ?_⟩
  · refine S.2.2.2.2.1.elim fun u₁ hu₁ => hu₁.2.elim fun w₁ hw₁ => ?_
    letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (P.firstMap : A →+* B)
    haveI : Algebra.Smooth A B := P.smooth_first
    exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.integralClosureIdeal_span_map_eq_of_adjoin_inv P.firstFractionMap P.isBaseChange_first.1 (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField_injective P.isBaseChange_first.1 P.isBaseChange_first (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_fraction_of_reesDatum hR)) (C.secondChartAlgebra i l)
      (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.secondChart_fg_and_isNoetherianRing k hR C hcc1 i (hcc i) l).2.1 _ (by rintro _ ⟨j, rfl⟩; exact (hJGm i l j).1) (hJ ⟨i, l⟩) _
      hu₁.1 hw₁.2.1 hw₁.2.2
  · refine S.2.2.2.2.2.elim fun u₂ hu₂ => hu₂.2.elim fun w₂ hw₂ => ?_
    letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (P.secondMap : A →+* B)
    haveI : Algebra.Smooth A B := P.smooth_second
    exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.integralClosureIdeal_span_map_eq_of_adjoin_inv P.secondFractionMap P.isBaseChange_second.1 (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField_injective P.isBaseChange_second.1 P.isBaseChange_second (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_fraction_of_reesDatum hR)) (C.secondChartAlgebra i' l')
      (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.secondChart_fg_and_isNoetherianRing k hR C hcc1 i' (hcc i') l').2.1 _ (by rintro _ ⟨j, rfl⟩; exact (hJGm i' l' j).1) (hJ ⟨i', l'⟩) _
      hu₂.1 hw₂.2.1 hw₂.2.2

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.OverlapsIntegrallyClosed
