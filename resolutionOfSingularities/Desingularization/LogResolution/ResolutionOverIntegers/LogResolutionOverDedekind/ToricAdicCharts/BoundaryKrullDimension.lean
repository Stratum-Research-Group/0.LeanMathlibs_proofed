import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.BoundaryPrimeFlatness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartBoundaryRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatDimensionFormula
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceRetraction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceComplementIdeal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricFlatDimension
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPolynomialReduction IsLocalRing
universe w

theorem boundaryKrullDimFormula : BoundaryKrullDimFormula.{w} := by
  intro p _ r c Q S _ T z _ h
  letI := algebraMonoidAlgebra T.toToricFPair
  letI := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPolynomialReduction.toricPolynomialEval T.toToricFPair).toAlgebra
  haveI := isScalarTower_toricPolynomialEval T.toToricFPair
  haveI := T.noeth
  haveI : IsNoetherianRing ULiftInt.{w} := isNoetherianRing_uLiftInt
  haveI : IsDomain ULiftInt.{w} := isDomain_uLiftInt
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  haveI hPn : IsNoetherianRing (ToricPolynomialRing ULiftInt.{w} Q c) := isNoetherianRing_toricPolynomialRing ULiftInt.{w} Q c T.toric.1
  haveI : Module.Flat (ToricPolynomialRing ULiftInt.{w} Q c) S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPolynomialReduction.flat_toricPolynomialRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement.{w} hp0 T.toToricFPair
  haveI : IsScalarTower (AddMonoidAlgebra ULiftInt.{w} Q) (ToricPolynomialRing ULiftInt.{w} Q c) (LocalizationAt z) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply (AddMonoidAlgebra ULiftInt.{w} Q) S (LocalizationAt z),
        IsScalarTower.algebraMap_apply (AddMonoidAlgebra ULiftInt.{w} Q) (ToricPolynomialRing ULiftInt.{w} Q c) S,
        ← IsScalarTower.algebraMap_apply (ToricPolynomialRing ULiftInt.{w} Q c) S (LocalizationAt z)]
  set f1 : ToricPolynomialRing ULiftInt.{w} Q c →+* LocalizationAt z := algebraMap (ToricPolynomialRing ULiftInt.{w} Q c) (LocalizationAt z) with hf1
  have hf1f : f1.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  set w0 := z.comap (algebraMap (ToricPolynomialRing ULiftInt.{w} Q c) S) with hw0
  have hw1 : (maximalIdeal (LocalizationAt z)).comap f1 = w0 := by
    have e := Localization.AtPrime.under_maximalIdeal (I := z)
    rw [Ideal.under_def] at e
    rw [hf1, IsScalarTower.algebraMap_eq (ToricPolynomialRing ULiftInt.{w} Q c) S (LocalizationAt z), ← Ideal.comap_comap, e]
  have A1 := ringKrullDim_eq_height_add_of_flat Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.ringKrullDim_eq_add_closedFiber_of_flat.{w} f1 hf1f w0 hw1
  have hA1 := (flatness_of_isBoundaryPrime T z h).1 ∅ ⟨Set.empty_subset _, fun a ha => ha.elim⟩
  have hMI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{w} Q (LocalizationAt z) ∅ = ⊥ := by simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal]
  have hNZD : algebraMap S (LocalizationAt z) T.boundaryEquation ∈ nonZeroDivisors (LocalizationAt z) := by
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    have := hA1 x (by rw [hMI, hx]; exact Ideal.zero_mem _)
    rwa [hMI, Ideal.mem_bot] at this
  have hFFz : T.boundaryEquation ∈ z := by
    rw [ToricAdicChartPair.boundaryEquation]
    exact z.sub_mem h.pz (z.mul_mem_right _ h.αz)
  have hFFm : algebraMap S (LocalizationAt z) T.boundaryEquation ∈ maximalIdeal (LocalizationAt z) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hFFz
  have h1 : ringKrullDim (LocalizationQuotient z T.boundaryEquation) + 1 = ringKrullDim (LocalizationAt z) :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hNZD hFFm
  have hIpEz : primeMonomialIdeal ULiftInt.{w} Q ((p : ℕ) : ULiftInt.{w}) S (nonUnitExponents ULiftInt.{w} Q S z) ≤ z := by
    refine sup_le ?_ (monomialIdeal_nonUnitExponents_le z)
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, const_natCast]
    exact h.pz
  have hIPw : ∀ G : AddSubmonoid (Fin r → ℤ), (Q : Set (Fin r → ℤ)) \ G ⊆ nonUnitExponents ULiftInt.{w} Q S z →
      primeMonomialIdeal ULiftInt.{w} Q ((p : ℕ) : ULiftInt.{w}) (ToricPolynomialRing ULiftInt.{w} Q c) ((Q : Set (Fin r → ℤ)) \ G) ≤ w0 := by
    intro G hG
    rw [hw0, ← Ideal.map_le_iff_le_comap, map_primeMonomialIdeal]
    refine le_trans (sup_le_sup_left ?_ _) hIpEz
    rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal, Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    exact Ideal.subset_span ⟨q, hG hq, rfl⟩
  have hmax : (Ideal.span {((p : ℕ) : ULiftInt.{w})}).IsMaximal := uLiftInt_span_natCast_isMaximal p
  have hQw := hIPw Q (by simp)
  have hlies : w0.LiesOver (Ideal.span {((p : ℕ) : ULiftInt.{w})}) := by
    constructor
    rw [Ideal.under_def]
    refine hmax.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _)) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    exact hQw (Ideal.mem_sup_left (Ideal.subset_span rfl))
  have hht : w0.height = 1 + (w0.map (facePolyProjection ULiftInt.{w} Q ((p : ℕ) : ULiftInt.{w}) Q c (isFace_self Q))).height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (Ideal.span {((p : ℕ) : ULiftInt.{w})}) w0,
      height_span_singleton_eq_one_of_isMaximal (uLiftInt_natCast_ne_zero p) hmax]
    congr 1
    have hI : (Ideal.span {((p : ℕ) : ULiftInt.{w})}).map (algebraMap ULiftInt.{w} (ToricPolynomialRing ULiftInt.{w} Q c)) =
        primeMonomialIdeal ULiftInt.{w} Q ((p : ℕ) : ULiftInt.{w}) (ToricPolynomialRing ULiftInt.{w} Q c) ((Q : Set (Fin r → ℤ)) \ (Q : Set (Fin r → ℤ))) := by
      rw [Ideal.map_span, Set.image_singleton, primeMonomialIdeal, Set.sdiff_self]
      have : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{w} Q (ToricPolynomialRing ULiftInt.{w} Q c) ∅ = ⊥ := by simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal]
      rw [this, sup_bot_eq]
      rfl
    rw [hI, ← map_quotientFaceEquiv_map_mk ULiftInt.{w} Q _ c Q (isFace_self Q) w0 hQw, RingEquiv.height_map]
  set F := unitFaceSubmonoid ULiftInt.{w} Q S z with hFdef
  have hF : IsFace Q F := isFace_unitFaceSubmonoid ULiftInt.{w} Q S z
  have hFfg : F.FG := fg_of_isFace T.toric.1 hF
  have hFeq : (Q : Set (Fin r → ℤ)) \ (F : Set (Fin r → ℤ)) = nonUnitExponents ULiftInt.{w} Q S z := sdiff_unitFaceSubmonoid_eq_nonUnitExponents S z
  have hFw := hIPw F (subset_of_eq hFeq)
  have fQ := ringKrullDim_quotient_map_facePolyProjection monoidPolyDomainKrullDim ULiftInt.{w} Q _ hmax c Q (isFace_self Q) T.toric.1 w0 hQw
  have fF := ringKrullDim_quotient_map_facePolyProjection monoidPolyDomainKrullDim ULiftInt.{w} Q _ hmax c F hF hFfg w0 hFw
  rw [finrank_span_eq_of_isToric Q T.toric] at fQ
  have hle : Module.finrank ℤ (Submodule.span ℤ (F : Set (Fin r → ℤ))) + c ≤ r + c := by
    have := finrank_span_le (F : Set (Fin r → ℤ)); omega
  have key := eq_sub_add_of_add_eq_of_add_eq _ _ _ _ _ hle fQ fF
  have e1 : r + c - (Module.finrank ℤ (Submodule.span ℤ (F : Set (Fin r → ℤ))) + c) =
      rankModSpan (unitFace ULiftInt.{w} Q S z) := by
    simp only [rankModSpan]
    rw [Nat.add_sub_add_right]
    rfl
  rw [e1] at key
  set J := primeMonomialIdeal ULiftInt.{w} Q ((p : ℕ) : ULiftInt.{w}) (ToricPolynomialRing ULiftInt.{w} Q c) ((Q : Set (Fin r → ℤ)) \ (F : Set (Fin r → ℤ))) with hJ
  have hJz : J.map f1 = Ideal.span {const ULiftInt.{w} Q (LocalizationAt z) ((p : ℕ) : ULiftInt.{w})} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{w} Q (LocalizationAt z) (nonUnitExponents ULiftInt.{w} Q S z) := by
    rw [hJ, hf1, map_primeMonomialIdeal, primeMonomialIdeal, hFeq]
  have hJw : J ≤ w0 := hFw
  have hIzw : J.map f1 ≤ w0.map f1 := Ideal.map_mono hJw
  have hwmax : w0.map f1 ≤ maximalIdeal (LocalizationAt z) := by rw [Ideal.map_le_iff_le_comap, hw1]
  have hIzmax : J.map f1 ≤ maximalIdeal (LocalizationAt z) := hIzw.trans hwmax
  haveI : Nontrivial (LocalizationAt z ⧸ J.map f1) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hIzmax)
  haveI : IsLocalRing (LocalizationAt z ⧸ J.map f1) := .of_surjective' _ Ideal.Quotient.mk_surjective
  set f2 : ToricPolynomialRing ULiftInt.{w} Q c ⧸ J →+* LocalizationAt z ⧸ J.map f1 := Ideal.quotientMap (J.map f1) f1 Ideal.le_comap_map with hf2
  have hf2f : f2.Flat := flat_quotientMap_map f1 J hf1f
  haveI := isPrime_map_quotient_mk w0 J hJw
  have hw2 : (maximalIdeal (LocalizationAt z ⧸ J.map f1)).comap f2 = w0.map (Ideal.Quotient.mk J) := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.mem_comap, hf2, Ideal.quotientMap_mk, quotientMk_mem_maximalIdeal_iff _ hIzmax, mk_mem_map_quotient_mk_iff w0 J hJw a, ← hw1,
      Ideal.mem_comap]
  have A2 := ringKrullDim_eq_height_add_of_flat Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.ringKrullDim_eq_add_closedFiber_of_flat.{w} f2 hf2f (w0.map (Ideal.Quotient.mk J)) hw2
  have hht2 : (w0.map (Ideal.Quotient.mk J)).height =
      (w0.map (facePolyProjection ULiftInt.{w} Q ((p : ℕ) : ULiftInt.{w}) F c hF)).height := by
    rw [← map_quotientFaceEquiv_map_mk ULiftInt.{w} Q _ c F hF w0 hJw, RingEquiv.height_map]
  have hfib : ringKrullDim ((LocalizationAt z ⧸ J.map f1) ⧸ (w0.map (Ideal.Quotient.mk J)).map f2) =
      ringKrullDim (LocalizationAt z ⧸ w0.map f1) := by
    have e2 : (w0.map (Ideal.Quotient.mk J)).map f2 = (w0.map f1).map (Ideal.Quotient.mk (J.map f1)) := by
      rw [Ideal.map_map, Ideal.map_map, hf2, Ideal.quotientMap_comp_mk]
    rw [e2]
    exact ringKrullDim_eq_of_ringEquiv ((DoubleQuot.quotQuotEquivQuotSup _ _).trans
      (Ideal.quotEquivOfEq (sup_eq_right.2 hIzw)))
  have A2' : ringKrullDim (LocalizationAt z ⧸ J.map f1) =
      ((w0.map (facePolyProjection ULiftInt.{w} Q ((p : ℕ) : ULiftInt.{w}) F c hF)).height : WithBot ℕ∞) + ringKrullDim (LocalizationAt z ⧸ w0.map f1) := by
    rw [A2, hht2, hfib]
  rw [hJz] at A2'
  rw [A2']
  apply eq_of_add_one_eq_add_one
  rw [h1, A1, hht]
  push_cast
  rw [key]
  abel

theorem boundaryStratumRegular : BoundaryStratumRegular.{w} := by
  intro p _ r c Q S _ T z _ h
  letI := algebraMonoidAlgebra T.toToricFPair
  have hB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialQuotientRegularity.isRegularLocalRing_localizationAt_quotient_monomialIdeal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, w} T.toToricFPair z h.pz
  exact ⟨@Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isDomain _ _ hB, exists_sup_span_eq_maximalIdeal_of_isRegularLocalRing _ hB⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
