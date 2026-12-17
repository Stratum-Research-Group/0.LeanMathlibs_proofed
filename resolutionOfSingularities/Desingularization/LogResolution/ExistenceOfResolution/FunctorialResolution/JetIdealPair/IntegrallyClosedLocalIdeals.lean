import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.IdealNormGluing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.IntegralClosurePowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.TransferToCharts
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosureSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralClosurePowIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.IntegrallyClosedLocalIdeals
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.exists_integrallyClosed_local_ideal {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (hft : ∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* χ.S, f.FiniteType)
    (π J : V.IdealSheafData)
    (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _))
    (k : ℕ) (hk : 0 < k) :
    ∃ K : (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf K ∧
      (K.support : Set (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})))) ⊆
        ((π.comap χ.c).support : Set (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})))) ∧
      ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j : χ.S →+* WittVector p O),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ.asChartOfDomain j K =
          max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ i, χ.C.coord i ^ χ.C.α i)) ^ k : ℝ≥0) : ℝ) := by
  classical
  obtain ⟨H, hH⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_finset_span_eq χ.S hft
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (J.comap χ.c)).comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})))
  set T : Finset χ.S := insert ((∏ i, χ.C.coord i ^ χ.C.α i) ^ k) H with hT
  have hTmem : (∏ i, χ.C.coord i ^ χ.C.α i) ^ k ∈ T := Finset.mem_insert_self _ _
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow (_root_.Desingularization.Blowup.specIdealSheaf
    (Ideal.span ((Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) '' (T : Set χ.S)))) 1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.isIntegrallyClosedIdealSheaf_integralClosurePow _, ?_, ?_⟩
  · intro x hx
    rw [SetLike.mem_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.integralClosurePow_specIdealSheaf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.mem_support_specIdealSheaf_iff] at hx
    obtain ⟨Iπ, hIπ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (π.comap χ.c)
    have hIπ' : Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} = Iπ := by
      have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf Iπ
      rw [← hIπ, hπ] at h
      exact SetLike.coe_injective h
    show x ∈ (π.comap χ.c).support
    rw [hIπ, ← hIπ', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.mem_support_specIdealSheaf_iff, Ideal.map_span, Set.image_singleton, Scheme.zeroLocus_span]
    rw [Scheme.mem_zeroLocus_iff] at hx ⊢
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    have hmem := Ideal.mem_map_of_mem (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv.hom
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.le_integralClosureIdeal (Ideal.span ((Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) '' (T : Set χ.S)))
        (Ideal.subset_span ⟨_, hTmem, rfl⟩))
    have := hx _ hmem
    rwa [map_pow, map_pow, Scheme.basicOpen_pow _ _ hk] at this
  · intro O _ _ _ Vp j hD
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.untiltIdealNorm_self_eq_sup Vp χ T j hD, hT, Finset.sup_insert, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.chartIdealUntiltNorm_eq_sup Vp χ j hD J H hH, map_pow,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_pow Vp hD, NNReal.coe_max, max_comm]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.IntegrallyClosedLocalIdeals
