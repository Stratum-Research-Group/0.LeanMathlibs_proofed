import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NoetherianNormalCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.PrincipalAffineCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.EtaleBaseChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.GenericPointsAndCodimension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.NonZeroDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceSubschemeMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceSubschemes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PrimeToPUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.NormalSubschemes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.SemistableDataOnOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.LocalizationFactorization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.ClosedEmbedding
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.ChartExistence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_nodeChart (p : ℕ) [Fact p.Prime] (XX : Scheme.{u}) [IsNoetherian XX] (s : XX ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u})
    [LocallyOfFiniteType s] (π : XX.IdealSheafData) (hNorm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme XX)
    (hreg : ∀ x : XX, x ∉ (π.support : Set XX) → IsRegularLocalRing (XX.presheaf.stalk x))
    (hcl : IsClosed ((π.support : Set XX) \ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p))
    (m : ℕ) (U : Fin m → XX.affineOpens) (t : ∀ i, Γ(XX, (U i).1))
    (hdom : ∀ i, IsDomain Γ(XX, (U i).1))
    (havoid : ∀ i, ((U i).1 : Set XX) ∩ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p = ∅)
    (hgen : ∀ i, π.ideal (U i) = Ideal.span {t i})
    (htn : ∀ i, t i ∈ nonZeroDivisors Γ(XX, (U i).1))
    (hpmem : ∀ i, ((p : ℕ) : Γ(XX, (U i).1)) ∈ Ideal.span {t i})
    (hmeet : ∀ i, (((U i).1 : Set XX) ∩ ((π.support : Set XX) \ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p)).Nonempty)
    (hcov : (π.support : Set XX) \ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p ⊆ ⋃ i, ((U i).1 : Set XX)) :
    Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.{u} p XX π) := by
  have hft : ∀ i, Algebra.FiniteType ℤ Γ(XX, (U i).1) := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.finiteType_int_of_locallyOfFiniteType s (U i)
  choose sv hsv using fun i => Ideal.mem_span_singleton'.1 (hpmem i)
  obtain ⟨Rn, φa, d, e, hφ, hT, -, hd, he, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_closed_embedding_product_in_semistable_model (p := p) (fun i => (Γ(XX, (U i).1) : Type u)) t sv
    (fun i => by rw [mul_comm]; exact hsv i)
  have hφ' : Function.Surjective φa.toRingHom := hφ
  have he' : ∀ i, φa.toRingHom (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl (e i)))) = Pi.single i 1 := he
  have hd' : φa.toRingHom (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl d))) = 0 := hd
  have hT' : φa.toRingHom (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr 0))) =
      fun i => algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(XX, (U i).1)) (t i) := hT
  have hle : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement p Γ(XX, (U i).1) ≤ nonZeroDivisors Γ(XX, (U i).1) := by
    intro i
    obtain ⟨x, hxU, hxS, -⟩ := hmeet i
    have := hdom i
    rintro _ ⟨n, hn, rfl⟩
    apply mem_nonZeroDivisors_of_ne_zero
    intro h0
    have hn' : ¬ (p : ℤ) ∣ n := fun h => hn (show n ∈ Ideal.span {(p : ℤ)} from Ideal.mem_span_singleton.2 h)
    have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isUnit_germ_intCast_of_not_dvd p π (U i) (t i) (hgen i) (hpmem i) x hxU hxS n hn'
    rw [algebraMap_int_eq, eq_intCast] at h0
    rw [h0, map_zero] at hu
    exact not_isUnit_zero hu
  have hdomL : ∀ i, IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(XX, (U i).1)) := fun i => by
    have := hdom i
    exact IsLocalization.isDomain_of_le_nonZeroDivisors (M := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement p _) _ (hle i)
  have hpne : ∀ i, ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(XX, (U i).1)) ≠ 0 := by
    intro i h0
    obtain ⟨x, hxU, -, hxv⟩ := hmeet i
    have hA : ((p : ℕ) : Γ(XX, (U i).1)) = 0 := by
      apply IsLocalization.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(XX, (U i).1)) (hle i)
      rw [map_natCast, map_zero]; exact h0
    apply hxv
    show ((p : ℕ) : XX.presheaf.stalk x) = 0
    have := congrArg (XX.presheaf.germ (U i).1 x hxU) hA
    rwa [map_natCast, map_zero] at this
  have hflat : ∀ S : Finset (Fin m), Module.Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S) := by
    intro S
    haveI : ∀ i : S, Module.Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(XX, (U i.1).1)) := fun i => by
      have := hdomL i.1; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.flat_localInt_of_isDomain p _ (hpne i.1)
    infer_instance
  let cd : Fin m → ℕ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceCodim p U φa.toRingHom d hd' hdomL
  let C : Finset ℕ := Finset.univ.image cd
  let cv : Fin C.card → ℕ := fun k => (C.equivFin.symm k).1
  let Sk : Fin C.card → Finset (Fin m) := fun k => Finset.univ.filter (fun i => cd i = cv k)
  have hcpos : ∀ k, 1 ≤ cv k := by
    intro k
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (C.equivFin.symm k).2
    rw [show cv k = cd i from hi.symm]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.one_le_pieceCodim_and_krullDim_eq p U φa.toRingHom d hd' hdomL i).1
  have hst : ∀ k z, IsIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φa.toRingHom e he' (Sk k) hφ' ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p).stalkMap z) :=
    fun k z => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isIso_stalkMap_pieceSubschemeMap_comp_baseChange p s U φa.toRingHom e he' (Sk k) hφ' z
  let E : Fin C.card → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p := fun k =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.semistableDatumOfOpen p Rn (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e (Sk k)).ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φa.toRingHom e he' (Sk k)) (cv k) (hcpos k)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isReduced_subscheme_of_isNormalScheme _ _ (hst k) hNorm) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isNormalScheme_subscheme_of_isNormalScheme _ _ (hst k) hNorm)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.mem_ideal_of_mul_mem_of_stalk _ _ (fun z g hg => by
        have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isAffine_pieceSubscheme p U φa.toRingHom e he' (Sk k) hφ'
        exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.eq_zero_of_germ_mul_eq_zero (fun x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.eq_zero_of_mul_coord_zero_eq_zero p U φa.toRingHom e he' (Sk k) hφ' t hT' htn x hx) z g hg))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.krullDim_stalk_eq_of_minimal_in_support p U φa.toRingHom d hd' hdomL e he' (Sk k) hφ' (cv k) (fun i hi => (Finset.mem_filter.1 hi).2))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isRegularLocalRing_off_zeroLocus_of_stalk _ _ (hst k) _ π hreg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.mem_support_iff_mem_zeroLocus_coord_zero p s U φa.toRingHom e he' (Sk k) hφ' π t hgen hT'))
  refine ⟨{
    n := C.card, R := Rn, E := E, e := fun k => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e (Sk k)).ι,
    e_open := fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isOpenImmersion_chartOpen_ι p e (Sk k), e_coord := fun k => rfl,
    quasiProjective := fun k => @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isQuasiProjOver_of_isOpenImmersion p _ Rn _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen.{u} p e (Sk k)).ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isOpenImmersion_chartOpen_ι.{u} p e (Sk k)),
    flatOverBase := fun k => by have := hflat (Sk k); exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.flat_pieceSubscheme_structureMorphism p U e (Sk k) φa he' hφ',
    codim_injective := fun k l h => C.equivFin.symm.injective (Subtype.ext h),
    ι := fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φa.toRingHom e he' (Sk k) hφ' ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p,
    flat := fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.flat_pieceSubschemeMap_comp_baseChange p s U φa.toRingHom e he' (Sk k) hφ',
    quasiCompact := fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.quasiCompact_pieceSubschemeMap_comp_baseChange p s U φa.toRingHom e he' (Sk k) hφ',
    stalk := hst,
    comap_eq_parameterIdeal := fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.comap_pieceSubschemeMap_eq_span p s U φa.toRingHom e he' (Sk k) hφ' π t hgen hT',
    mem_support_iff := fun k x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.mem_support_iff_mem_zeroLocus_coord_zero p s U φa.toRingHom e he' (Sk k) hφ' π t hgen hT' x,
    range_disjoint_fiber := ?_, cover := ?_, isClosed_support_diff := hcl,
    etale_pullback := fun k l => by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.etale_pieceSubschemeMap' p s U φa.toRingHom e he' (Sk k) hφ'
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.etale_pieceSubschemeMap' p s U φa.toRingHom e he' (Sk l) hφ'
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.etale_pullback_projections p s (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φa.toRingHom e he' (Sk k) hφ') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φa.toRingHom e he' (Sk l) hφ'),
    etale_refinement := ?_ }⟩
  · intro k
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨z, rfl⟩, hv⟩
    obtain ⟨i, hi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_mem_affineOpen_pieceSubschemeMap p s U φa.toRingHom e he' (Sk k) hφ' z
    exact (Set.eq_empty_iff_forall_notMem.1 (havoid i.1)) _ ⟨hi, hv⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hx)
    have hyx : (U i).2.fromSpec ((U i).2.primeIdealOf ⟨x, hi⟩) = x := (U i).2.fromSpec_primeIdealOf ⟨x, hi⟩
    have hdisj := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.disjoint_primeToP_asIdeal p π (U i) (t i) (hgen i) (hpmem i) ((U i).2.primeIdealOf ⟨x, hi⟩)
      (by rw [hyx]; exact hx.1)
    have hr : (U i).2.primeIdealOf ⟨x, hi⟩ ∈
        Set.range (PrimeSpectrum.comap (algebraMap Γ(XX, (U i).1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(XX, (U i).1)))) := by
      rw [PrimeSpectrum.localization_comap_range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(XX, (U i).1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement p _)]
      exact hdisj
    obtain ⟨w, hw⟩ := hr
    let k := C.equivFin ⟨cd i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hk : cv k = cd i := by simp [cv, k]
    have hiS : i ∈ Sk k := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk.symm⟩
    refine Set.mem_iUnion.2 ⟨k, ?_⟩
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.mem_range_pieceSubschemeMap_comp_baseChange p s U φa.toRingHom e he' (Sk k) hφ' i hiS w
    have hw' : (Spec.map (CommRingCat.ofHom (algebraMap Γ(XX, (U i).1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(XX, (U i).1))))) w =
        (U i).2.primeIdealOf ⟨x, hi⟩ := hw
    rwa [hw', hyx] at h
  · intro k l F A B hA hB
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.quasiCompact_pieceSubschemeMap p s U φa.toRingHom e he' (Sk k) hφ'
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.quasiCompact_pieceSubschemeMap p s U φa.toRingHom e he' (Sk l) hφ'
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.etale_pieceSubschemeMap' p s U φa.toRingHom e he' (Sk k) hφ'
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.etale_pieceSubschemeMap' p s U φa.toRingHom e he' (Sk l) hφ'
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_etale_pair_cover p s (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φa.toRingHom e he' (Sk k) hφ') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φa.toRingHom e he' (Sk l) hφ') A B

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.nonempty_chart (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCoverExists.{u} p := by
  intro j R W w hS XX q hC
  have hN : IsNoetherian XX := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.chart_isNoetherian p j R W w hS XX q hC
  have hV := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.vertical_locus_isClopen p j R W w hS XX q hC
  obtain ⟨m, U, t, hdom, havoid, hgen, htn, hpmem, hmeet, hcov⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.exists_principal_affine_cover_off_vertical p j R W w hS XX q hC
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isProper_tower_stage_projection R W
  have := W.lft
  have : IsProper q := hC.2.1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_nodeChart p XX (q ≫ (R.T W).p j ≫ W.s) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartNormality.isNormalScheme_of_canonicalNormalizedBlowup hC)
    hC.2.2.2.2 hV.2 m U t hdom havoid hgen htn hpmem hmeet hcov

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.ChartExistence
