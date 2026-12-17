import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientsByPrimes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.ZeroFrames
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.VarietiesOverPrimeFields
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.TiltsOnStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NonUnitInLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleGradedChartConstruction.DoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.FractionChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.ExistenceFromGenerators
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.exists_generators_in_fractionRing {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] (I : Ideal A) :
    ∃ (T : Finset (FractionRing A)) (t : T → A), (∀ x, algebraMap A (FractionRing A) (t x) = x) ∧
      Ideal.span (Set.range t) = I := by
  classical
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian I)
  refine ⟨G.image (algebraMap A (FractionRing A)), fun x => (Finset.mem_image.1 x.2).choose,
    fun x => (Finset.mem_image.1 x.2).choose_spec.2, ?_⟩
  rw [← hG]
  congr 1
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    exact (Finset.mem_image.1 x.2).choose_spec.1
  · intro ha
    refine ⟨⟨algebraMap A (FractionRing A) a, Finset.mem_image_of_mem _ ha⟩, ?_⟩
    apply IsFractionRing.injective A (FractionRing A)
    exact (Finset.mem_image.1 (Finset.mem_image_of_mem (algebraMap A (FractionRing A)) ha)).choose_spec.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.tau_comp_rename_finCast_refl {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (h : n = n) :
    (RingEquiv.refl S).toRingHom.comp C.τ = C.τ.comp (MvPolynomial.rename (Fin.cast h)).toRingHom := by
  have e : (Fin.cast h) = id := funext fun _ => rfl
  rw [e, MvPolynomial.rename_id]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.xIndices_map_finCongr_refl {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (h : n = n) :
    C.xs = C.xs.map (finCongr h).toEmbedding := by
  have e : (finCongr h) = Equiv.refl _ := Equiv.ext fun _ => rfl
  rw [e]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.exists_chartModelRing_of (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.InjectiveModuloDefiningElement.{u} p) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.SncModuloDefiningElement.{u} p) (h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.SncModuloPrime.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRingExists.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb _ hCH _
  obtain ⟨_, _, hAdmW, hWin, _, hSt, _, hAdm⟩ := hCH
  obtain ⟨f, hf⟩ := hSt.2.2.1
  have hdP := hSt.1
  have hdE := hSt.2.1
  obtain ⟨hTI, hFS, -, -, -, ⟨Kb, e, he, hKbs, hKbN, hKbn⟩, -⟩ := hAdm
  have : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ) := hdE
  have : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ) := hdP
  letI : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ) := ((Ideal.Quotient.mk (Ideal.span {χ.C.equation p})).comp f).toAlgebra
  have : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ) := hf.comp_surjective Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ) := Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ)
  letI : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.primeFieldHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.natCast_p_eq_zero_quotient (p := p) χ.S)).toAlgebra
  have : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.finiteType_reductionHom χ.S ⟨f, hf⟩
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ) := Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ)
  have hinjE : Function.Injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ)) := h1 s X χ L γ hSt f
  obtain ⟨hfE, F, hcE, hXE, hsE, hplE⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.exists_zeroFrame_isChart hinjE
    (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)) p Fact.out
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.notIsUnitAndNeZeroInLocalization.{u} p).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.natCast_mem_span_divisorMonomial χ) (h2 s X χ L γ hSt)
  obtain ⟨hfP, Fb, hcP, hXP, hsP, hplP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.exists_zeroFrame_isChart (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ)).injective
    (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)}) (∏ i, χ.C.coord i ^ χ.C.α i)) p Fact.out
    (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.natCast_eq_zero_primeField]; exact not_isUnit_zero) (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.natCast_p_eq_zero_quotient]; exact Ideal.zero_mem _)
    (h3 s X χ L γ tb Jb hSt hFS)
  let Dc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleGradedChartConstruction.doubleChart (p := p) χ.S χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.fractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.fractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.equivFractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ) (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i)))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.equivFractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ) (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i))) f
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.equivFractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ)).toRingEquiv (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.equivFractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ)).toRingEquiv
      (fun a => (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.equivFractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ)).symm.commutes a)
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.equivFractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ)).symm_apply_apply _) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.equivFractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ)).symm_apply_apply _)
  let R0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ :=
    { GenericField := FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ), faithfulSMul_generic := hfE, SpecialField := FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ), faithfulSMul_special := hfP, frameRank := 0, genericFrame := F, specialFrame := Fb,
      reduction := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.residueHom p, doubleChart := Dc, genericGenerators := ∅, specialGenerators := ∅, dim_eq := rfl, ringEquiv := RingEquiv.refl _,
      chartMap_eq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.tau_comp_rename_finCast_refl χ.C rfl
      coeff_eq := fun _ => rfl
      chartCoords_eq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.xIndices_map_finCongr_refl χ.C rfl
      generator_eq := rfl
      equiv_map_boundary := rfl }
  obtain ⟨Tf, tf, htf, hspE⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.exists_generators_in_fractionRing (A := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ) (Ideal.map R0.quotientBoundaryMap (Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (K.comap χ.c)) ^ e))
  obtain ⟨Tbf, tbf, htbf, hspP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.exists_generators_in_fractionRing (A := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ)
    (Ideal.map R0.quotientPrimeMap (Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (Kb.comap tb.e.inv)) ^ Θ.D'))
  let R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ := { R0 with genericGenerators := Tf, specialGenerators := Tbf }
  refine ⟨R, ?_, e, Θ.D', Kb, fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.equivFractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ) (tf x), fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.equivFractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ) (tbf x),
    he, hAdmW.2.1, hKbN, hKbs, hXE, hXP, htf, htbf, ?_, ?_, ?_⟩
  · have mE : ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.fractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ)), R' ∈ F.X := fun R' hR' => by rw [hXE]; exact hR'
    have mP : ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.fractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ)), R' ∈ Fb.X := fun R' hR' => by rw [hXP]; exact hR'
    exact ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.equivFractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ)).toRingEquiv.symm.bijective, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.equivFractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ)).toRingEquiv.symm.bijective,
      hf, hcE, mE, hcP, mP, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.localizedIntegersResidue_surjective, fun R' hR' => hplE R' (mE R' hR'), fun R' hR' => hplP R' (mP R' hR'),
      fun R' hR' => (hsE R' (mE R' hR')).1, fun R' hR' => (hsP R' (mP R' hR')).1⟩
  · have e : (fun x => R.doubleChart.ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.equivFractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ) (tf x))) = tf :=
      funext fun x => (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.equivFractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ)).symm_apply_apply (tf x)
    rw [e]
    exact hspE
  · have e : (fun x => R.doubleChart.ιb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.equivFractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ) (tbf x))) = tbf :=
      funext fun x => (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.equivFractionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime χ)).symm_apply_apply (tbf x)
    rw [e]
    exact hspP
  · intro O _ _ _ Vp hac hF1 j τb hCh hCorr
    rw [hWin.2.2 O Vp hac hF1 χ L γ hSt tb Jb hTI j τb hCh hCorr, hKbn O Vp hac hF1 τb hCorr.1, ← pow_mul,
      ← pow_mul, mul_comm]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.ExistenceFromGenerators
