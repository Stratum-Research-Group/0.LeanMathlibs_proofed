import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.ExistenceOfCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.AffineValuationTest
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm.NonarchimedeanNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.PowersIntoBoundary
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.UntiltRingLocality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.UnitGeneralization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStages.NoetherianStages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.PartialRegularSystem
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UncountablePerfectValuation
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.SncLocalRings.SncAtLocalRings.RegularSystemOfParametersDescent
import Desingularization.LogResolution.ResolutionOverIntegers.SncLocalRings.SncAtLocalRings.RegularSystemOfParametersDescentSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.PrincipalPowerStalk
open AlgebraicGeometry CategoryTheory Topology
open scoped NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isLUB_image_span_singleton {R A : Type*} [CommRing R] [CommRing A] {nm : A → ℝ≥0} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm nm) (ψ : R →+* A) (f : R) :
    IsLUB ((fun x => (nm (ψ x) : ℝ)) '' (Ideal.span {f} : Set R)) (nm (ψ f)) := by
  refine ⟨?_, fun b hb => hb ⟨f, Ideal.mem_span_singleton_self f, rfl⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  simp only [map_mul, h.map_mul, NNReal.coe_mul]
  exact_mod_cast mul_le_of_le_one_left zero_le (h.le_one _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.principal_power_stalk_of_norm_and_factorization (hTR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesTransferRegularParameters.{u} p) (hEx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsTubePointOverBaseAt.{u} p) (hTub : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesPreserveSpecializationPointwise.{u} p)
    (hGP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.StalkPrimeIsGeneralization.{u}) (hCN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.NormSupremumComparison.{u}) (hUN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IdealNormEqSupremum.{u} p) (hYF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.PowerFactorsIntoBoundary.{u})
    (hUG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.UntiltNormNonzeroOffBoundary.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.BoundaryPrincipalAtStalks.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb hC w hw hwχ
  have hC' := hC
  obtain ⟨hFpr, -, hAdmW, -, hNBl, -, hOI, hTilt, hSncIn, hGood, -⟩ := hC'
  have hD : 0 < Θ.D := hAdmW.1
  obtain ⟨O, _, _, _, Vp, hAC, hF1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.existsUncountablePerfectValuation.{u} p
  obtain ⟨y, hwy⟩ := hEx s T Θ X J K W ν χ L γ tb Jb hC O Vp hAC hF1 w hw hwχ
  obtain ⟨hreg, m, z, r, κ, b, hspan, hdim, hκ, hZ, ⟨ι, hι, hcol⟩, hnorm⟩ :=
    hTR s T Θ X J K W ν χ L γ tb Jb hC O Vp hAC hF1 w y hwy
  have := hreg
  have : IsDomain (W.presheaf.stalk w) := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  set a : Fin r → W.presheaf.stalk w := fun i => z (κ i) with ha_def
  have hpart : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters a := _root_.Desingularization.LogResolution.ExistenceOfResolution.LocalDescent.RegularLocalRings.RegularSystemsOfParameters.Descent.isPartOfRegularSystemOfParameters_comp_injective z
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.LocalDescent.RegularLocalRings.RegularSystemsOfParameters.Descent.isPartOfRegularSystemOfParameters_of_span_eq_maximalIdeal z hspan hdim) κ hκ
  have haP : ∀ i, Prime (a i) := fun i =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.prime_of_toCotangent_ne_zero (a i) (hpart.1 i) (hpart.2.ne_zero i)
  have hne : ∀ i k, i ≠ k → ¬ a i ∣ a k := fun i k hik => _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.not_dvd_of_partialRegularSystem a hpart hik
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isNoetherianRing_intLocalization.{u} p
  have : LocallyOfFiniteType X.str := X.crs.2.1
  have : IsLocallyNoetherian X.V := LocallyOfFiniteType.isLocallyNoetherian X.str
  have hft : LocallyOfFiniteType (ν ≫ X.str) := by
    obtain ⟨B, bb, ν', hb, hνb, hfin, -⟩ := hNBl
    have : LocallyOfFiniteType bb := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
    have : LocallyOfFiniteType ν := by rw [← hνb]; infer_instance
    infer_instance
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ X.str)
  obtain ⟨_, ⟨U0, hU0, rfl⟩, hwU, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
  let U : W.affineOpens := ⟨U0, hU0⟩
  have hUn : IsNoetherianRing Γ(W, U.1) := IsLocallyNoetherian.component_noetherian U
  let Tset : Set (W.presheaf.stalk w) :=
    (fun x => W.presheaf.germ U.1 w hwU x) '' ((J.comap ν).ideal U : Set Γ(W, U.1))
  have hcl : ∀ n, IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb n) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStages.noetherianSpace_and_isClosed_stages p s T hFpr tb.Vb (tb.colour χ.C L) Jb hSncIn Θ.m).2
  obtain ⟨N, e, Uy, hyU, f, hN, hIf, c, hcU, hfN⟩ := hYF _ _ _ y (hGood y) hcl r b ι hι hcol
  have key : ∀ (w' : W) (hw'w : w' ⤳ w), w' ∈ ((X.π.comap ν).support : Set W) →
      ∃ (φ : W.presheaf.stalk w → ℝ≥0) (M : ℝ≥0), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm φ ∧
        (∀ x, φ x = 1 ↔ IsUnit (W.presheaf.stalkSpecializes hw'w x)) ∧ (∀ k, φ (a k) ≠ 0) ∧
        IsLUB (φ '' Tset) M ∧ M ^ (Θ.D * N) = ∏ k, φ (a k) ^ e k := by
    intro w' hw'w hw'Z
    have hw'χ : ν.base w' ∈ Set.range χ.c.base :=
      (hw'w.map ν.continuous).mem_open (IsOpenImmersion.isOpen_range χ.c) hwχ
    obtain ⟨y', hw'y'⟩ := hEx s T Θ X J K W ν χ L γ tb Jb hC O Vp hAC hF1 w' hw'Z hw'χ
    have hy'y : y' ⤳ y := (hTub s T Θ X J K W ν χ L γ tb Jb hC O Vp hAC hF1 w' w y' y hw'y' hwy).1 hw'w
    obtain ⟨jj, τb, hCh, hCorr, ⟨P', hP'ν, hP'c⟩, ⟨ρ', hρ', hρ'c⟩⟩ := hw'y'
    have hOyL : IsLocalRing (WittVector p O ⧸ Ideal.span {jj (χ.C.equation p)}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isLocalRing_untiltRing Vp hCh.2
    have hOL : IsLocalRing O := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isLocalRing_of_perfectValuation Vp
    have hP'w' : P'.base (IsLocalRing.closedPoint _) = w' :=
      hP'c _ (IsLocalRing.isClosed_singleton_closedPoint _)
    have hρ'y' : ρ'.base (IsLocalRing.closedPoint O) = y' :=
      hρ'c _ (IsLocalRing.isClosed_singleton_closedPoint _)
    subst hP'w' hρ'y'
    have hNo := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isNonarchimedeanNorm_untiltNorm Vp hCh.2
    let ψ : W.presheaf.stalk w →+* (WittVector p O ⧸ Ideal.span {jj (χ.C.equation p)}) :=
      (Scheme.stalkClosedPointTo P').hom.comp (W.presheaf.stalkSpecializes hw'w).hom
    let ψs : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.stalk y →+* O :=
      (Scheme.stalkClosedPointTo ρ').hom.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.stalkSpecializes hy'y).hom
    have hL := hCN W X.V ν J _ P' w hw'w U hwU (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp (jj (χ.C.equation p))) hNo
    rw [hP'ν, ← hUN X.V χ J O Vp jj hCh] at hL
    obtain ⟨M, hMc, hML⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.exists_nnreal_isLUB_of_isLUB_coe hL (Ideal.zero_mem _)
    refine ⟨fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp (jj (χ.C.equation p)) (ψ x), M, hNo.comp ψ, fun x => ?_, fun k => ?_, ?_, ?_⟩
    · constructor
      · intro hx
        exact (isUnit_map_iff (Scheme.stalkClosedPointTo P').hom _).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isUnit_of_untiltNorm_eq_one Vp hCh.2 hx)
      · intro hx
        exact hNo.map_eq_one_of_isUnit (hx.map (Scheme.stalkClosedPointTo P').hom)
    · refine hUG s T Θ X J K W ν χ L γ tb Jb hC O Vp hAC hF1 jj hCh hOyL P' hP'ν w hw'w (a k) ?_
      intro w'' h'' hno
      by_contra hnu
      exact hno (hZ k w'' h'' hnu)
    · rw [Set.image_image]; exact hML
    · have hLy := hCN (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) tb.Vb.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb) Jb O ρ' y hy'y Uy hyU
        (fun a => Vp.v a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isNonarchimedeanNorm_valuation Vp)
      rw [hρ', hIf] at hLy
      have hLy2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isLUB_image_span_singleton (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isNonarchimedeanNorm_valuation Vp)
        (ψs.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.germ Uy.1 y hyU).hom) f
      have hβ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (tb.point τb) Jb = (Vp.v (ψs ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.germ Uy.1 y hyU f)) : ℝ) :=
        hLy.unique hLy2
      have hti := hTilt.2.2 O Vp hAC hF1 jj τb hCh hCorr
      rw [hβ, ← hMc] at hti
      have hMD : M ^ Θ.D = Vp.v (ψs ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.germ Uy.1 y hyU f)) := by
        exact_mod_cast hti.symm
      rw [pow_mul, hMD, ← (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isNonarchimedeanNorm_valuation Vp).map_pow, ← map_pow, hfN, map_mul, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isNonarchimedeanNorm_valuation Vp).map_mul,
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isNonarchimedeanNorm_valuation Vp).map_eq_one_of_isUnit (hcU.map ψs), one_mul, map_prod, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isNonarchimedeanNorm_valuation Vp).map_prod]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [map_pow, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isNonarchimedeanNorm_valuation Vp).map_pow]
      congr 1
      exact (hnorm i jj τb hCh hCorr hOyL hOL P' ρ' hP'ν hρ' hw'w hy'y).symm
  have hi : ∀ i, ∃ (φ : W.presheaf.stalk w → ℝ≥0) (M : ℝ≥0), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm φ ∧ (∀ x, φ x = 1 ↔ ¬ a i ∣ x) ∧
      φ (a i) ≠ 0 ∧ IsLUB (φ '' Tset) M ∧ M ^ (Θ.D * N) = ∏ k, φ (a k) ^ e k := by
    intro i
    have hq : (Ideal.span {a i}).IsPrime := (Ideal.span_singleton_prime (haP i).ne_zero).2 (haP i)
    obtain ⟨w', h, hu⟩ := hGP W w _ hq
    have hw'Z : w' ∈ ((X.π.comap ν).support : Set W) :=
      hZ i w' h (by rw [hu, not_not]; exact Ideal.mem_span_singleton_self (a i))
    obtain ⟨φ, M, h1, h2, h3, h4, h5⟩ := key w' h hw'Z
    exact ⟨φ, M, h1, fun x => by rw [h2, hu, Ideal.mem_span_singleton], h3 i, h4, h5⟩
  have h0 : ∃ (φ : W.presheaf.stalk w → ℝ≥0) (M : ℝ≥0), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm φ ∧ (∀ x, φ x = 1 → IsUnit x) ∧
      (∀ k, φ (a k) ≠ 0) ∧ IsLUB (φ '' Tset) M ∧ M ^ (Θ.D * N) = ∏ k, φ (a k) ^ e k := by
    obtain ⟨φ, M, h1, h2, h3, h4, h5⟩ := key w (specializes_refl w) hw
    refine ⟨φ, M, h1, fun x hx => ?_, h3, h4, h5⟩
    have := (h2 x).1 hx
    rwa [TopCat.Presheaf.stalkSpecializes_refl] at this
  obtain ⟨g', hg'0, hg'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.exists_span_pow_eq_span_of_norms a haP hne Tset Θ.D N hD hN e hi h0
  letI : Algebra Γ(W, U0) (W.presheaf.stalk w) := TopCat.Presheaf.algebra_section_stalk W.presheaf (⟨w, hwU⟩ : U0)
  have hloc : IsLocalization.AtPrime (W.presheaf.stalk w) (hU0.primeIdealOf ⟨w, hwU⟩).asIdeal :=
    hU0.isLocalization_stalk ⟨w, hwU⟩
  obtain ⟨⟨s0, t0⟩, hst⟩ := IsLocalization.mk'_surjective (hU0.primeIdealOf ⟨w, hwU⟩).asIdeal.primeCompl g'
  have hunit : IsUnit (algebraMap Γ(W, U0) (W.presheaf.stalk w) (t0 : Γ(W, U0))) :=
    IsLocalization.map_units _ t0
  have hgs : algebraMap Γ(W, U0) (W.presheaf.stalk w) s0 =
      g' * algebraMap Γ(W, U0) (W.presheaf.stalk w) (t0 : Γ(W, U0)) := by
    rw [← hst, IsLocalization.mk'_spec]
  have hgerm : W.presheaf.germ U.1 w hwU s0 = g' * algebraMap Γ(W, U0) (W.presheaf.stalk w) (t0 : Γ(W, U0)) :=
    hgs
  refine ⟨Θ.D, U, hwU, s0, hD, hUn, ?_, ?_⟩
  · rw [hgerm]
    exact mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hg'0 hunit.ne_zero)
  · rw [Ideal.map_pow, hgerm, Ideal.span_singleton_mul_right_unit hunit]
    exact hg'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.stalkPrimeIsGeneralization : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.StalkPrimeIsGeneralization.{u} := fun X x q hq => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.exists_generization_isUnit_iff X x q (hP := hq)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.principal_power_stalk_of_norm_hypotheses (hTR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesTransferRegularParameters.{u} p) (hEx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsTubePointOverBaseAt.{u} p) (hTub : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesPreserveSpecializationPointwise.{u} p)
    (hCN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.NormSupremumComparison.{u}) (hUN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IdealNormEqSupremum.{u} p) (hUG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.UntiltNormNonzeroOffBoundary.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.BoundaryPrincipalAtStalks.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.principal_power_stalk_of_norm_and_factorization hTR hEx hTub _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.stalkPrimeIsGeneralization hCN hUN _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.powerFactorsIntoBoundary hUG

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.PrincipalPowerStalk
