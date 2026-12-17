import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.ColourSupports
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.TiltPointCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.UniformizerUnits
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.chartEquiv_divisorMonomial {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) :
    R.ringEquiv (∏ i, χ.C.coord i ^ χ.C.α i) = ∏ i, R.doubleChart.C.coord i ^ R.doubleChart.C.α i := by
  rw [map_prod]
  have ht : ∀ i, R.ringEquiv (χ.C.coord i) = R.doubleChart.C.coord (Fin.cast R.dim_eq.symm i) := by
    intro i
    have := congrArg (fun f => f (MvPolynomial.X i)) R.chartMap_eq
    simp only [RingHom.comp_apply] at this
    simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord, MvPolynomial.rename_X] using this
  have ha : ∀ i, χ.C.α i = R.doubleChart.C.α (Fin.cast R.dim_eq.symm i) := by
    intro i
    rw [R.coeff_eq]
    simp
  simp_rw [map_pow, ht, ha]
  exact Fintype.prod_equiv (finCongr R.dim_eq.symm) _ _ (fun i => rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltInclusion_uniformizer {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) :
    R.doubleChart.ιb R.doubleChart.πRb = R.quotientPrimeMap (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i)) := by
  rw [R.doubleChart.hπb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.quotientPrimeMap, Ideal.quotientMap_mk]
  show _ = Ideal.Quotient.mk _ (R.ringEquiv _)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.chartEquiv_divisorMonomial]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.divisorMonomial_mem_iff {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ}
    (hL : χ.IsStrictWithColours X L γ) (P : PrimeSpectrum (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)})) :
    Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i) ∈ P.asIdeal ↔
      ∃ n, ∃ l ∈ L n, Ideal.Quotient.mk _ (χ.C.coord l) ∈ P.asIdeal := by
  constructor
  · intro h
    rw [map_prod] at h
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := P.isPrime)).1 h
    rw [map_pow] at hi
    have hα : χ.C.α i ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hi
      exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 hi)
    have hxs : i ∈ χ.C.xs := by
      by_contra hn
      exact hα (χ.C.α_zero i hn)
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.exists_colour_of_mem hL P i hxs (P.isPrime.mem_of_pow_mem _ hi)
  · rintro ⟨n, l, hl, ht⟩
    have hlx : l ∈ χ.C.xs := (hL.2.2.2.2.2.2.2 n).1 hl
    have h1 : χ.C.coord l ∣ ∏ i, χ.C.coord i ^ χ.C.α i :=
      (dvd_pow_self _ (by have := χ.C.α_pos l hlx; omega)).trans
        (Finset.dvd_prod_of_mem (fun i => χ.C.coord i ^ χ.C.α i) (Finset.mem_univ l))
    exact Ideal.mem_of_dvd _ (map_dvd _ h1) ht

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.isUnitIn_uniformizer_iff_not_mem_divisor {s : ℕ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {J : X.V.IdealSheafData}
    {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ} (hL : χ.IsStrictWithColours X L γ)
    {tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S} {Jb : tb.Vb.X.IdealSheafData} (hAdm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.IsAdmissibleChart T Θ X J χ L tb Jb) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ)
    [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb)] (MY : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField)
    (hMY : ∀ (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (b : R.doubleChart.Rb) (x : χ.S), R.doubleChart.ιb b = R.quotientPrimeMap (Ideal.Quotient.mk _ x) →
      MY.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.germ ⊤ y trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.towerFunction T Θ χ L tb Jb x))) =
        (b : R.SpecialField))
    (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (MY.point y) ((R.doubleChart.πRb : R.doubleChart.Rb) : R.SpecialField) ↔ ∀ n, y ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb n := by
  have he := hMY y R.doubleChart.πRb _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltInclusion_uniformizer R)
  rw [← he]
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (MY.point y) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField MY y _) ↔ _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isUnitIn_stalkToField_iff, ← Scheme.mem_basicOpen_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.towerFunction]
  have hpre := Scheme.preimage_basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb ≫ tb.e.hom) (U := ⊤)
    ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}))).inv
      (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i)))
  refine (iff_of_eq (congrArg (fun U => y ∈ U) hpre.symm)).trans ?_
  change (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb ≫ tb.e.hom).base y ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S).basicOpen _ ↔ _
  rw [basicOpen_eq_of_affine]
  have hB : (⋃ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb m) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb).base ⁻¹' (⋃ m, tb.colour χ.C L m) :=
    hAdm.2.2.2.1
  have hz : ∀ m, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb).base y ∈ tb.colour χ.C L m ↔
      ∃ l ∈ L m, Ideal.Quotient.mk _ (χ.C.coord l) ∈
        (show PrimeSpectrum (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) from
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb ≫ tb.e.hom).base y).asIdeal := by
    intro m
    rw [Scheme.Hom.comp_apply]
    show tb.e.hom.base _ ∈ ⋃ l ∈ L m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ.C l ↔ _
    simp only [Set.mem_iUnion, exists_prop, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus]
    refine exists_congr fun l => and_congr_right fun _ => ?_
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.mem_zeroLocus_spec_iff _ _
  change Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i) ∉
    (show PrimeSpectrum (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) from
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb ≫ tb.e.hom).base y).asIdeal ↔ _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.divisorMonomial_mem_iff hL]
  constructor
  · intro h n hyn
    apply h
    have h1 : y ∈ ⋃ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb m := Set.mem_iUnion.2 ⟨n, hyn⟩
    rw [hB] at h1
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 h1
    exact ⟨m, (hz m).1 hm⟩
  · rintro h ⟨m, hm⟩
    have h1 : y ∈ ⋃ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb m := by
      rw [hB]
      exact Set.mem_iUnion.2 ⟨m, (hz m).2 hm⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h1
    exact h n hn

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.UniformizerUnits
