import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.UntiltPointsOfSpecPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.ChartEquivalenceTransport
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Topology

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.prod_finCast {N : Type*} [CommMonoid N] (f : Fin χ.n → N) :
    ∏ i : Fin R.doubleChart.n, f (Fin.cast R.dim_eq i) = ∏ i, f i :=
  Fintype.prod_equiv (finCongr R.dim_eq) _ _ (fun _ => rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.chartEquiv_coordinate (i : Fin R.doubleChart.n) : R.doubleChart.C.coord i = R.ringEquiv (χ.C.coord (Fin.cast R.dim_eq i)) := by
  have h := congrArg (fun f => f (MvPolynomial.X (Fin.cast R.dim_eq i))) R.chartMap_eq
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.rename_X, Fin.cast_cast, Fin.cast_eq_self] at h
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]
  exact h.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.comp_chartEquiv_coordinate {X : Type*} [CommRing X] (φ : χ.S →+* X) (i : Fin R.doubleChart.n) :
    (φ.comp R.ringEquiv.symm.toRingHom) (R.doubleChart.C.coord i) = φ (χ.C.coord (Fin.cast R.dim_eq i)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.chartEquiv_coordinate]; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.comp_chartEquiv_definingElement {X : Type*} [CommRing X] (φ : χ.S →+* X) :
    (φ.comp R.ringEquiv.symm.toRingHom) (R.doubleChart.C.equation p) = φ (χ.C.equation p) := by
  rw [← R.equiv_map_boundary]; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.mem_xIndices_chartEquiv (i : Fin R.doubleChart.n) : i ∈ R.doubleChart.C.xs ↔ Fin.cast R.dim_eq i ∈ χ.C.xs := by
  rw [R.chartCoords_eq, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨Fin.cast R.dim_eq i, h, by simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.divisorMonomial_comp_chartEquiv {O : Type u} [CommRing O] (τ : χ.S →+* O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer R.doubleChart.C (τ.comp R.ringEquiv.symm.toRingHom) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.comp_chartEquiv_coordinate, R.coeff_eq]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.prod_finCast R (fun i => τ (χ.C.coord i) ^ χ.C.α i)

end

section
variable {p : ℕ} [Fact p.Prime] {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ)
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.isLift_comp_chartEquiv {j : χ.S →+* WittVector p O} {τ₀ : Fin χ.n → O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp χ.C j τ₀) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp R.doubleChart.C (j.comp R.ringEquiv.symm.toRingHom) (fun i => τ₀ (Fin.cast R.dim_eq i)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hp : (∏ i : Fin R.doubleChart.n, τ₀ (Fin.cast R.dim_eq i) ^ R.doubleChart.C.α i) = ∏ i, τ₀ i ^ χ.C.α i := by
    simp only [R.coeff_eq]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.prod_finCast R (fun i => τ₀ i ^ χ.C.α i)
  refine ⟨fun i hi => ?_, by rw [hp]; exact h2, by rw [hp]; exact h3⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.comp_chartEquiv_coordinate]
  exact h1 _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.mem_xIndices_chartEquiv R i).1 hi)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.isTiltPoint_comp_chartEquiv {τ : χ.S →+* O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ.C τ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp R.doubleChart.C (τ.comp R.ringEquiv.symm.toRingHom) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint at h ⊢
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.divisorMonomial_comp_chartEquiv]
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.correspond_comp_chartEquiv {j : χ.S →+* WittVector p O} {τ : χ.S →+* O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j τ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp R.doubleChart.C (j.comp R.ringEquiv.symm.toRingHom) (τ.comp R.ringEquiv.symm.toRingHom) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.isTiltPoint_comp_chartEquiv R Vp h1, fun i hi => ?_, fun s => ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.comp_chartEquiv_coordinate, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.comp_chartEquiv_coordinate, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.comp_chartEquiv_definingElement, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.divisorMonomial_comp_chartEquiv]
    exact h2 _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.mem_xIndices_chartEquiv R i).1 hi)
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.comp_chartEquiv_definingElement, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.divisorMonomial_comp_chartEquiv]
    exact h3 _

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.specMap_global_ΓSpecIso_inv {R₁ R₂ : CommRingCat.{u}} (f : R₁ ⟶ R₂) (c : R₁) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R₁).inv c) = (Scheme.ΓSpecIso R₂).inv (f c) := by
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.pullbackToChart_comp_chart {V W : Scheme.{u}} (ν : W ⟶ V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ ≫ χ.c = (ν ⁻¹ᵁ χ.c.opensRange).ι ≫ ν :=
  IsOpenImmersion.lift_fac _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.comp_pullbackToChart_of_lift {V W : Scheme.{u}} (ν : W ⟶ V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c]
    (j : χ.S →+* WittVector p O)
    (P' : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)
    (hP' : P' ≫ (ν ⁻¹ᵁ χ.c.opensRange).ι ≫ ν = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) :
    P' ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ = Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span {j (χ.C.equation p)}) j
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))))) := by
  rw [← cancel_mono χ.c, Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.pullbackToChart_comp_chart, hP']
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.pullbackChartFunction_global_eq {V W : Scheme.{u}} (ν : W ⟶ V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c]
    (j : χ.S →+* WittVector p O)
    (P' : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)
    (hP' : P' ≫ (ν ⁻¹ᵁ χ.c.opensRange).ι ≫ ν = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) (y : χ.S) :
    (Scheme.ΓSpecIso _).hom (P'.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.baseFunction ν χ y)) = Ideal.Quotient.mk _ (j y) := by
  have h1 : P'.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.baseFunction ν χ y) = (P' ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv (Ideal.Quotient.mk _ y)) := rfl
  rw [h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.comp_pullbackToChart_of_lift ν χ j P' hP', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.specMap_global_ΓSpecIso_inv]
  simp [Ideal.quotientMap_mk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltChartFunction_global_eq {s : ℕ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (L : Fin s → Finset (Fin χ.n)) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData)
    (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O) (ρ' : Spec (CommRingCat.of O) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb)
    (hρ : ρ' ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb = tb.point τb) (x : χ.S) :
    (Scheme.ΓSpecIso _).hom (ρ'.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.towerFunction T Θ χ L tb Jb x)) = τb (Ideal.Quotient.mk _ x) := by
  have e : ρ' ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb ≫ tb.e.hom = Spec.map (CommRingCat.ofHom τb) := by
    rw [← Category.assoc, hρ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt.point, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h1 : ρ'.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.towerFunction T Θ χ L tb Jb x) = (ρ' ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb ≫ tb.e.hom).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}))).inv (Ideal.Quotient.mk _ x)) := rfl
  rw [h1, e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.specMap_global_ΓSpecIso_inv]
  simp

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.ChartEquivalenceTransport
