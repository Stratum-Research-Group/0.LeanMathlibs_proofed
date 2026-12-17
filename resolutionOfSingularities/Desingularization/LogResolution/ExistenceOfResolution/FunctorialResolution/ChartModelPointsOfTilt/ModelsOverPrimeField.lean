import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.UniformizerUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImageChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.ModelsOverPrimeField
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.quotientModPChartEquiv_bijective {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) : Function.Bijective R.quotientPrimeMap := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.quotientPrimeMap, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    obtain ⟨d, hd⟩ := hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨R.ringEquiv.symm d, ?_⟩
    apply R.ringEquiv.injective
    rw [map_mul, map_natCast, RingEquiv.apply_symm_apply]
    exact hd
  · intro z
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Ideal.Quotient.mk _ (R.ringEquiv.symm d), ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.quotientPrimeMap, Ideal.quotientMap_mk]
    show Ideal.Quotient.mk _ (R.ringEquiv (R.ringEquiv.symm d)) = _
    rw [RingEquiv.apply_symm_apply]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) (hb : Function.Bijective R.doubleChart.ιb) :
    (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* R.SpecialField :=
  R.doubleChart.Rb.val.toRingHom.comp ((RingEquiv.ofBijective R.doubleChart.ιb hb).symm.toRingHom.comp R.quotientPrimeMap)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField_eq_of {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) (hb : Function.Bijective R.doubleChart.ιb)
    (x : χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) (b : R.doubleChart.Rb) (h : R.doubleChart.ιb b = R.quotientPrimeMap x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb x = b := by
  have : (RingEquiv.ofBijective R.doubleChart.ιb hb).symm (R.quotientPrimeMap x) = b := by
    rw [RingEquiv.symm_apply_eq]; exact h.symm
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField, RingHom.comp_apply]
  rw [show (RingEquiv.ofBijective R.doubleChart.ιb hb).symm.toRingHom (R.quotientPrimeMap x) = b from this]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField_mem {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) (hb : Function.Bijective R.doubleChart.ιb)
    (x : χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb x ∈ R.doubleChart.Rb :=
  ((RingEquiv.ofBijective R.doubleChart.ιb hb).symm.toRingHom (R.quotientPrimeMap x)).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.exists_tiltRingToField_eq {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) (hb : Function.Bijective R.doubleChart.ιb)
    (b : R.doubleChart.Rb) : ∃ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb x = b := by
  obtain ⟨x, hx⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.quotientModPChartEquiv_bijective R).2 (R.doubleChart.ιb b)
  exact ⟨x, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField_eq_of R hb x b hx.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField_injective {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) (hb : Function.Bijective R.doubleChart.ιb) :
    Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb) := by
  intro x y h
  apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.quotientModPChartEquiv_bijective R).1
  have h' : (RingEquiv.ofBijective R.doubleChart.ιb hb).symm (R.quotientPrimeMap x) = (RingEquiv.ofBijective R.doubleChart.ιb hb).symm (R.quotientPrimeMap y) :=
    Subtype.ext h
  exact (RingEquiv.ofBijective R.doubleChart.ιb hb).symm.injective h'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.primeField_ringHom_ext {T : Type u} [Semiring T] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p →+* T) : f = g := by
  ext c
  let e : ULift.{u} (ZMod p) ≃+* ZMod p := ULift.ringEquiv
  have h := RingHom.ext_zmod (f.comp e.symm.toRingHom) (g.comp e.symm.toRingHom)
  have := congrArg (fun F => F (e c)) h
  simpa using this

section
variable (Rc : CommRingCat.{u}) [IsDomain Rc] {K : Type u} [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) K]
  (β : Rc →+* K) (hβ : Function.Injective β)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.specFunctionFieldToField : (Spec Rc).functionField →+* K := IsFractionRing.lift (A := Rc) hβ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.specFunctionFieldToField_germ (x : Rc) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.specFunctionFieldToField Rc β hβ (((Spec Rc).presheaf.germ ⊤ (genericPoint (Spec Rc)) trivial).hom
      ((Scheme.ΓSpecIso Rc).inv.hom x)) = β x := by
  have e : ((Spec Rc).presheaf.germ ⊤ (genericPoint (Spec Rc)) trivial).hom ((Scheme.ΓSpecIso Rc).inv.hom x) =
      algebraMap Rc (Spec Rc).functionField x := rfl
  rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.specFunctionFieldToField, IsFractionRing.lift_algebraMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.specFunctionFieldToField_surjective (hs : ∀ z : K, ∃ x y, z = β x / β y) : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.specFunctionFieldToField Rc β hβ) := by
  intro z
  obtain ⟨x, y, rfl⟩ := hs z
  refine ⟨algebraMap Rc (Spec Rc).functionField x / algebraMap Rc (Spec Rc).functionField y, ?_⟩
  rw [map_div₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.specFunctionFieldToField, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.specModelOverPrimeField (hs : ∀ z : K, ∃ x y, z = β x / β y) (s : Spec Rc ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (Spec Rc) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) K where
  s := s
  ft := inferInstance
  qc := inferInstance
  sep := inferInstance
  φ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.specFunctionFieldToField Rc β hβ
  bij := ⟨RingHom.injective _, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.specFunctionFieldToField_surjective Rc β hβ hs⟩
  kcomp := by
    intro c
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.primeField_ringHom_ext ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.specFunctionFieldToField Rc β hβ).comp (((Spec Rc).presheaf.germ ⊤ (genericPoint (Spec Rc))
      trivial).hom.comp ((s).appTop.hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p))).inv.hom))) (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) K)
    exact congrArg (fun F => F c) this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.specModelOverPrimeField_apply_germ (hs : ∀ z : K, ∃ x y, z = β x / β y) (s : Spec Rc ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] (x : Rc) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.specModelOverPrimeField Rc β hβ hs s).φ (((Spec Rc).presheaf.germ ⊤ (genericPoint (Spec Rc)) trivial).hom
      ((Scheme.ΓSpecIso Rc).inv.hom x)) = β x :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.specFunctionFieldToField_germ Rc β hβ x

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.ModelsOverPrimeField
