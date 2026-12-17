import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.AwayLocalizations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.DropChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

section

variable {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (T : Type u) [CommRing T] [Algebra χ.S T] [Algebra.Etale χ.S T]
  (K : Finset (Fin χ.n))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.unitFactor (e : Fin χ.n → ℕ) : T :=
  ∏ i, if i ∈ K then algebraMap χ.S T (χ.C.coord i) ^ e i else 1

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart χ.n T where
  xs := χ.C.xs \ K
  τ := (algebraMap χ.S T).comp χ.C.τ
  etale := RingHom.FormallyEtale.comp χ.C.etale (RingHom.formallyEtale_algebraMap.2 inferInstance)
  eft := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.essFiniteType_comp _ _ χ.C.eft (RingHom.essFiniteType_algebraMap.2 inferInstance)
  α := fun i => if i ∈ K then 0 else χ.C.α i
  α_pos := by
    intro i hi
    rw [Finset.mem_sdiff] at hi
    simp only [hi.2, if_false]
    exact χ.C.α_pos i hi.1
  α_zero := by
    intro i hi
    by_cases hK : i ∈ K
    · simp [hK]
    · simp only [hK, if_false]
      exact χ.C.α_zero i (fun h => hi (Finset.mem_sdiff.2 ⟨h, hK⟩))
  g := algebraMap χ.S T χ.C.g * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.unitFactor χ T K χ.C.α

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart_coordinate (i : Fin χ.n) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).coord i = algebraMap χ.S T (χ.C.coord i) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart_boundary : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).xs = χ.C.xs \ K := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart_exponent (i : Fin χ.n) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).α i = if i ∈ K then 0 else χ.C.α i := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.algebraMap_monomial_split (e : Fin χ.n → ℕ) :
    algebraMap χ.S T (∏ i, χ.C.coord i ^ e i) =
      (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).coord i ^ (if i ∈ K then 0 else e i)) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.unitFactor χ T K e := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.unitFactor, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart_coordinate]
  split_ifs <;> simp [map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart_definingElement : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).equation p = algebraMap χ.S T (χ.C.equation p) := by
  show (p : T) - (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).coord i ^ (if i ∈ K then 0 else χ.C.α i)) *
    (algebraMap χ.S T χ.C.g * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.unitFactor χ T K χ.C.α) = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, map_natCast, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.algebraMap_monomial_split χ T K χ.C.α]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.unitFactor_isUnit (hU : ∀ i ∈ K, IsUnit (algebraMap χ.S T (χ.C.coord i))) (e : Fin χ.n → ℕ) :
    IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.unitFactor χ T K e) := by
  refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun i _ => ?_)
  split_ifs with h
  · exact (hU i h).pow _
  · exact isUnit_one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart_span_definingElement : Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).equation p} = (Ideal.span {χ.C.equation p}).map (algebraMap χ.S T) := by
  rw [Ideal.map_span, Set.image_singleton, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart_definingElement]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (T ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).equation p}) :=
  Ideal.quotientMap _ (algebraMap χ.S T) (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart_span_definingElement]; exact Ideal.le_comap_map)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap_mk (x : χ.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ T K (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap χ.S T x) :=
  Ideal.quotientMap_mk

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap_etale : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ T K (p := p)).Etale :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etale_quotientMap_of_etale _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart_span_definingElement χ T K) _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropSemistableChart : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p where
  n := χ.n
  S := T
  instCommRingChartRing := inferInstance
  C := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K
  c := Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ T K)) ≫ χ.c
  et := by
    have : Etale (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ T K (p := p)))) :=
      HasRingHomProperty.Spec_iff.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap_etale χ T K)
    have := χ.et
    infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropSemistableChart_structureMap : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropSemistableChart χ T K).c = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ T K)) ≫ χ.c := rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.DropChart
