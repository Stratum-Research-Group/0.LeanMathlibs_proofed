import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.ModelAgreement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.NormalizedBlowupPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.IdealPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupUniqueDomination
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.QuotientChartRings
open AlgebraicGeometry CategoryTheory
open scoped Pointwise

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.spanIn_image_ideal_span {T R : Subalgebra k K} (h : T ≤ R) (S : Set T) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R ((↑) '' (Ideal.span S : Set T)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R ((↑) '' S) := by
  apply Set.Subset.antisymm
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.spanIn_le
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ Submodule.span T S at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [Subalgebra.coe_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [smul_eq_mul, Subalgebra.coe_mul]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.mul_mem_spanIn (h c.2) hx
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.spanIn_le (fun y hy => Submodule.subset_span
      (Set.image_mono (Submodule.subset_span (R := T)) hy))

end

section
variable {p : ℕ} [Fact p.Prime] {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientChartRingEquiv : χ.S ⧸ Ideal.span {χ.C.equation p} ≃+* R.doubleChart.S ⧸ Ideal.span {R.doubleChart.C.equation p} :=
  Ideal.quotientEquiv _ _ R.ringEquiv (by
    rw [Ideal.map_span, Set.image_singleton]
    show _ = Ideal.span {R.ringEquiv (χ.C.equation p)}
    rw [R.equiv_map_boundary])

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing (hb : Function.Bijective R.doubleChart.ι) : χ.S ⧸ Ideal.span {χ.C.equation p} ≃+* R.doubleChart.R :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientChartRingEquiv R).trans (RingEquiv.ofBijective R.doubleChart.ι hb).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.inclusion_quotientEquivChartRing (hb : Function.Bijective R.doubleChart.ι) (a : χ.S ⧸ Ideal.span {χ.C.equation p}) :
    R.doubleChart.ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb a) = R.quotientBoundaryMap a := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  have : R.doubleChart.ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb (Ideal.Quotient.mk _ x)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientChartRingEquiv R (Ideal.Quotient.mk _ x) :=
    (RingEquiv.ofBijective R.doubleChart.ι hb).apply_symm_apply _
  rw [this, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientChartEquiv_mk]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing_eq (hb : Function.Bijective R.doubleChart.ι) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb : χ.S ⧸ Ideal.span {χ.C.equation p} →+* R.doubleChart.R)) =
      (RingEquiv.ofBijective R.doubleChart.ι hb).symm.toRingHom.comp R.quotientBoundaryMap := by
  refine RingHom.ext fun a => ?_
  apply (RingEquiv.ofBijective R.doubleChart.ι hb).injective
  show R.doubleChart.ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb a) = R.doubleChart.ι ((RingEquiv.ofBijective R.doubleChart.ι hb).symm (R.quotientBoundaryMap a))
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.inclusion_quotientEquivChartRing]
  exact ((RingEquiv.ofBijective R.doubleChart.ι hb).apply_symm_apply _).symm

end

section
variable {p : ℕ} [Fact p.Prime] {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.spanIn_generators_eq_pow (hb : Function.Bijective R.doubleChart.ι) (eW : ℕ) (tf : R.genericGenerators → R.doubleChart.R)
    (htf : ∀ f, ((tf f : R.doubleChart.R) : R.GenericField) = f) (S : Set (χ.S ⧸ Ideal.span {χ.C.equation p}))
    (hI : Ideal.span (Set.range fun f => R.doubleChart.ι (tf f)) = Ideal.map R.quotientBoundaryMap (Ideal.span S ^ eW))
    (R' : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField) (hR' : R.doubleChart.R ≤ R') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (R.genericGenerators : Set R.GenericField) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (((↑) '' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb '' S) : Set R.GenericField) ^ eW) := by
  set e := RingEquiv.ofBijective R.doubleChart.ι hb
  have h1 : Ideal.span (Set.range tf) = (Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb '' S)) ^ eW := by
    have := congrArg (Ideal.map e.symm.toRingHom) hI
    rw [Ideal.map_span, Ideal.map_map, Ideal.map_pow, Ideal.map_span] at this
    have h2 : (e.symm.toRingHom.comp R.quotientBoundaryMap : _ →+* _) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb : _ →+* _) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing_eq R hb).symm
    rw [h2] at this
    refine Eq.trans ?_ (this.trans rfl)
    congr 1
    ext y
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨_, ⟨f, rfl⟩, e.symm_apply_apply (tf f)⟩
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
      exact ⟨f, (e.symm_apply_apply (tf f)).symm⟩
  have hT : (R.genericGenerators : Set R.GenericField) = (↑) '' Set.range tf := by
    ext x
    constructor
    · intro hx; exact ⟨tf ⟨x, hx⟩, ⟨_, rfl⟩, htf _⟩
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩; rw [htf]; exact f.2
  have h4 : (Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb '' S)) ^ eW = Ideal.span ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb '' S) ^ eW) :=
    Submodule.span_pow _ _
  have h5 : ((↑) '' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb '' S) ^ eW) : Set R.GenericField) = ((↑) '' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb '' S) : Set R.GenericField) ^ eW :=
    Set.image_pow R.doubleChart.R.val _ _
  rw [hT, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.spanIn_image_ideal_span hR', h1, h4, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.spanIn_image_ideal_span hR', h5]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.QuotientChartRings
