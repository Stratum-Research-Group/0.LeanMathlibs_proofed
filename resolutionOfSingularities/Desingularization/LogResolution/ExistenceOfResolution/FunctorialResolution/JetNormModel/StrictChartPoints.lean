import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ClosedPointRange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.UntiltIdealNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.OffLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.EqualityOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleLifting
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.IntegralClosurePowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.StrictImages
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.StrictChartPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.exists_strictChart_point_of_morphism (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) {B : Scheme.{u}} (πB : B.IdealSheafData)
    (ρ : X.V ⟶ B) (hπ : X.π = πB.comap ρ) {ι' : Type} (BB : ι' → Set B)
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart B p) (j : χ.S →+* WittVector p O)
    (hχ : χ.IsStrict πB BB) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (σ : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) ⟶ X.V) (hσ : σ ≫ ρ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) :
    ∃ (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (Lc : Fin s → Finset (Fin χ'.n)) (γ : Fin χ'.n → ℕ) (j' : χ'.S →+* WittVector p O),
      χ'.IsStrictWithColours X Lc γ ∧ IsOpenImmersion χ'.c ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ' j' χ j ∧
      ∃ h : Ideal.span {j' (χ'.C.equation p)} = Ideal.span {j (χ.C.equation p)},
        Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j' = σ := by
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p)) := hj.2
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp (j (χ.C.equation p)) hξ
  obtain ⟨x0, hsp, hx0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ πB BB hχ j hj
  have hx0c : x0 = IsLocalRing.closedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp (j (χ.C.equation p))) :=
    ((hsp (IsLocalRing.closedPoint _)).antisymm (IsLocalRing.specializes_closedPoint x0)).eq.symm
  subst hx0c
  have hz : σ.base (IsLocalRing.closedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp (j (χ.C.equation p)))) ∈ (X.π.support : Set X.V) := by
    rw [hπ, Scheme.IdealSheafData.support_comap]
    rw [← hσ] at hx0
    exact hx0
  obtain ⟨χ', Lc, γ, hχ', hoi, hzr, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors p hSC s X ⊤ _ trivial hz
  obtain ⟨η, hη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.etale_maps_lift_untilt_points O Vp hAC hF (j (χ.C.equation p)) hξ X.V _ χ'.c χ'.et σ
    (IsLocalRing.closedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp (j (χ.C.equation p)))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.mem_maximalIdeal_iff Vp (j (χ.C.equation p)) hξ) hzr
  have hdom : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp (j (χ.C.equation p))) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp _ hξ).2.1
  have hgen : Ideal.span {η (Ideal.Quotient.mk _ (∏ i, χ'.C.coord i ^ χ'.C.α i))} =
      Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i))} := by
    obtain ⟨I', hI'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (X.π.comap χ'.c)
    have hI'e : Ideal.span {Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (∏ i, χ'.C.coord i ^ χ'.C.α i)} = I' := by
      have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf I'
      rw [← hI', hχ'.2.2.2.2.1] at h
      exact SetLike.coe_injective h
    obtain ⟨I, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (πB.comap χ.c)
    have hIe : Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} = I := by
      have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf I
      rw [← hI, hχ.1] at h
      exact SetLike.coe_injective h
    have h1 : X.π.comap σ = _root_.Desingularization.Blowup.specIdealSheaf (I'.map η) := by
      rw [← hη, Scheme.IdealSheafData.comap_comp, hI', _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap]
    have h2 : X.π.comap σ = _root_.Desingularization.Blowup.specIdealSheaf (I.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j)) := by
      rw [hπ, ← Scheme.IdealSheafData.comap_comp, hσ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, Scheme.IdealSheafData.comap_comp, hI,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap]
    have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective (h1.symm.trans h2)
    rw [← hI'e, ← hIe, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at h3
    exact h3
  obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton).mp hgen
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (η (Ideal.Quotient.mk _ (∏ i, χ'.C.coord i ^ χ'.C.α i)))
  obtain ⟨τ₀, hτ, hτ0, hτ1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltNorm_monomial Vp χ j hj
  have hna : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) a = Vp.v (∏ i, τ₀ i ^ χ.C.α i) := by
    have hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j (χ.C.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i))) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j (χ.C.equation p)) (η (Ideal.Quotient.mk _ (∏ i, χ'.C.coord i ^ χ'.C.α i))) := by
      rw [← hu, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.quotientNorm_mul Vp (j (χ.C.equation p)) hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_eq_one_of_isUnit Vp (j (χ.C.equation p)) hξ _ u.isUnit, mul_one]
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, ha, ← hq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, hτ]
  obtain ⟨j', hj', hspan, hcong⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_chart_point_lift p X.V χ' O Vp hAC hF (j (χ.C.equation p)) hξ η
    ⟨a, ha, by rw [hna]; exact_mod_cast pos_iff_ne_zero.mpr fun h => hτ0 (Vp.eq_zero _ h),
      by rw [hna]; exact_mod_cast hτ1⟩
  have hfac : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hspan).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j' = σ := by
    rw [← hη, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext1
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_)
    simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    rw [← hcong s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk]
    rfl
  refine ⟨χ', Lc, γ, j', hχ', hoi, hj', ⟨hspan, ?_⟩, hspan, hfac⟩
  rw [← Category.assoc, hfac, hσ]

section

variable {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {W : Scheme.{u}} (ρW : W ⟶ E.EE) (N : ℕ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.ideal_comap_eq_span_pow_pred (W0 : W.affineOpens) :
    ((E.paramPowIdeal N).comap ρW).ideal W0 = Ideal.span {(W.presheaf.map (homOfLE le_top).op (ρW.appTop E.boundaryFunction)) ^ (N - 1)} := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.paramPowIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_span_singleton_ideal, map_pow, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.pow_pred_mem_ideal_comap (W0 : W.affineOpens) :
    (W.presheaf.map (homOfLE le_top).op (ρW.appTop E.boundaryFunction)) ^ (N - 1) ∈ ((E.idealSupParamPow N).comap ρW).ideal W0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.idealSupParamPow, Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply]
  apply Ideal.mem_sup_right
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.paramPowIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.ideal_comap_eq_span_pow_pred]
  exact Ideal.subset_span rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.mem_eqOpen_of_mem_basicOpen (x : W) (W0 : W.affineOpens) (f a : Γ(W, W0.1))
    (hW0 : ((E.idealSupParamPow N).comap ρW).ideal W0 = Ideal.span {f})
    (ha : a * f = (W.presheaf.map (homOfLE le_top).op (ρW.appTop E.boundaryFunction)) ^ (N - 1))
    (hxa : x ∈ W.basicOpen a) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.equalizerOpen ((E.idealSupParamPow N).comap ρW) ((E.paramPowIdeal N).comap ρW) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.mem_equalizerOpen_iff]
  have hle : W.affineBasicOpen a ≤ W0 := W.affineBasicOpen_le a
  refine ⟨W.affineBasicOpen a, hxa, ?_⟩
  rw [← Scheme.IdealSheafData.map_ideal ((E.idealSupParamPow N).comap ρW) hle, hW0,
    ← Scheme.IdealSheafData.map_ideal ((E.paramPowIdeal N).comap ρW) hle, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.ideal_comap_eq_span_pow_pred, ← ha, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton, map_mul]
  have hu : IsUnit ((W.presheaf.map (homOfLE hle).op).hom a) := W.toRingedSpace.isUnit_res_basicOpen a
  exact (Ideal.span_singleton_mul_left_unit hu _).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.untiltPoint_mem_eqOpen_of_norm_eq {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρX : X.V ⟶ E.EE) (hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((E.idealSupParamPow N).comap ρX))
    (hπW : X.π = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {E.boundaryFunction})).comap ρX)
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ}
    (hχ : χ.IsStrictWithColours X L γ) (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j ((E.idealSupParamPow N).comap ρX) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j ((E.paramPowIdeal N).comap ρX))
    (z : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))) (hz : ∀ y, y ⤳ z) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.equalizerOpen ((E.idealSupParamPow N).comap ρX) ((E.paramPowIdeal N).comap ρX) := by
  obtain ⟨W0, f, hxW0, -, hW0⟩ := hEC ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z)
  have h : ∀ y, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base y ∈ W0.1 := fun y =>
    ((hz y).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).continuous).mem_open W0.1.isOpen hxW0
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hW0 ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.pow_pred_mem_ideal_comap ρX N W0)
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.mem_eqOpen_of_mem_basicOpen ρX N _ W0 f a hW0 ha (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltPoint_mem_basicOpen_of_isUnit W0 χ j h a ?_ z)
  have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltIdealNorm_eq_of_span Vp _ W0 χ j hj h f hW0
  have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltIdealNorm_eq_of_span Vp _ W0 χ j hj h _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.ideal_comap_eq_span_pow_pred ρX N W0)
  have e3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp W0 χ j h
      (X.V.presheaf.map (homOfLE le_top).op (ρX.appTop E.boundaryFunction)) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltIdealNorm_eq_of_span Vp _ W0 χ j hj h _ ?_
    rw [hπW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_span_singleton_ideal]
  have hpos := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltIdealNorm_boundary_pos Vp _ χ hχ j hj
  have key := e1.symm.trans (heq.trans e2)
  have hFpos : (0 : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j (χ.C.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom W0 χ j h f) := by
    have k2 := key
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm at k2 e3
    rw [k2, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.quotientNorm_pow Vp hj.2]
    push_cast
    rw [e3] at hpos
    exact pow_pos hpos _
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm at key
  rw [← ha, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.quotientNorm_mul Vp hj.2] at key
  push_cast at key
  have hA : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j (χ.C.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom W0 χ j h a) : ℝ) = 1 := by
    have := key
    field_simp at this
    nlinarith [this]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_of_quotientNorm_eq_one Vp _ hj.2 _ (by exact_mod_cast hA)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.StrictChartPoints
