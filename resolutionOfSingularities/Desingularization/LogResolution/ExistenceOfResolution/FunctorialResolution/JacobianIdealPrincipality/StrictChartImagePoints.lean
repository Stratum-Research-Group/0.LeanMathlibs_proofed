import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.AdaptedStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.AffineNormRealization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.ImagePointsOnCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PointHomPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.StrictChartImagePoints
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.exists_strict_chart_image_point_of_norm_pos_lt_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {W : Scheme.{u}}
    (ρ : W ⟶ E.EE) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p) (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (h0 : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j (χ.C.equation p)) ((Scheme.ΓSpecIso (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))).hom
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ≫ ρ).appTop E.boundaryFunction)))
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j (χ.C.equation p)) ((Scheme.ΓSpecIso (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))).hom
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ≫ ρ).appTop E.boundaryFunction)) < 1) :
    ∃ (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p) (j₁ : χ₁.S →+* WittVector p O), χ₁.IsStrictForRootedSetup E ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ j χ₁ j₁ := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hj.2
  set R := WittVector p O ⧸ Ideal.span {j (χ.C.equation p)} with hR
  set f := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ≫ ρ with hf
  set b := (Scheme.ΓSpecIso (CommRingCat.of R)).hom (f.appTop E.boundaryFunction) with hb
  set bT := (Scheme.ΓSpecIso (CommRingCat.of R)).hom (f.appTop E.T') with hbT
  set bw := (Scheme.ΓSpecIso (CommRingCat.of R)).hom (f.appTop E.w) with hbw
  have hbe : b = bT ^ E.r0 * bw := by
    rw [hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, map_mul, map_pow, map_mul, map_pow]
  have hbwu : IsUnit bw := (E.w_unit.map _).map _
  have hbnu : ¬ IsUnit b := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_iff_quotientNorm_eq_one Vp _ hj.2]
    exact ne_of_lt h1
  have hbTm : bT ∈ maximalIdeal R := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply hbnu
    rw [hbe]
    exact (hu.pow _).mul hbwu
  set x := IsLocalRing.closedPoint R with hx
  have hsp : ∀ y, y ⤳ x := fun y => IsLocalRing.specializes_closedPoint y
  have hz : ρ.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base x) ∈ E.EE.zeroLocus (U := ⊤) {E.T'} := by
    rw [Scheme.mem_zeroLocus_iff]
    intro g hg hmem
    rw [Set.mem_singleton_iff] at hg
    subst hg
    have h2 : x ∈ f ⁻¹ᵁ E.EE.basicOpen E.T' := hmem
    rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine'] at h2
    exact h2 hbTm
  obtain ⟨χ₀, hoi, hzr, hst, hspanT, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_strict_chart_through_zero_of_boundary E _ hz
  have := hoi
  have hrange : Set.range f.base ⊆ Set.range χ₀.c.base := by
    rintro _ ⟨y, rfl⟩
    exact ((hsp y).map f.base.hom.continuous).mem_open (IsOpenImmersion.isOpen_range χ₀.c) hzr
  set l := IsOpenImmersion.lift χ₀.c f hrange with hl
  have hfac : l ≫ χ₀.c = f := IsOpenImmersion.lift_fac _ _ _
  set η₀ := (Spec.preimage l).hom with hη₀
  have hSη : Spec.map (CommRingCat.ofHom η₀) = l := by
    rw [hη₀, CommRingCat.ofHom_hom, Spec.map_preimage]
  have hP : Spec.map (CommRingCat.ofHom η₀) ≫ χ₀.c = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j)) ≫ χ.c ≫ ρ := by
    rw [hSη, hfac]
    rfl
  have hnat : η₀ ((Scheme.ΓSpecIso (CommRingCat.of (χ₀.S ⧸ Ideal.span {χ₀.C.equation p}))).hom (χ₀.c.appTop E.boundaryFunction)) = b := by
    have key := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom η₀)) (χ₀.c.appTop E.boundaryFunction)
    have hf' : f = Spec.map (CommRingCat.ofHom η₀) ≫ χ₀.c := by rw [hSη, hfac]
    rw [hb, hf', Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact key.symm
  have hspan : Ideal.span {η₀ (Ideal.Quotient.mk _ (∏ i, χ₀.C.coord i ^ χ₀.C.α i))} = Ideal.span {b} := by
    have h := congrArg (Ideal.map η₀) hspanT
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, hnat] at h
    exact h
  have hn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp _ (η₀ (Ideal.Quotient.mk _ (∏ i, χ₀.C.coord i ^ χ₀.C.α i))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp _ b := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_eq_of_span_eq Vp _ hspan
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (η₀ (Ideal.Quotient.mk _ (∏ i, χ₀.C.coord i ^ χ₀.C.α i)))
  have hna : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) a = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp _ b := by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, ha, hn]
  obtain ⟨j₀, hCh₀, hsp₀, hj₀⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_chart_point_lift p E.EE χ₀ O Vp hAC hSF (j (χ.C.equation p)) hj.2 η₀ ⟨a, ha, hna ▸ h0, hna ▸ h1⟩
  refine ⟨χ₀, j₀, hst, hCh₀, hsp₀.symm, ?_⟩
  have hring : (Ideal.quotEquivOfEq hsp₀.symm).toRingHom.comp η₀ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₀ j₀ := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [← hj₀ s, Ideal.quotEquivOfEq_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, ← hring, CommRingCat.ofHom_comp, Spec.map_comp]
  simp only [Category.assoc]
  rw [hP]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.natCast_mem_nonZeroDivisors_of_flat {V : Scheme.{u}} (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (hF : Flat s) (U : V.affineOpens) :
    ((p : ℕ) : Γ(V, U.1)) ∈ nonZeroDivisors Γ(V, U.1) := by
  have hQ := HasRingHomProperty.appLE (P := @Flat) s hF ⟨⊤, isAffineOpen_top _⟩ U (fun _ _ => trivial)
  let e : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p ≃+* Γ(Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).symm.commRingCatIsoToRingEquiv
  have h1 : (e : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* Γ(Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)), ⊤)).Flat := RingHom.Flat.of_bijective e.bijective
  have hp : ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ∈ nonZeroDivisors (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.map_mem_nonZeroDivisors_of_flat _ (RingHom.Flat.comp h1 hQ) hp
  rwa [map_natCast] at h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.exists_strict_chart_image_point_of_rank_one_valuation (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {s : ℕ}
    (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ E.EE)
    (hπ : X.π = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {E.boundaryFunction})).comap ρ)
    (U0 : X.V.affineOpens) (w : Valuation Γ(X.V, U0.1) NNReal) (hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsRankOnePoint U0 w)
    (hZ : ∀ a ∈ X.π.ideal U0, w a < 1) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U0.1) (hpt : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ j hU a = w a) :
    ∃ (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p) (j₁ : χ₁.S →+* WittVector p O), χ₁.IsStrictForRootedSetup E ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ j χ₁ j₁ := by
  set t : Γ(X.V, U0.1) := X.V.presheaf.map (homOfLE le_top).op (ρ.appTop E.boundaryFunction) with ht
  have hπt : X.π.ideal U0 = Ideal.span {t} := by
    rw [hπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_ideal_eq_map, Ideal.map_span, Set.image_singleton,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ideal_ofIdeal_global_span]
  have hw1 : w t < 1 := hZ t (by rw [hπt]; exact Ideal.mem_span_singleton_self t)
  have hpm : ((p : ℕ) : Γ(X.V, U0.1)) ∈ X.π.ideal U0 := X.crs.2.2.2.2.2.1 U0
  rw [hπt] at hpm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hpm
  have hpn : w ((p : ℕ) : Γ(X.V, U0.1)) ≠ 0 := by
    intro h0
    have hs : ((p : ℕ) : Γ(X.V, U0.1)) ∈ w.supp := (Valuation.mem_supp_iff _ _).2 h0
    exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hw.2) hs
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.natCast_mem_nonZeroDivisors_of_flat X.str X.crs.2.2.2.1 U0)
  have hw0 : w t ≠ 0 := by
    intro h0
    apply hpn
    rw [← hc, map_mul, h0, mul_zero]
  have hb : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j (χ.C.equation p)) ((Scheme.ΓSpecIso (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))).hom
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ≫ ρ).appTop E.boundaryFunction)) : NNReal) : ℝ) = w t := by
    rw [← hpt t]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm
    rw [ht, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.pointHom_restrict_top, Scheme.Hom.comp_appTop]
    rfl
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.exists_strict_chart_image_point_of_norm_pos_lt_one Vp hAC hSF E ρ χ j hj ?_ ?_
  · have : (0 : ℝ) < w t := by exact_mod_cast pos_iff_ne_zero.2 hw0
    rw [← hb] at this
    exact_mod_cast this
  · have : (w t : ℝ) < 1 := by exact_mod_cast hw1
    rw [← hb] at this
    exact_mod_cast this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.StrictChartImagePoints
