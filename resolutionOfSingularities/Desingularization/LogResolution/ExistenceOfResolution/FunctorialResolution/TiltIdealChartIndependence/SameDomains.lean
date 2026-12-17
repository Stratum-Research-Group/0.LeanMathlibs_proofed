import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.BoundednessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.LiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.RootExponentCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.SmallRootExponent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.BallPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrinciple
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomains
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isNowhereDense_iUnion_fin {X : Type*} [TopologicalSpace X] {s : ℕ} (B : Fin s → Set X)
    (h : ∀ m, IsClosed (B m) ∧ IsNowhereDense (B m)) : IsNowhereDense (⋃ m, B m) := by
  have key : ∀ F : Finset (Fin s), IsClosed (⋃ m ∈ F, B m) ∧ interior (⋃ m ∈ F, B m) = ∅ := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | insert a F ha ih =>
      rw [Finset.set_biUnion_insert]
      refine ⟨(h a).1.union ih.1, ?_⟩
      rw [interior_union_isClosed_of_interior_empty (h a).1 ih.2]
      exact (h a).1.isNowhereDense_iff.1 (h a).2
  have e : (⋃ m, B m) = ⋃ m ∈ (Finset.univ : Finset (Fin s)), B m := by simp
  rw [e, (key _).1.isNowhereDense_iff]
  exact (key _).2

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.sncInput_of_tilt_ideal (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.TiltColorsAreSnc.{u} p) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p)
    (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (h : χ.IsStrictWithColours X L γ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (J : X.V.IdealSheafData) (D : ℕ) (Jb : tb.Vb.X.IdealSheafData) (hJb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X J D χ L tb Jb) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput (tb.colour χ.C L) Jb := by
  obtain ⟨⟨hcl, hfin, hcomp, -⟩, hgood, -⟩ := hS s X χ L γ h tb
  exact ⟨⟨hcl, hfin, hcomp, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isNowhereDense_iUnion_fin _ hcl).mono hJb.2.1⟩, hgood, hJb.2.1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isMorphism_id {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X (𝟙 X.V) := by
  refine ⟨⟨inferInstance, (Scheme.IdealSheafData.comap_id X.π).symm, fun n => rfl⟩,
    (Scheme.IdealSheafData.comap_id X.Tm).symm, rfl, Category.id_comp _⟩

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.same_center_of_same_domain (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (r0 : ℕ) (hr : 1 ≤ r0)
    (γ : Fin χ.n → ℕ) (hα : ∀ i, χ.C.α i = r0 * γ i) (j j' : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (τ : χ.S →+* O) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j τ) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomain χ.C j j') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j' ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) := by
  obtain ⟨hsp, hcong⟩ := h
  have hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p)) := hj.2
  have hm : ∀ s, j' s - j s ∈ Ideal.span {j (χ.C.equation p)} := fun s => by
    have := (Ideal.neg_mem_iff _).2 (hcong s)
    rwa [neg_sub] at this
  refine ⟨?_, ?_⟩
  · intro s
    obtain ⟨a, w, ha, -, hξ⟩ := hD
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 (hm s)
    have h0 : WittVector.constantCoeff (j (χ.C.equation p)) = a := by
      rw [hξ, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero,
        WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    rw [← hc', map_mul, h0, map_mul]
    calc Vp.v (WittVector.constantCoeff c) * Vp.v a ≤ 1 * Vp.v a :=
          mul_le_mul_of_nonneg_right (Vp.le_one _) zero_le
      _ = Vp.v a := one_mul _
      _ < 1 := ha
  · have hd0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' = 0 := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
      refine le_antisymm (Finset.sup_le fun i _ => ?_) zero_le
      have hmem : j' (χ.C.coord i) - j (χ.C.coord i) ∈ Ideal.span {j' (χ.C.equation p)} := hsp ▸ hm _
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormKernel.untiltNorm_eq_zero_of_mem_span Vp hmem, zero_div]
    rw [hd0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.untiltNorm_radius_eq Vp χ.C r0 hr γ hα j τ hD hc]
    have hne : τ (∏ l, χ.C.coord l ^ γ l) ≠ 0 := by
      intro h0
      apply hc.1.1
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.monomialValue_eq_pow χ.C r0 γ hα τ, h0, zero_pow (by omega)]
    have : 0 < Vp.v (τ (∏ l, χ.C.coord l ^ γ l)) := pos_iff_ne_zero.2 (fun h => hne (Vp.eq_zero _ h))
    exact_mod_cast this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.chart_norm_eq_of_same_domain (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerNormsConstantOnBalls.{u} p) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.TiltColorsAreSnc.{u} p) {s : ℕ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s)
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J : X.V.IdealSheafData) (D : ℕ) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable X J)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (hstr : χ.IsStrictWithColours X L γ)
    (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) (hJb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X J D χ L tb Jb)
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hsf : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp)
    (j j' : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j') (hsd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomain χ.C j j')
    (τb τb' : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb))
    (hc' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb')) (i : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T tb.Vb (tb.colour χ.C L) Jb) i (tb.point τb) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T tb.Vb (tb.colour χ.C L) Jb) i (tb.point τb') := by
  have hr : 2 ≤ X.r0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.two_le_rootExponent s X χ L γ hstr O Vp j hj
  have hα : ∀ i, χ.C.α i = X.r0 * γ i := hstr.2.2.2.1
  have hγ : ∀ l ∈ χ.C.xs, 1 ≤ γ l := hstr.2.2.2.2.2.2.1
  have hL : ∀ m, L m ⊆ χ.C.xs := fun m => (hstr.2.2.2.2.2.2.2 m).1
  obtain ⟨hsc, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.same_center_of_same_domain Vp χ X.r0 (by omega) γ hα j j' hj _ hc hsd
  obtain ⟨hsb, hdb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.ball_descent Vp hac χ X.r0 hr γ hα j j' hj hj' _ _ hc hc' hsc hd
  rw [map_prod (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)] at hdb
  simp only [map_pow] at hdb
  have hball : ∀ (O₁ : Type u) [CommRing O₁] [CharP O₁ p] [PerfectRing O₁ p] (V₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₁),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₁ →
      ∀ σb σb' : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O₁,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V₁ χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V₁ χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb') → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb') →
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V₁ χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb') : ℝ) < V₁.v (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) (χ.C.coord l) ^ γ l) →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt V₁ (tb.point σb) Jb = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt V₁ (tb.point σb') Jb := by
    intro O₁ _ _ _ V₁ hac₁ hsf₁ σb σb' ht ht' hsb₁ hd₁
    obtain ⟨k, hk, hkc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_chartUntiltPoint_of_isTiltPoint V₁ χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) ht
    obtain ⟨k', hk', hkc'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_chartUntiltPoint_of_isTiltPoint V₁ χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb') ht'
    have hd₂ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V₁ χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb') : ℝ) < V₁.v ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) (∏ l, χ.C.coord l ^ γ l)) := by
      simpa only [map_prod, map_pow] using hd₁
    obtain ⟨hsc₁, hdv₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.ball_ascent V₁ hac₁ χ X.r0 hr γ hα k k' hk hk' _ _ hkc hkc' hsb₁ hd₂
    rw [hJb.2.2 O₁ V₁ hac₁ hsf₁ k σb hk hkc, hJb.2.2 O₁ V₁ hac₁ hsf₁ k' σb' hk' hkc',
      hJ.2.2 O₁ V₁ hac₁ hsf₁ χ L γ hstr k k' hk hk' hsc₁ hdv₁]
  exact hB s T hT χ.n χ.S χ.C hstr.1 γ hγ tb L hL Jb (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.sncInput_of_tilt_ideal hS X χ L γ hstr tb J D Jb hJb) hJb.1
    hJb.2.1 hball O Vp hac hsf τb τb' hc.1 hc'.1 hsb hdb i

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomains
