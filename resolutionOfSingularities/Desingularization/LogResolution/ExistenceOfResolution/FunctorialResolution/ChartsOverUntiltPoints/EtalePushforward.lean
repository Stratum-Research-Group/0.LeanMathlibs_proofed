import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.LiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleLifting
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.EtalePullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.EtalePushforward
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isSeparated_affine_to_window {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) {A : Type u} [CommRing A] (c : Spec (CommRingCat.of A) ⟶ X.V) :
    IsSeparated c := by
  have : IsSeparated X.str := X.crs.1
  exact IsSeparated.of_comp c X.str

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.quasiCompact_affine_to_window {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) {A : Type u} [CommRing A] (c : Spec (CommRingCat.of A) ⟶ X.V) :
    QuasiCompact c := by
  have : IsSeparated X.str := X.crs.1
  exact QuasiCompact.of_comp c X.str

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.pushAlongEtale {V W : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p) (g : W ⟶ V) (hg : Etale g) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p :=
  ⟨χ.n, χ.S, χ.C, χ.c ≫ g, by have := χ.et; infer_instance⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.pushAlongEtale_map {V W : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p) (g : W ⟶ V) (hg : Etale g) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.pushAlongEtale χ g hg).c = χ.c ≫ g := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isStrictWithColors_pushAlongEtale_iff {s : ℕ} {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {g : Y.V ⟶ X.V} (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X Y g) (he : Etale g)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.pushAlongEtale χ g he).IsStrictWithColours X L γ ↔ χ.IsStrictWithColours Y L γ := by
  obtain ⟨⟨-, hπ, hB⟩, hT, hr, -⟩ := hg
  have e1 : X.π.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.pushAlongEtale χ g he).c = Y.π.comap χ.c := by
    change X.π.comap (χ.c ≫ g) = _
    rw [Scheme.IdealSheafData.comap_comp, hπ]
  have e2 : X.Tm.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.pushAlongEtale χ g he).c = Y.Tm.comap χ.c := by
    change X.Tm.comap (χ.c ≫ g) = _
    rw [Scheme.IdealSheafData.comap_comp, hT]
  have e3 : ∀ n, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.pushAlongEtale χ g he).c ⁻¹' X.B n = χ.c ⁻¹' Y.B n := by
    intro n; rw [hB n]; rfl
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart.IsStrictWithColours
  rw [e1, e2, hr]
  simp only [e3]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isStrictWithColors_congr_map {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (c' : χ.Domain ⟶ X.V) (hc : c' = χ.c)
    (he : Etale c') (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) :
    (⟨χ.n, χ.S, χ.C, c', he⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p).IsStrictWithColours X L γ ↔ χ.IsStrictWithColours X L γ := by
  subst hc
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.isWindowDataHom_of_comp_smooth {s : ℕ} {X Y Y₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {g : Y.V ⟶ X.V} {g₁ : Y₁.V ⟶ X.V} (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X Y g)
    (hg₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X Y₁ g₁) (ψ : Y.V ⟶ Y₁.V) (hψ : ψ ≫ g₁ = g) (hs : Smooth ψ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom Y₁ Y ψ := by
  obtain ⟨⟨-, hπ, hB⟩, hT, hr, hstr⟩ := hg
  obtain ⟨⟨-, hπ₁, hB₁⟩, hT₁, hr₁, hstr₁⟩ := hg₁
  refine ⟨⟨hs, ?_, fun n => ?_⟩, ?_, hr.trans hr₁.symm, ?_⟩
  · rw [hπ, hπ₁, ← hψ, Scheme.IdealSheafData.comap_comp]
  · rw [hB n, hB₁ n, ← hψ]; rfl
  · rw [hT, hT₁, ← hψ, Scheme.IdealSheafData.comap_comp]
  · rw [← hstr, ← hstr₁, ← hψ, Category.assoc]

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.chart_untilt_point_move_etale (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) {V : Scheme.{u}} (π : V.IdealSheafData)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _))
    (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (χ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (h₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ₀.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ i, χ₀.C.coord i ^ χ₀.C.α i)} : Set _))
    (η₀ : (χ₀.S ⧸ Ideal.span {χ₀.C.equation p}) →+* (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))
    (hP : Spec.map (CommRingCat.ofHom η₀) ≫ χ₀.c = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j)) ≫ χ.c) :
    ∃ j₀ : χ₀.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₀ j₀ ∧ Ideal.span {j₀ (χ₀.C.equation p)} = Ideal.span {j (χ.C.equation p)} ∧
      ∀ s, Ideal.Quotient.mk (Ideal.span {j (χ.C.equation p)}) (j₀ s) = η₀ (Ideal.Quotient.mk _ s) := by
  obtain ⟨τ₀, hτ, hne, hlt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltNorm_monomial Vp χ j hj
  have hspan : Ideal.span {η₀ (Ideal.Quotient.mk _ (∏ i, χ₀.C.coord i ^ χ₀.C.α i))} =
      Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i))} := by
    have hc := congrArg (fun g => π.comap g) hP
    simp only [Scheme.IdealSheafData.comap_comp] at hc
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.comap_eq_specIdealSheaf_span π χ₀ h₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.comap_eq_specIdealSheaf_span π χ hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_singleton] at hc
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective hc
  have hn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp _ (η₀ (Ideal.Quotient.mk _ (∏ i, χ₀.C.coord i ^ χ₀.C.α i))) = Vp.v (∏ i, τ₀ i ^ χ.C.α i) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_eq_of_span_eq Vp _ hspan, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, hτ]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (η₀ (Ideal.Quotient.mk _ (∏ i, χ₀.C.coord i ^ χ₀.C.α i)))
  have hna : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) a = Vp.v (∏ i, τ₀ i ^ χ.C.α i) := by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, ha, hn]
  have hpos : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) a := by
    rw [hna]
    exact pos_iff_ne_zero.2 fun h0 => hne (Vp.eq_zero _ h0)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_chart_point_lift p V χ₀ O Vp hAC hSF (j (χ.C.equation p)) hj.2 η₀ ⟨a, ha, hpos, hna ▸ hlt⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.EtalePushforward
