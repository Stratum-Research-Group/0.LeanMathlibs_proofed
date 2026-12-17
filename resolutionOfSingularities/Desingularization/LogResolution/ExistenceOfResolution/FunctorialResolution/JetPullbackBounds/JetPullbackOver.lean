import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.FunctionNormsOfLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.JetInvariantPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.PullbackOverCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.LinearPartIdentities
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.PullbackDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.PullbackDecrease
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.ThetaPullbackBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ChartsOverCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.UntiltNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.PowerSeriesAdicLimit
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormEstimates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.JetPullbackOver
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.decomposition_in_ball (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p)))
    (I : V.IdealSheafData) (T : Γ(V, ⊤)) (N : ℕ) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow Vp χ j I T N) {Tl : χ.S} (hTl : χ.IsLiftOfSection T Tl)
    (J₀ : Ideal (χ.S ⧸ Ideal.span {χ.C.equation p})) (hspec : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c) = (J₀ : Set _)) (y : χ.S)
    (hy : Ideal.Quotient.mk _ y ∈ J₀) :
    ∃ r s : WittVector p O, j y = j Tl ^ (N - 1) * r + s * j (χ.C.equation p) := by
  obtain ⟨-, -, -, -, -, -, -, hdiv, -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j y) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j I :=
    le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.bddAbove_untiltNorms Vp χ j hd I) ⟨y, by rw [hspec]; exact hy, rfl⟩
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j y) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl ^ (N - 1)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_pow (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hd, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.functionNorm_eq_untiltNorm_of_lift Vp χ j T hTl]
    exact_mod_cast h1.trans hU
  obtain ⟨z, hz⟩ := hdiv _ _ h2
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hz
  exact ⟨z, s, by rw [hs]; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.decomposition_on_fibre (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p)))
    (I : V.IdealSheafData) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt Vp χ j I)
    (J₀ : Ideal (χ.S ⧸ Ideal.span {χ.C.equation p})) (hspec : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c) = (J₀ : Set _)) (y : χ.S)
    (hy : Ideal.Quotient.mk _ y ∈ J₀) : ∃ s : WittVector p O, j y = s * j (χ.C.equation p) := by
  have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j y) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j I :=
    le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.bddAbove_untiltNorms Vp χ j hd I) ⟨y, by rw [hspec]; exact hy, rfl⟩
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j y) = 0 := by
    have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j y) : ℝ) ≤ 0 := by rw [hF] at h1; exact h1
    exact le_antisymm (by exact_mod_cast this) zero_le
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_eq_zero_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hd _).mp h2)
  exact ⟨s, hs.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.untiltNorm_le_max_of_sub_mem (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ c x x' : WittVector p O)
    (h : x - x' ∈ Ideal.span ({c, ξ} : Set (WittVector p O))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x') (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ c) := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h
  have e : x - (x' + a * c) ∈ Ideal.span {ξ} := by
    rw [Ideal.mem_span_singleton']; exact ⟨b, by linear_combination hab⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_mod Vp ξ e]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_add_le Vp ξ _ _).trans (max_le_max le_rfl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le Vp ξ _ _))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.pullback_bound_right (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {E E₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {f : E₁.EE ⟶ E.EE} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom f)
    {χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E₁.EE p} {j₁ : χ₁.S →+* WittVector p O} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p} {j : χ.S →+* WittVector p O}
    (hp₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁) (hp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMonomialOnChart χ j E.boundaryFunction) (hov : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ChartLiesOver f χ₁ j₁ χ j) (N m : ℕ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow Vp χ j E.I E.boundaryFunction N →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ₁ j₁ E₁.I E₁.boundaryFunction N m ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j E.I E.boundaryFunction N m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ (N - 1)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm Vp χ₁ j₁ E₁.I E₁.boundaryFunction N m ≤
        max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm Vp χ j E.I E.boundaryFunction N m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ (N - 1) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ (N - 1))) ∧
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt Vp χ j E.I → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm Vp χ₁ j₁ E₁.I E₁.boundaryFunction m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm Vp χ j E.I E.boundaryFunction m) := by
  have hI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.isImage_of_chartLiesOver hov
  obtain ⟨φ, ι, hle, ht, hxs, hFF, hj, hsq⟩ := hov
  have hjs : ∀ s, j₁ (φ s) = j s := fun s => by rw [← hj]; rfl
  have hξ : j₁ (χ₁.C.equation p) = j (χ.C.equation p) := by rw [← hFF, hjs]
  obtain ⟨J₀, hspec, hspec₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.ideal_pullback f χ₁ χ φ hle hsq E.I
  obtain ⟨Tl, hTl, hF⟩ := ha
  obtain ⟨Jg, hG⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUniquePowerSeriesExtension (p := p) (O := O) χ.n χ.S χ.C j).1
  have hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p)) := hp.2
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  have hfnT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.functionNorm_eq_untiltNorm_of_lift Vp χ j _ hTl
  have hPow : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl ^ (N - 1)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ (N - 1) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_pow hN hD, hfnT]
  have hUex : ∀ Tl₁ : χ₁.S, χ₁.IsLiftOfSection E₁.boundaryFunction Tl₁ →
      (∃ k ∈ χ₁.C.xs, ∃ (r : ℕ) (v : χ₁.S), IsUnit v ∧ Tl₁ = χ₁.C.coord k ^ r * v) →
        ∃ U : WittVector p O, j₁ Tl₁ = j Tl * U := by
    intro Tl₁ h1 h2
    obtain ⟨U, -, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.lift_relation Vp hf hI hp₁ hp hξ hTl hF h1 h2
    exact ⟨U, he⟩
  have hmem : ∀ g₁ : Fin (m + 1) → χ₁.S, (∀ a, Ideal.Quotient.mk _ (g₁ a) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (E₁.I.comap χ₁.c)) →
      ∀ a, Ideal.Quotient.mk _ (g₁ a) ∈ J₀.map (Ideal.quotientMap _ φ hle) := by
    intro g₁ h a
    have := h a
    rw [hf.2.2.2, hspec₁] at this
    exact this
  refine ⟨fun hU => ⟨?_, ?_⟩, fun hFF' => ?_⟩
  · apply csSup_le'
    rintro _ ⟨Jg₁, Tl₁, g₁, rr₁, ss₁, f₁, hd₁, hf₁, rfl⟩
    obtain ⟨U, hU₁⟩ := hUex Tl₁ hd₁.2.1 hd₁.2.2.1
    have hTU : j₁ Tl₁ ^ (N - 1) = j Tl ^ (N - 1) * U ^ (N - 1) := by rw [hU₁, mul_pow]
    obtain ⟨K, B, g, r, s, Em, Fm, hmK, hdK, -, -, hrow⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.pullback_decomposition χ.C χ₁.C φ ι ht hxs hFF hle j j₁ hj Jg Jg₁ hG
      hd₁.1 J₀ (j Tl) (j₁ Tl₁) (U ^ (N - 1)) hTU False g₁ rr₁ ss₁ (hmem g₁ hd₁.2.2.2.1) hd₁.2.2.2.2
      (fun h => h.elim) (fun y hy => by
        obtain ⟨r, s, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.decomposition_in_ball Vp χ j hD E.I E.boundaryFunction N hU hTl J₀ hspec y hy
        exact ⟨r, s, h, fun h => h.elim⟩)
    have hcong : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₁.C Jg₁ g₁ ss₁).submatrix id f₁).det - ((B * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily χ.C Jg g s : Matrix (Fin K) (Fin χ.n) (WittVector p O)) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι : Matrix (Fin χ.n) (Fin χ₁.n) (WittVector p O)) : Matrix (Fin K) (Fin χ₁.n) (WittVector p O))).submatrix id f₁).det ∈
        Ideal.span ({j Tl ^ (N - 1), j (χ.C.equation p)} : Set (WittVector p O)) := by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.det_sub_mem_of_entries
      intro a k
      simp only [Matrix.submatrix_apply, id]
      rw [hrow a (f₁ k), add_assoc, add_sub_cancel_left]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    rw [hξ]
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.untiltNorm_le_max_of_sub_mem Vp _ _ _ _ hcong).trans (max_le_max ?_ (le_of_eq hPow))
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.minor_le_of_pullback Vp _ χ.C Jg ι B g s (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j E.I E.boundaryFunction N m) (fun σ g' hg' => le_csSup
      ⟨1, by rintro _ ⟨_, _, _, _, _, _, -, -, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_le_one Vp hD _⟩
      ⟨Jg, Tl, g ∘ σ, r ∘ σ, s ∘ σ, g', ⟨hG, hTl, hF, fun a => by rw [hspec]; exact hmK _, fun a => hdK _⟩, hg', rfl⟩) f₁
  · apply csSup_le'
    rintro _ ⟨Jg₁, Tl₁, g₁, rr₁, ss₁, f₁, hd₁, hf₁, rfl⟩
    obtain ⟨U, hU₁⟩ := hUex Tl₁ hd₁.2.1 hd₁.2.2.1
    have hTU : j₁ Tl₁ ^ (N - 1) = j Tl ^ (N - 1) * U ^ (N - 1) := by rw [hU₁, mul_pow]
    obtain ⟨K, B, g, r, s, Em, Fm, hmK, hdK, -, hcol, hrow⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.pullback_decomposition χ.C χ₁.C φ ι ht hxs hFF hle j j₁ hj Jg Jg₁ hG
      hd₁.1 J₀ (j Tl) (j₁ Tl₁) (U ^ (N - 1)) hTU False g₁ rr₁ ss₁ (hmem g₁ hd₁.2.2.2.1) hd₁.2.2.2.2
      (fun h => h.elim) (fun y hy => by
        obtain ⟨r, s, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.decomposition_in_ball Vp χ j hD E.I E.boundaryFunction N hU hTl J₀ hspec y hy
        exact ⟨r, s, h, fun h => h.elim⟩)
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₁ (χ₁.C.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => j₁ Tl₁ ^ (N - 1) * rr₁ a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₁.C Jg₁ g₁ ss₁) f₁).det ≤
      max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm Vp χ j E.I E.boundaryFunction N m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ (N - 1) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ (N - 1))
    have e1 : (fun a => j₁ Tl₁ ^ (N - 1) * rr₁ a) = fun a => j Tl ^ (N - 1) * ∑ k, B a k * r k := funext hcol
    rw [e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix_smul_det, hξ]
    have hcong : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => ∑ k, B a k * r k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₁.C Jg₁ g₁ ss₁) f₁).det -
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => ∑ k, B a k * r k) (B * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily χ.C Jg g s : Matrix (Fin K) (Fin χ.n) (WittVector p O)) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι : Matrix (Fin χ.n) (Fin χ₁.n) (WittVector p O)) : Matrix (Fin K) (Fin χ₁.n) (WittVector p O))) f₁).det ∈ Ideal.span ({j Tl ^ (N - 1), j (χ.C.equation p)} : Set (WittVector p O)) := by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.det_sub_mem_of_entries
      intro a col
      refine Fin.cases ?_ (fun k' => ?_) col
      · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix]
      · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, Matrix.of_apply, Fin.cases_succ]
        rw [hrow a (f₁ k'), add_assoc, add_sub_cancel_left]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    obtain ⟨a₀, b₀, hab⟩ := Ideal.mem_span_pair.mp hcong
    have hcong' : j Tl ^ (N - 1) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => ∑ k, B a k * r k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₁.C Jg₁ g₁ ss₁) f₁).det -
        j Tl ^ (N - 1) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => ∑ k, B a k * r k) (B * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily χ.C Jg g s : Matrix (Fin K) (Fin χ.n) (WittVector p O)) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι : Matrix (Fin χ.n) (Fin χ₁.n) (WittVector p O)) : Matrix (Fin K) (Fin χ₁.n) (WittVector p O))) f₁).det ∈
        Ideal.span ({j Tl ^ (N - 1) * j Tl ^ (N - 1), j (χ.C.equation p)} : Set (WittVector p O)) :=
      Ideal.mem_span_pair.mpr ⟨a₀, j Tl ^ (N - 1) * b₀, by linear_combination (j Tl ^ (N - 1)) * hab⟩
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.untiltNorm_le_max_of_sub_mem Vp _ _ _ _ hcong').trans (max_le_max ?_ ?_)
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.theta_le_of_pullback Vp _ χ.C Jg ι B g r s (j Tl ^ (N - 1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm Vp χ j E.I E.boundaryFunction N m) (fun σ g' hg' => le_csSup
        ⟨1, by rintro _ ⟨_, _, _, _, _, _, -, -, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_le_one Vp hD _⟩
        ⟨Jg, Tl, g ∘ σ, r ∘ σ, s ∘ σ, g', ⟨hG, hTl, hF, fun a => by rw [hspec]; exact hmK _, fun a => hdK _⟩, hg',
          rfl⟩) f₁ hf₁.injective
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_mul hN hD, hPow]
  · apply csSup_le'
    rintro _ ⟨Jg₁, Tl₁, g₁, ss₁, f₁, hd₁, hf₁, rfl⟩
    have hTU : j₁ Tl₁ ^ (1 - 1) = j Tl ^ (1 - 1) * 1 := by simp
    obtain ⟨K, B, g, r, s, Em, Fm, hmK, hdK, hZ, -, hrow⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.pullback_decomposition χ.C χ₁.C φ ι ht hxs hFF hle j j₁ hj Jg Jg₁ hG
      hd₁.1 J₀ (j Tl) (j₁ Tl₁) 1 hTU True g₁ 0 ss₁ (hmem g₁ hd₁.2.2.2.1) hd₁.2.2.2.2
      (fun _ => rfl) (fun y hy => by
        obtain ⟨s, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.decomposition_on_fibre Vp χ j hD E.I hFF' J₀ hspec y hy
        exact ⟨0, s, by rw [h]; ring, fun _ => rfl⟩)
    obtain ⟨hr0, hE0⟩ := hZ trivial
    have hcong : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₁.C Jg₁ g₁ ss₁).submatrix id f₁).det - ((B * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily χ.C Jg g s : Matrix (Fin K) (Fin χ.n) (WittVector p O)) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι : Matrix (Fin χ.n) (Fin χ₁.n) (WittVector p O)) : Matrix (Fin K) (Fin χ₁.n) (WittVector p O))).submatrix id f₁).det ∈
        Ideal.span {j (χ.C.equation p)} := by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.det_sub_mem_of_entries
      intro a k
      simp only [Matrix.submatrix_apply, id]
      rw [hrow a (f₁ k), hE0, add_assoc, add_sub_cancel_left]
      simp only [Matrix.zero_apply, mul_zero, zero_add]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    rw [hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_mod Vp _ hcong]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.minor_le_of_pullback Vp _ χ.C Jg ι B g s (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm Vp χ j E.I E.boundaryFunction m) (fun σ g' hg' => le_csSup
      ⟨1, by rintro _ ⟨_, _, _, _, _, -, -, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_le_one Vp hD _⟩
      ⟨Jg, Tl, g ∘ σ, s ∘ σ, g', ⟨hG, hTl, hF, fun a => by rw [hspec]; exact hmK _, fun a => by
        have h := hdK (σ a); rw [hr0] at h; simpa using h⟩, hg', rfl⟩) f₁

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetPullback_over_eq {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsAgreeOverCharts.{u} p := by
  intro E E₁ f hf _ _ N h hN O _ _ _ Vp χ₁ j₁ χ j _ _ hp₁ hp ha₁ ha hov
  have hI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.isImage_of_chartLiesOver hov
  have hfn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ₁ j₁ E₁.boundaryFunction = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.functionNorm_boundary_eq_of_isImage f hf Vp χ₁ j₁ χ j hI
  obtain ⟨a1, a2, a3⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.pullback_bound_left Vp hf hp₁ hp ha₁ hov N (E.c - 1)
  have hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ≤ 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.functionNorm_le_one Vp χ j hp.2 _
  have hpow : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ (N - 1) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ (h + 1) :=
    pow_le_pow_of_le_one zero_le hF1 (by omega)
  refine ⟨fun hU _ => ?_, fun hFF _ => ?_⟩
  · obtain ⟨b1, b2⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.pullback_bound_right Vp hf hp₁ hp ha hov N (E.c - 1)).1 hU
    have G1eq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ₁ j₁ E₁.I E₁.boundaryFunction N h (E.c - 1) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j E.I E.boundaryFunction N h (E.c - 1) := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant
      rw [hfn]
      apply le_antisymm
      · exact max_le (b1.trans (max_le_max le_rfl hpow)) (le_max_right _ _)
      · exact max_le_max a1 le_rfl
    refine ⟨G1eq, ?_⟩
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.secondJetInvariant
    rw [G1eq, hfn]
    apply le_antisymm
    · refine max_le (b2.trans (max_le (le_max_left _ _) ?_)) (le_max_right _ _)
      calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ (N - 1) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ (N - 1)
          ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ N * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ (h + 1) := by
            rw [← pow_add, ← pow_add]; exact pow_le_pow_of_le_one zero_le hF1 (by omega)
        _ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ N * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j E.I E.boundaryFunction N h (E.c - 1) :=
            mul_le_mul_right (le_max_right _ _) _
        _ ≤ _ := le_max_right _ _
    · exact max_le_max a2 le_rfl
  · exact le_antisymm ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.pullback_bound_right Vp hf hp₁ hp ha hov N (E.c - 1)).2 hFF) a3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetPullback_over {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsPullBackOverCharts.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetInvariants_pullBack_over_charts _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetPullback_over_eq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetPullback_of_chartIndependence_of_compatibleCharts {p : ℕ} [Fact p.Prime] (hCI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsChartIndependent.{u} p)
    (hEx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsCompatibleChartOver.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsRootedSetupPullback.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jet_invariants_pullback hCI hEx _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetPullback_over

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.JetPullbackOver
