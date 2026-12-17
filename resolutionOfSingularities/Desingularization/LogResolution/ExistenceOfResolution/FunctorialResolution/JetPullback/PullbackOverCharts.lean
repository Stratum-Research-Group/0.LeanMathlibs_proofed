import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.FunctionNormsOfLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ChartsOverCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormEstimates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.PullbackOverCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.isImage_of_chartLiesOver {V₁ V : Scheme.{u}} {f : V₁ ⟶ V} {χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V₁ p} {j₁ : χ₁.S →+* WittVector p O}
    {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} {j : χ.S →+* WittVector p O} (hov : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ChartLiesOver f χ₁ j₁ χ j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage f χ₁ j₁ χ j := by
  obtain ⟨φ, ι, hle, ht, hxs, hFF, hj, hsq⟩ := hov
  have hξ : j₁ (χ₁.C.equation p) = j (χ.C.equation p) := by rw [← hFF, ← hj]; rfl
  refine ⟨by rw [hξ], ?_⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint
  simp only [Category.assoc]
  rw [← hsq, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  ext s
  simp [← hj]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltNorm_congr_mod {V : Scheme.{u}} (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) {s s' : χ.S}
    (h : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) s = Ideal.Quotient.mk _ s') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s') := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_sub_mem_span
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨k, hk⟩ := h
  rw [Ideal.mem_span_singleton']
  exact ⟨j k, by rw [← map_sub, ← hk, map_mul]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.bddAbove_untiltNorms (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) (J : V.IdealSheafData) :
    BddAbove {r | ∃ s : χ.S, Ideal.Quotient.mk _ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap χ.c) ∧
      r = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : ℝ)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨s, -, rfl⟩
  exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_le_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hd _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltIdealNorm_nonneg (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (J : V.IdealSheafData) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J := by
  apply Real.sSup_nonneg
  rintro r ⟨s, -, rfl⟩
  exact NNReal.coe_nonneg _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltIdealNorm_comap_le (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V₁ V : Scheme.{u}} {f : V₁ ⟶ V} {χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V₁ p}
    {j₁ : χ₁.S →+* WittVector p O} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} {j : χ.S →+* WittVector p O} (hov : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ChartLiesOver f χ₁ j₁ χ j)
    (hp₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁) (hp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (I : V.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ₁ j₁ (I.comap f) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j I := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  have hd₁ := hp₁.2
  obtain ⟨φ, ι, hle, ht, hxs, hFF, hj, hsq⟩ := hov
  have hξ : j₁ (χ₁.C.equation p) = j (χ.C.equation p) := by rw [← hFF, ← hj]; rfl
  obtain ⟨J₀, hJ₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (I.comap χ.c)
  have hspec : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c) = (J₀ : Set _) := by
    rw [hJ₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal]
  have hspec₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((I.comap f).comap χ₁.c) = (J₀.map (Ideal.quotientMap _ φ hle) : Set _) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← hsq, Scheme.IdealSheafData.comap_comp, hJ₀,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal]
  set M := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j I with hMdef
  have hgen : ∀ s : χ.S, Ideal.Quotient.mk _ s ∈ J₀ → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : ℝ) ≤ M := by
    intro s hs
    exact le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.bddAbove_untiltNorms Vp χ j hp.2 I) ⟨s, by rw [hspec]; exact hs, rfl⟩
  have hM0 : 0 ≤ M := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltIdealNorm_nonneg Vp χ j I
  have key : ∀ x ∈ J₀.map (Ideal.quotientMap _ φ hle), ∀ s₁ : χ₁.S, Ideal.Quotient.mk _ s₁ = x →
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₁ (χ₁.C.equation p)) (j₁ s₁) : ℝ) ≤ M := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      intro s₁ hs₁
      rw [Ideal.quotientMap_mk] at hs₁
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltNorm_congr_mod Vp χ₁ j₁ hs₁, hξ]
      have : j₁ (φ s) = j s := by rw [← hj]; rfl
      rw [this]
      exact hgen s hy
    | zero =>
      intro s₁ hs₁
      rw [← map_zero (Ideal.Quotient.mk (Ideal.span {χ₁.C.equation p}))] at hs₁
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltNorm_congr_mod Vp χ₁ j₁ hs₁, map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_zero hN hd₁]
      exact_mod_cast hM0
    | add x y _ _ hx hy =>
      intro s₁ hs₁
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_add] at hs₁
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltNorm_congr_mod Vp χ₁ j₁ hs₁, map_add]
      have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_add_le_max hN hd₁ (j₁ a) (j₁ b)
      have h2 := hx a rfl
      have h3 := hy b rfl
      calc (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₁ (χ₁.C.equation p)) (j₁ a + j₁ b) : ℝ)
          ≤ ((max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₁ (χ₁.C.equation p)) (j₁ a)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₁ (χ₁.C.equation p)) (j₁ b)) : NNReal) : ℝ) :=
            by exact_mod_cast h1
        _ ≤ M := by rw [NNReal.coe_max]; exact max_le h2 h3
    | smul c x _ hx =>
      intro s₁ hs₁
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [smul_eq_mul, ← map_mul] at hs₁
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltNorm_congr_mod Vp χ₁ j₁ hs₁, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_mul hN hd₁]
      have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_le_one hN hd₁ (j₁ a)
      have h2 := hx b rfl
      calc ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₁ (χ₁.C.equation p)) (j₁ a) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₁ (χ₁.C.equation p)) (j₁ b) : NNReal) : ℝ)
          ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₁ (χ₁.C.equation p)) (j₁ b) := by
            rw [NNReal.coe_mul]
            exact mul_le_of_le_one_left (NNReal.coe_nonneg _) (by exact_mod_cast h1)
        _ ≤ M := h2
  apply csSup_le
  · exact ⟨_, ⟨0, by rw [map_zero, hspec₁]; exact Ideal.zero_mem _, rfl⟩⟩
  · rintro r ⟨s₁, hs₁, rfl⟩
    rw [hspec₁] at hs₁
    exact key _ hs₁ s₁ rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.idealNormWithinTube_comap (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {E E₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {f : E₁.EE ⟶ E.EE} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom f) {N : ℕ}
    {χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E₁.EE p} {j₁ : χ₁.S →+* WittVector p O} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p} {j : χ.S →+* WittVector p O}
    (hov : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ChartLiesOver f χ₁ j₁ χ j) (hp₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁) (hp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow Vp χ j E.I E.boundaryFunction N) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow Vp χ₁ j₁ E₁.I E₁.boundaryFunction N := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow at hU ⊢
  rw [hf.2.2.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.functionNorm_boundary_eq_of_isImage f hf Vp χ₁ j₁ χ j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.isImage_of_chartLiesOver hov)]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltIdealNorm_comap_le Vp hov hp₁ hp E.I).trans hU

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltIdealNorm_comap_eq_zero (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {E E₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {f : E₁.EE ⟶ E.EE} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom f)
    {χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E₁.EE p} {j₁ : χ₁.S →+* WittVector p O} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p} {j : χ.S →+* WittVector p O}
    (hov : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ChartLiesOver f χ₁ j₁ χ j) (hp₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁) (hp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt Vp χ j E.I) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt Vp χ₁ j₁ E₁.I := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt at hF ⊢
  rw [hf.2.2.2]
  exact le_antisymm ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltIdealNorm_comap_le Vp hov hp₁ hp E.I).trans hF.le) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltIdealNorm_nonneg Vp χ₁ j₁ _)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetInvariants_pullBack_over_charts {p : ℕ} [Fact p.Prime] (hEq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsAgreeOverCharts.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsPullBackOverCharts.{u} p := by
  intro E E₁ f hf hr hc N h hN O _ _ _ Vp χ₁ j₁ χ j hs₁ hs hp₁ hp ha₁ ha hov
  have H := hEq E E₁ f hf hr hc N h hN O Vp χ₁ j₁ χ j hs₁ hs hp₁ hp ha₁ ha hov
  refine ⟨fun hU => ?_, fun hF => ?_⟩
  · have hU₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.idealNormWithinTube_comap Vp hf hov hp₁ hp hU
    exact ⟨hU₁, H.1 hU hU₁⟩
  · have hF₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltIdealNorm_comap_eq_zero Vp hf hov hp₁ hp hF
    exact ⟨hF₁, H.2 hF hF₁⟩

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.PullbackOverCharts
