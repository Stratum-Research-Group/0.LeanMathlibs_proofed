import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.FunctionNormsOfLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.PullbackOverCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.LinearPartIdentities
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.ThetaPullbackBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ChartsOverCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.UntiltNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.PowerSeriesAdicLimit
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.PullbackDecrease
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.ideal_pullback {V₁ V : Scheme.{u}} (f : V₁ ⟶ V) (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V₁ p) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (φ : χ.S →+* χ₁.S)
    (hle : Ideal.span {χ.C.equation p} ≤ (Ideal.span {χ₁.C.equation p}).comap φ)
    (hsq : Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ φ hle)) ≫ χ.c = χ₁.c ≫ f) (I : V.IdealSheafData) :
    ∃ J₀ : Ideal (χ.S ⧸ Ideal.span {χ.C.equation p}), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c) = (J₀ : Set _) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((I.comap f).comap χ₁.c) = (J₀.map (Ideal.quotientMap _ φ hle) : Set _) := by
  obtain ⟨J₀, hJ₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (I.comap χ.c)
  refine ⟨J₀, by rw [hJ₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal], ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp, ← hsq, Scheme.IdealSheafData.comap_comp, hJ₀,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.lift_relation (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {E E₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {f : E₁.EE ⟶ E.EE} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom f)
    {χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E₁.EE p} {j₁ : χ₁.S →+* WittVector p O} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p} {j : χ.S →+* WittVector p O}
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage f χ₁ j₁ χ j)
    (hp₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁) (hp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hξ : j₁ (χ₁.C.equation p) = j (χ.C.equation p))
    {Tl : χ.S} (hTl : χ.IsLiftOfSection E.boundaryFunction Tl) (hF : ∃ k ∈ χ.C.xs, ∃ (r : ℕ) (v : χ.S), IsUnit v ∧ Tl = χ.C.coord k ^ r * v)
    {Tl₁ : χ₁.S} (hTl₁ : χ₁.IsLiftOfSection E₁.boundaryFunction Tl₁)
    (hF₁ : ∃ k ∈ χ₁.C.xs, ∃ (r : ℕ) (v : χ₁.S), IsUnit v ∧ Tl₁ = χ₁.C.coord k ^ r * v) :
    ∃ U : WittVector p O, IsUnit U ∧ j₁ Tl₁ = j Tl * U := by
  have hfn := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.functionNorm_boundary_eq_of_isImage f hf Vp χ₁ j₁ χ j hI
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.functionNorm_eq_untiltNorm_of_lift Vp χ₁ j₁ _ hTl₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.functionNorm_eq_untiltNorm_of_lift Vp χ j _ hTl, hξ] at hfn
  obtain ⟨k, hk, r, v, hv, hTe⟩ := hF
  obtain ⟨k₁, hk₁, r₁, v₁, hv₁, hTe₁⟩ := hF₁
  obtain ⟨c, w, hw, hcw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.exists_teichmuller_form_of_adapted Vp hp hk hv hTe
  obtain ⟨c₁, w₁, hw₁, hcw₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.exists_teichmuller_form_of_adapted Vp hp₁ hk₁ hv₁ hTe₁
  rw [hcw, hcw₁] at hfn ⊢
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.exists_unit_teichmuller_of_untiltNorm_eq Vp hp.2 hw hw₁ hfn.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.pullback_decrease (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {E E₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {f : E₁.EE ⟶ E.EE} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom f)
    {χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E₁.EE p} {j₁ : χ₁.S →+* WittVector p O} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p} {j : χ.S →+* WittVector p O}
    (φ : χ.S →+* χ₁.S)
    (ι : Fin χ.n ↪ Fin χ₁.n) (hle : Ideal.span {χ.C.equation p} ≤ (Ideal.span {χ₁.C.equation p}).comap φ)
    (ht : ∀ i, φ (χ.C.coord i) = χ₁.C.coord (ι i)) (hxs : χ₁.C.xs = χ.C.xs.map ι) (hFF : φ (χ.C.equation p) = χ₁.C.equation p)
    (hj : j₁.comp φ = j) (J₀ : Ideal (χ.S ⧸ Ideal.span {χ.C.equation p}))
    (hspec : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (E.I.comap χ.c) = (J₀ : Set _))
    (hspec₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((E.I.comap f).comap χ₁.c) = (J₀.map (Ideal.quotientMap _ φ hle) : Set _))
    {Jg₁ : χ₁.S →+* MvPowerSeries (Fin χ₁.n) (WittVector p O)} (hG₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ₁.C j₁ Jg₁) {Tl₁ : χ₁.S}
    (hTl₁ : χ₁.IsLiftOfSection E₁.boundaryFunction Tl₁) (hF₁ : ∃ k ∈ χ₁.C.xs, ∃ (r : ℕ) (v : χ₁.S), IsUnit v ∧ Tl₁ = χ₁.C.coord k ^ r * v)
    {N m : ℕ} {Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)} {Tl : χ.S} {g : Fin (m + 1) → χ.S}
    {rr ss : Fin (m + 1) → WittVector p O} {U : WittVector p O} (hU : j Tl = j₁ Tl₁ * U)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsJetDecomposition χ j E.I E.boundaryFunction N m Jg Tl g rr ss) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsJetDecomposition χ₁ j₁ E₁.I E₁.boundaryFunction N m Jg₁ Tl₁ (φ ∘ g) (fun a => U ^ (N - 1) * rr a) ss ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₁.C Jg₁ (φ ∘ g) ss =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι : Matrix (Fin χ.n) (Fin χ₁.n) (WittVector p O)) := by
  obtain ⟨hG, -, -, hmem, hdec⟩ := hd
  have hjs : ∀ s, j₁ (φ s) = j s := fun s => by rw [← hj]; rfl
  have hξ : j₁ (χ₁.C.equation p) = j (χ.C.equation p) := by rw [← hFF, hjs]
  refine ⟨⟨hG₁, hTl₁, hF₁, fun a => ?_, fun a => ?_⟩, ?_⟩
  · rw [hf.2.2.2]
    change Ideal.Quotient.mk _ (φ (g a)) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((E.I.comap f).comap χ₁.c)
    rw [hspec₁]
    have h1 : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (g a) ∈ J₀ := by
      have := hmem a; rw [hspec] at this; exact this
    have := Ideal.mem_map_of_mem (Ideal.quotientMap (Ideal.span {χ₁.C.equation p}) φ hle) h1
    rwa [Ideal.quotientMap_mk] at this
  · simp only [Function.comp_apply, hjs, hdec a, hU, hξ]
    ring
  · refine Matrix.ext fun a i' => ?_
    have hL := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_pullback χ.C χ₁.C φ ι ht hxs j j₁ hj Jg Jg₁ hG hG₁
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix, Matrix.of_apply, Function.comp_apply, Matrix.mul_apply]
    rw [hL, ← hFF, hL, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.pullback_bound_left (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {E E₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {f : E₁.EE ⟶ E.EE} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom f)
    {χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E₁.EE p} {j₁ : χ₁.S →+* WittVector p O} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p} {j : χ.S →+* WittVector p O}
    (hp₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁) (hp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (ha₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMonomialOnChart χ₁ j₁ E₁.boundaryFunction) (hov : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ChartLiesOver f χ₁ j₁ χ j) (N m : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j E.I E.boundaryFunction N m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ₁ j₁ E₁.I E₁.boundaryFunction N m ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm Vp χ j E.I E.boundaryFunction N m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm Vp χ₁ j₁ E₁.I E₁.boundaryFunction N m ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm Vp χ j E.I E.boundaryFunction m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm Vp χ₁ j₁ E₁.I E₁.boundaryFunction m := by
  have hI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.isImage_of_chartLiesOver hov
  obtain ⟨φ, ι, hle, ht, hxs, hFF, hj, hsq⟩ := hov
  have hjs : ∀ s, j₁ (φ s) = j s := fun s => by rw [← hj]; rfl
  have hξ : j₁ (χ₁.C.equation p) = j (χ.C.equation p) := by rw [← hFF, hjs]
  obtain ⟨J₀, hspec, hspec₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.ideal_pullback f χ₁ χ φ hle hsq E.I
  obtain ⟨Tl₁, hTl₁, hF₁⟩ := ha₁
  obtain ⟨Jg₁, hG₁⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUniquePowerSeriesExtension (p := p) (O := O) χ₁.n χ₁.S χ₁.C j₁).1
  have hD₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₁ (χ₁.C.equation p)) := hp₁.2
  have hUex : ∀ Tl : χ.S, χ.IsLiftOfSection E.boundaryFunction Tl →
      (∃ k ∈ χ.C.xs, ∃ (r : ℕ) (v : χ.S), IsUnit v ∧ Tl = χ.C.coord k ^ r * v) →
        ∃ U : WittVector p O, j Tl = j₁ Tl₁ * U := by
    intro Tl h1 h2
    obtain ⟨U, hU, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.lift_relation Vp hf hI hp₁ hp hξ h1 h2 hTl₁ hF₁
    exact ⟨↑hU.unit⁻¹, by rw [he, mul_assoc, hU.mul_val_inv, mul_one]⟩
  refine ⟨?_, ?_, ?_⟩
  · apply csSup_le'
    rintro r ⟨Jg, Tl, g, rr, ss, fc, hd, hfc, rfl⟩
    obtain ⟨U, hU⟩ := hUex Tl hd.2.1 hd.2.2.1
    obtain ⟨hd₁, hM⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.pullback_decrease Vp hf φ ι hle ht hxs hFF hj J₀ hspec hspec₁ hG₁ hTl₁ hF₁ hU hd
    obtain ⟨g', hg', he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.minor_sorted Vp (j₁ (χ₁.C.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₁.C Jg₁ (φ ∘ g) ss) (ι ∘ fc)
      (ι.injective.comp hfc.injective)
    have hv : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss).submatrix id fc).det =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₁ (χ₁.C.equation p)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₁.C Jg₁ (φ ∘ g) ss).submatrix id g').det := by
      rw [← he, hξ, hM]
      congr 2
      refine Matrix.ext fun a k => ?_
      simp only [Matrix.submatrix_apply, id, Function.comp_apply]
      rw [Matrix.mul_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.sum_mul_embeddingMatrix_apply]
    rw [hv]
    exact le_csSup ⟨1, by rintro _ ⟨_, _, _, _, _, _, -, -, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_le_one Vp hD₁ _⟩
      ⟨Jg₁, Tl₁, φ ∘ g, _, ss, g', hd₁, hg', rfl⟩
  · apply csSup_le'
    rintro r ⟨Jg, Tl, g, rr, ss, fc, hd, hfc, rfl⟩
    obtain ⟨U, hU⟩ := hUex Tl hd.2.1 hd.2.2.1
    obtain ⟨hd₁, hM⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.pullback_decrease Vp hf φ ι hle ht hxs hFF hj J₀ hspec hspec₁ hG₁ hTl₁ hF₁ hU hd
    obtain ⟨g', hg', he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.theta_sorted Vp (j₁ (χ₁.C.equation p)) (fun a => j₁ Tl₁ ^ (N - 1) * (U ^ (N - 1) * rr a))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₁.C Jg₁ (φ ∘ g) ss) (ι ∘ fc) (ι.injective.comp hfc.injective)
    have hth : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => j₁ Tl₁ ^ (N - 1) * (U ^ (N - 1) * rr a)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₁.C Jg₁ (φ ∘ g) ss) (ι ∘ fc) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => j Tl ^ (N - 1) * rr a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss) fc := by
      refine Matrix.ext fun a col => ?_
      refine Fin.cases ?_ (fun k' => ?_) col
      · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, Matrix.of_apply, Fin.cases_zero]
        rw [hU, mul_pow]; ring
      · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, Matrix.of_apply, Fin.cases_succ, Function.comp_apply]
        rw [hM, Matrix.mul_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.sum_mul_embeddingMatrix_apply]
    have hv : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => j Tl ^ (N - 1) * rr a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss) fc).det =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₁ (χ₁.C.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => j₁ Tl₁ ^ (N - 1) * (U ^ (N - 1) * rr a))
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₁.C Jg₁ (φ ∘ g) ss) g').det := by
      rw [← he, hξ, hth]
    refine (le_of_eq hv).trans ?_
    exact le_csSup ⟨1, by rintro _ ⟨_, _, _, _, _, _, -, -, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_le_one Vp hD₁ _⟩
      ⟨Jg₁, Tl₁, φ ∘ g, _, ss, g', hd₁, hg', rfl⟩
  · apply csSup_le'
    rintro r ⟨Jg, Tl, g, ss, fc, hd, hfc, rfl⟩
    obtain ⟨U, hU⟩ := hUex Tl hd.2.1 hd.2.2.1
    obtain ⟨hd₁, hM⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.pullback_decrease Vp hf φ ι hle ht hxs hFF hj J₀ hspec hspec₁ hG₁ hTl₁ hF₁ hU hd
    have h0 : (fun a => U ^ (1 - 1) * (0 : Fin (m + 1) → WittVector p O) a) = 0 := by funext a; simp
    rw [h0] at hd₁
    obtain ⟨g', hg', he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.minor_sorted Vp (j₁ (χ₁.C.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₁.C Jg₁ (φ ∘ g) ss) (ι ∘ fc)
      (ι.injective.comp hfc.injective)
    have hv : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss).submatrix id fc).det =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₁ (χ₁.C.equation p)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ₁.C Jg₁ (φ ∘ g) ss).submatrix id g').det := by
      rw [← he, hξ, hM]
      congr 2
      refine Matrix.ext fun a k => ?_
      simp only [Matrix.submatrix_apply, id, Function.comp_apply]
      rw [Matrix.mul_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.sum_mul_embeddingMatrix_apply]
    rw [hv]
    exact le_csSup ⟨1, by rintro _ ⟨_, _, _, _, _, -, -, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_le_one Vp hD₁ _⟩
      ⟨Jg₁, Tl₁, φ ∘ g, ss, g', hd₁, hg', rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.PullbackDecrease
