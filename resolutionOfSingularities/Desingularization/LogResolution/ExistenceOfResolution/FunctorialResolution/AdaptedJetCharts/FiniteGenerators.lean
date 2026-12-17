import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.SpanSingletonComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.GeometricSetup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.FunctionNormsOfLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.AwayDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.FiniteGenerators
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.globalIdealOfSpec_mono {R : Type u} [CommRing R] {A B : (Spec (CommRingCat.of R)).IdealSheafData} (h : A ≤ B) {x : R}
    (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec A) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec B := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, (Scheme.IdealSheafData.le_def.mp h) _ hy, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.exists_finite_generators {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (I : V.IdealSheafData) :
    ∃ (M : ℕ) (g : Fin M → χ.S), (∀ a, Ideal.Quotient.mk _ (g a) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c)) ∧
      ∀ z : χ.S, Ideal.Quotient.mk _ z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c) → ∃ (b : Fin M → χ.S) (e : χ.S),
        z = ∑ a, b a * g a + e * χ.C.equation p := by
  obtain ⟨J, hJ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (I.comap χ.c)
  have hsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c) = (J : Set _) := by rw [hJ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal]
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.isNoetherianRing_chart χ
  obtain ⟨M, f, hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian J)
  choose g hg using fun a => Ideal.Quotient.mk_surjective (f a)
  refine ⟨M, g, fun a => ?_, fun z hz => ?_⟩
  · rw [hsp, hg, ← hf]; exact Submodule.subset_span ⟨a, rfl⟩
  · rw [hsp, SetLike.mem_coe, ← hf, Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨c, hc⟩ := hz
    choose b hb using fun a => Ideal.Quotient.mk_surjective (c a)
    have h0 : z - ∑ a, b a * g a ∈ Ideal.span {χ.C.equation p} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
      simp only [map_mul, hb, hg]
      rw [← hc]
      simp only [smul_eq_mul, sub_self]
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp h0
    exact ⟨b, e, by rw [he]; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.division (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (N : ℕ) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ E.EE) (hOv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataOverRootedSetup E N X ρ)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p) [IsOpenImmersion χ.c] (χ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ''.C)
    (ψ : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χ''.S ⧸ Ideal.span {χ''.C.equation p}))
    (hψ : ψ.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ)
    (hc : χ''.c ≫ ρ = Spec.map (CommRingCat.ofHom ψ) ≫ χ.c) (Tl : χ.S) (hTl : χ.IsLiftOfSection E.boundaryFunction Tl) (g : χ.S)
    (hg : Ideal.Quotient.mk _ g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (E.I.comap χ.c)) :
    ∃ w c : χ''.S, Φ.Φ g = Φ.Φ Tl ^ (N - 1) * w + c * χ''.C.equation p := by
  have hψm : ∀ x, ψ (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (Φ.Φ x) := fun x => RingHom.congr_fun hψ x
  set K := Scheme.IdealSheafData.ofIdealTop (Ideal.span {E.boundaryFunction ^ (N - 1)}) with hKdef
  have hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (K.comap χ.c) = (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (Tl ^ (N - 1))} : Set _) := by
    rw [hKdef, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.globalIdealOfSpec_comap_span_singleton χ.c (E.boundaryFunction ^ (N - 1))]
    congr 2
    have h1 : χ.c.appTop (E.boundaryFunction ^ (N - 1)) = (χ.c.appTop E.boundaryFunction) ^ (N - 1) := map_pow _ _ _
    rw [h1, map_pow, map_pow]
    rw [show (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop E.boundaryFunction) = _ from hTl]
  have hle : (E.I.comap χ.c).comap (Spec.map (CommRingCat.ofHom ψ)) ≤ (K.comap χ.c).comap (Spec.map (CommRingCat.ofHom ψ)) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, ← hc, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono _ hOv.2.2.2
  obtain ⟨J, hJ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (E.I.comap χ.c)
  have hgJ : Ideal.Quotient.mk _ g ∈ J := by
    rw [hJ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal] at hg; exact hg
  have hmem : ψ (Ideal.Quotient.mk _ g) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((E.I.comap χ.c).comap (Spec.map (CommRingCat.ofHom ψ))) := by
    rw [hJ, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal]
    exact Ideal.mem_map_of_mem _ hgJ
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.globalIdealOfSpec_mono hle hmem
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.affine_ideal_comap_span_eq ψ _ _ hK, SetLike.mem_coe] at h2
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h2
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective r
  have h3 : Φ.Φ g - Φ.Φ Tl ^ (N - 1) * w ∈ Ideal.span {χ''.C.equation p} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ← hψm, ← hr, hψm, map_pow, map_pow]
    exact sub_eq_zero.mpr (mul_comm _ _)
  obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.mp h3
  exact ⟨w, c, by rw [hc']; ring⟩

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.in_neighborhood_of_generators (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) (I : V.IdealSheafData) (T : Γ(V, ⊤)) (N : ℕ) (Tl : χ.S) (hTl : χ.IsLiftOfSection T Tl)
    {M : ℕ} (g : Fin M → χ.S) (rr ss : Fin M → WittVector p O)
    (hdec : ∀ a, j (g a) = j Tl ^ (N - 1) * rr a + ss a * j (χ.C.equation p))
    (hgen : ∀ z : χ.S, Ideal.Quotient.mk _ z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c) → ∃ (b : Fin M → χ.S) (e : χ.S),
      z = ∑ a, b a * g a + e * χ.C.equation p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow Vp χ j I T N := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.functionNorm_eq_untiltNorm_of_lift Vp χ j T hTl]
  apply Real.sSup_le _ (by positivity)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨b, e, rfl⟩ := hgen z hz
  have hj : j (∑ a, b a * g a + e * χ.C.equation p) = j Tl ^ (N - 1) * (∑ a, j (b a) * rr a) +
      j (χ.C.equation p) * (∑ a, j (b a) * ss a + j e) := by
    simp only [map_add, map_sum, map_mul, hdec, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [add_assoc]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by ring
    · congr 1
      · exact Finset.sum_congr rfl fun a _ => by ring
      · ring
  have hq : ∀ y : WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl ^ (N - 1) * y + j (χ.C.equation p) * (∑ a, j (b a) * ss a + j e))
      ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl) ^ (N - 1) := by
    intro y
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, map_add, map_mul (Ideal.Quotient.mk _) (j (χ.C.equation p)), Ideal.Quotient.mk_singleton_self, zero_mul,
      add_zero, map_mul]
    rw [mul_comm]
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mul_le Vp _ _ _).trans (le_of_eq ?_)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_pow Vp hξ]
  rw [hj]
  exact_mod_cast hq _

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.FiniteGenerators
