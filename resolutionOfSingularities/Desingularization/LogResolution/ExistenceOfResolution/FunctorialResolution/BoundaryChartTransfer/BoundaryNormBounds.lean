import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.BoundaryNormBounds
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.untiltIdealNorm_comap_of_image_point (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V Y : Scheme.{u}} (ρ : V ⟶ Y) (J : Y.IdealSheafData)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) (jB : χB.S →+* WittVector p O)
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χB jB) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (J.comap ρ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χB jB J := by
  obtain ⟨h, hc⟩ := hI
  obtain ⟨I₁, hI₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf ((J.comap ρ).comap χ.c)
  obtain ⟨I₂, hI₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (J.comap χB.c)
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint, Category.assoc] at hc
  have hcm := congrArg (fun g => J.comap g) hc
  simp only [Scheme.IdealSheafData.comap_comp] at hcm
  rw [hI₁, hI₂, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap] at hcm
  have hII := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective hcm
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ideal_norm_eq_sSup Vp (J.comap ρ) χ j I₁ hI₁ (jB (χB.C.equation p)) h (Ideal.quotEquivOfEq h).toRingHom
      (fun w => Ideal.quotEquivOfEq_mk h w),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ideal_norm_eq_sSup Vp J χB jB I₂ hI₂ (jB (χB.C.equation p)) rfl (RingHom.id _) (fun _ => rfl),
    ← Ideal.map_map, hII, RingHom.id_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.untiltIdealNorm_boundary_le_monomial (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p)
    {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ} (hχ : χ.IsStrictWithColours X L γ) (j : χ.S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ i, χ.C.coord i ^ χ.C.α i)) : ℝ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
  refine Real.sSup_le ?_ (by positivity)
  rintro r ⟨f, hf, rfl⟩
  have hf' : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) f ∈
      ((Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Ideal _) : Set _) := by
    rw [← hχ.2.2.2.2.1]
    exact hf
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hf'
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  have hmod : f - a' * ∏ i, χ.C.coord i ^ χ.C.α i ∈ Ideal.span {χ.C.equation p} :=
    Ideal.Quotient.eq.mp (by rw [map_mul, ha])
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmod
  have hj : j f - j a' * j (∏ i, χ.C.coord i ^ χ.C.α i) ∈ Ideal.span {j (χ.C.equation p)} := by
    rw [← map_mul, ← map_sub, ← hb, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_mod Vp _ hj]
  exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le _ _ _ _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.BoundaryNormBounds
