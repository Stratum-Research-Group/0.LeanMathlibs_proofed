import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.Comaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.EtalePushforward
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.Gluing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.OverlapCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingFromUntiltNorms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.same_untilt_point_of_common_etale {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V W : Scheme.{u}}
    (χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p)
    (f₁ : W ⟶ Spec (CommRingCat.of (χ₁.S ⧸ Ideal.span {χ₁.C.equation p}))) (f₂ : W ⟶ Spec (CommRingCat.of (χ₂.S ⧸ Ideal.span {χ₂.C.equation p})))
    [Etale f₁] [Etale f₂] (hf : f₁ ≫ χ₁.c = f₂ ≫ χ₂.c)
    (j₁ : χ₁.S →+* WittVector p O) (j₂ : χ₂.S →+* WittVector p O) (j : χ.S →+* WittVector p O)
    (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁.asChartOfDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.pushAlongEtale χ f₁) j₁ j) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₂.asChartOfDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.pushAlongEtale χ f₂) j₂ j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂ := by
  obtain ⟨e₁, E₁⟩ := h₁
  obtain ⟨e₂, E₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm _ _ _ _ h₂
  have e₁' : Ideal.span {j₁ (χ₁.C.equation p)} = Ideal.span {j (χ.C.equation p)} := e₁
  have e₂' : Ideal.span {j (χ.C.equation p)} = Ideal.span {j₂ (χ₂.C.equation p)} := e₂
  have E₁' : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq e₁').toRingHom) ≫
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₁ j₁)) ≫ χ₁.c =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j)) ≫ χ.c ≫ f₁ ≫ χ₁.c := by
    have := congrArg (· ≫ χ₁.c) E₁
    simp only [Category.assoc] at this
    exact this
  have E₂' : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq e₂').toRingHom) ≫
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j)) ≫ χ.c ≫ f₂ ≫ χ₂.c =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₂ j₂)) ≫ χ₂.c := by
    have := congrArg (· ≫ χ₂.c) E₂
    simp only [Category.assoc] at this
    exact this
  refine ⟨e₁'.trans e₂', ?_⟩
  show _ = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₂ j₂)) ≫ χ₂.c
  rw [← E₂', ← hf, ← E₁']
  simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_)
  simp [Ideal.quotEquivOfEq_mk, Ideal.quotientMap_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk]

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.glue_compatibility_of_untilt_norm {p : ℕ} [Fact p.Prime] (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IntegrallyClosedIdealEqOfUntiltNormEq.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.IntegrallyClosedChartIdealsAgreeOnOverlaps.{u} p := by
  intro V s π ι B hcrs χ₁ χ₂ K₁ K₂ hs₁ hs₂ ho₁ ho₂ hK₁ hK₂ hsup₁ hsup₂ hN
  have : IsSeparated s := hcrs.1
  have : QuasiSeparatedSpace V := quasiSeparatedSpace_of_quasiSeparated s
  have : QuasiCompact χ₁.c := quasiCompact_of_compactSpace _
  have : QuasiCompact χ₂.c := quasiCompact_of_compactSpace _
  have hf : pullback.fst χ₁.c χ₂.c ≫ χ₁.c = pullback.snd χ₁.c χ₂.c ≫ χ₂.c := pullback.condition
  have hW := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.isColoredSncScheme_comap_etale hcrs (pullback.fst χ₁.c χ₂.c ≫ χ₁.c)
  refine hV _ _ _ _ hW _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.isIntegrallyClosedIdealSheaf_comap_openImmersion hK₁ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.isIntegrallyClosedIdealSheaf_comap_openImmersion hK₂ _) ?_ ?_ ?_
  · intro x hx
    rw [SetLike.mem_coe, _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap] at hx ⊢
    have h := hsup₁ hx
    rw [SetLike.mem_coe, _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap] at h
    simpa using h
  · intro x hx
    rw [SetLike.mem_coe, _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap] at hx ⊢
    have h := hsup₂ hx
    rw [SetLike.mem_coe, _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap] at h
    rw [hf]
    simpa using h
  · intro O _ _ _ Vp hAC hSF χ j hs hj
    have hs₁' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.isStrict_comap_comp χ (pullback.fst χ₁.c χ₂.c) χ₁.c π B hs
    have hs₂' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.isStrict_comap_comp χ (pullback.snd χ₁.c χ₂.c) χ₂.c π B (hf ▸ hs)
    obtain ⟨j₁, hC₁, hS₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.untilt_point_move_domain Vp hAC hSF π B χ₁ hs₁ _ χ hs₁' j hj
    obtain ⟨j₂, hC₂, hS₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.untilt_point_move_domain Vp hAC hSF π B χ₂ hs₂ _ χ hs₂' j hj
    have hS := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.same_untilt_point_of_common_etale χ₁ χ₂ χ _ _ hf j₁ j₂ j hS₁ hS₂
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.chartIdealUntiltNorm_pushAlongEtale, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.chartIdealUntiltNorm_pushAlongEtale,
      ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p _ K₁ O Vp χ₁.asChartOfDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.pushAlongEtale χ (pullback.fst χ₁.c χ₂.c)) j₁ j hC₁ hj hS₁,
      ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p _ K₂ O Vp χ₂.asChartOfDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.pushAlongEtale χ (pullback.snd χ₁.c χ₂.c)) j₂ j hC₂ hj hS₂]
    exact hN O Vp hAC hSF j₁ j₂ hC₁ hC₂ hS

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.glue_integrally_closed_ideals_of_untilt_norm {p : ℕ} [Fact p.Prime] (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IntegrallyClosedIdealEqOfUntiltNormEq.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.GlueIntegrallyClosedIdealsOnCharts.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.glue_integrally_closed_ideals_of_glue_compatibility p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.glue_compatibility_of_untilt_norm hV)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingFromUntiltNorms
