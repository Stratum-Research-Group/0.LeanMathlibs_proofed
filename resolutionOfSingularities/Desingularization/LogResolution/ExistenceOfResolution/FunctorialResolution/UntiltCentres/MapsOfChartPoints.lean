import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.ExistenceOfCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.ClosedCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.MapsOfChartPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]
  {O₁ : Type u} [CommRing O₁] [CharP O₁ p] [PerfectRing O₁ p] (V₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₁)
  {O₃ : Type u} [CommRing O₃] [CharP O₃ p] [PerfectRing O₃ p] (V₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₃)
  (f : O₁ →+* O₃) (hf : ∀ a, V₃.v (f a) = V₁.v a)

include hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.eq_zero_of_map_eq_zero (a : O₁) (h : f a = 0) : a = 0 := V₁.eq_zero a (by rw [← hf, h, map_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.map_mem_span_pair (x c ξ : WittVector p O₁)
    (h : x ∈ Ideal.span ({c, ξ} : Set (WittVector p O₁))) :
    WittVector.map f x ∈ Ideal.span ({WittVector.map f c, WittVector.map f ξ} : Set (WittVector p O₃)) := by
  have hm := Ideal.mem_map_of_mem (WittVector.map f) h
  rwa [Ideal.map_span, Set.image_pair] at hm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.untiltNorm_map_le (ξ x : WittVector p O₁) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V₃ (WittVector.map f ξ) (WittVector.map f x) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V₁ ξ x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  apply csInf_le_csInf (OrderBot.bddBelow _)
  · refine ⟨V₁.v 1, 1, ?_, rfl⟩
    show x ∈ Ideal.span _
    rw [map_one (WittVector.teichmuller p), Ideal.span_insert, Ideal.span_singleton_one, top_sup_eq]
    exact Submodule.mem_top
  · rintro _ ⟨c, hc, rfl⟩
    refine ⟨f c, ?_, hf c⟩
    have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.map_mem_span_pair V₁ V₃ f hf x _ ξ hc
    rwa [WittVector.map_teichmuller] at hm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.xal_comp {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O₁) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (f.comp τ) = f (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.isChartUntiltPoint_map {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O₁) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint V₁ χ j) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint V₃ χ ((WittVector.map f).comp j) := by
  obtain ⟨⟨τ₀, hL1, hL2, hL3⟩, a, w', ha, hw, hξ⟩ := hj
  have hprod : ∏ i, f (τ₀ i) ^ χ.C.α i = f (∏ i, τ₀ i ^ χ.C.α i) := by simp [map_prod, map_pow]
  refine ⟨⟨fun i => f (τ₀ i), fun i hi => ?_, ?_, ?_⟩, f a, WittVector.map f w', by rw [hf]; exact ha,
    hw.map _, ?_⟩
  · obtain ⟨u', hu, he⟩ := hL1 i hi
    refine ⟨WittVector.map f u', hu.map _, ?_⟩
    rw [RingHom.comp_apply, he, map_mul, WittVector.map_teichmuller]
  · rw [hprod]; exact fun h => hL2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.eq_zero_of_map_eq_zero V₁ V₃ f hf _ h)
  · rw [hprod, hf]; exact hL3
  · rw [RingHom.comp_apply, hξ, map_add, map_mul, map_natCast, WittVector.map_teichmuller]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.corr_map {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O₁) (τ : S →+* O₁)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V₁ C j τ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V₃ C ((WittVector.map f).comp j) (f.comp τ) := by
  obtain ⟨⟨h1, h2⟩, hi, hs⟩ := h
  refine ⟨⟨?_, ?_⟩, fun i hi' => ?_, fun s => ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.xal_comp V₁ V₃ f hf]; exact fun h => h1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.eq_zero_of_map_eq_zero V₁ V₃ f hf _ h)
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.xal_comp V₁ V₃ f hf, hf]; exact h2
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.xal_comp V₁ V₃ f hf, hf]
    show _ ≤ V₁.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) * V₃.v (f (τ (C.coord i)))
    rw [hf]
    have e : (WittVector.map f).comp j (C.coord i) - WittVector.teichmuller p ((f.comp τ) (C.coord i)) =
        WittVector.map f (j (C.coord i) - WittVector.teichmuller p (τ (C.coord i))) := by
      rw [map_sub, WittVector.map_teichmuller]; rfl
    rw [e]
    exact le_trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.untiltNorm_map_le V₁ V₃ f hf _ _) (hi i hi')
  · have e : (WittVector.map f).comp j s - WittVector.teichmuller p ((f.comp τ) s) =
        WittVector.map f (j s - WittVector.teichmuller p (τ s)) := by
      rw [map_sub, WittVector.map_teichmuller]; rfl
    rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.xal_comp V₁ V₃ f hf, ← WittVector.map_teichmuller]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.map_mem_span_pair V₁ V₃ f hf _ _ _ (hs s)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.MapsOfChartPoints
