import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.Defs
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.ZeroSectionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.FractionRingLift
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.exists_fractionRing_lift_of_birational {A B O : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [CommRing O] [IsDomain O]
    (f : B →+* A) (hf : Function.Injective f) (hfr : ∀ x : A, ∃ a c : B, c ≠ 0 ∧ f c * x = f a)
    (ψ : B →+* O) (hψ : Function.Injective ψ) :
    ∃ T : A →+* FractionRing O, ∀ b, T (f b) = algebraMap O _ (ψ b) := by
  let K := FractionRing A
  let _ : Algebra B K := ((algebraMap A K).comp f).toAlgebra
  have hBK : ∀ b, algebraMap B K b = algebraMap A K (f b) := fun _ => rfl
  have hinj : Function.Injective (algebraMap B K) := (IsFractionRing.injective A K).comp hf
  have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).mpr hinj
  have hfr' : ∀ x : A, ∃ a c : B, c ≠ 0 ∧ algebraMap A K x = algebraMap B K a / algebraMap B K c := by
    intro x
    obtain ⟨a, c, hc, h⟩ := hfr x
    refine ⟨a, c, hc, ?_⟩
    have hc' : algebraMap B K c ≠ 0 := (map_ne_zero_iff _ hinj).mpr hc
    rw [eq_div_iff hc', hBK, hBK, ← map_mul, mul_comm, h]
  have : IsFractionRing B K := IsFractionRing.of_field B K (fun z => by
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    obtain ⟨a₁, c₁, -, h₁⟩ := hfr' x
    obtain ⟨a₂, c₂, -, h₂⟩ := hfr' y
    refine ⟨a₁ * c₂, c₁ * a₂, ?_⟩
    rw [h₁, h₂, map_mul, map_mul, div_div_div_eq])
  have hg : Function.Injective ((algebraMap O (FractionRing O)).comp ψ) :=
    (IsFractionRing.injective O (FractionRing O)).comp hψ
  refine ⟨(IsFractionRing.lift (K := K) hg).comp (algebraMap A K), fun b => ?_⟩
  rw [RingHom.comp_apply, ← hBK, IsFractionRing.lift_algebraMap, RingHom.comp_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.deformationRestriction_baseMap {p : ℕ} [Fact p.Prime] {n nB l N : ℕ} {S SB : Type u} [CommRing S] [CommRing SB]
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {S₁ : Type u} [CommRing S₁]
    (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (sB : SB) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G (G.ψ sB) = Ideal.Quotient.mk _ (B.L.Φ sB) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection, G.hrψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.evalZeroQuotient]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.deformationFractionFieldMapExists_of_chartReductionMapBirational {p : ℕ} [Fact p.Prime] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.ChartReductionMapBirational.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.DeformationFractionFieldMapExists.{u} p := by
  intro sB Bs s X ρ hO χ L γ hχ hχo χB LB γB hχB hχBo B hf _ S₁ _ G₀ g₀ hg _
  obtain ⟨f, hf1, hf2⟩ := hf
  have : IsDomain (χ.S ⧸ Ideal.span {χ.C.equation p}) := hχ.2.1
  have : IsDomain (χB.S ⧸ Ideal.span {χB.C.equation p}) := hχB.2.1
  obtain ⟨hinj, hfr⟩ := hB sB Bs s X ρ hO χ L γ hχ hχo χB LB γB hχB hχBo f hf2
  set O' := Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)
  let g : χB.S →+* O' := (algebraMap _ O').comp ((Ideal.Quotient.mk (Ideal.span {G₀.FFn})).comp G₀.ψ)
  have hgFF : ∀ a ∈ Ideal.span {χB.C.equation p}, g a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨v₀, -, hv⟩ := G₀.baseEquation_eq_unit_mul
    have : Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ψ (χB.C.equation p)) = 0 := by
      rw [hv, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    simp only [g, RingHom.comp_apply, map_mul] at this ⊢
    rw [this, map_zero, mul_zero]
  let ψb : (χB.S ⧸ Ideal.span {χB.C.equation p}) →+* O' := Ideal.Quotient.lift _ g hgFF
  have hψb : ∀ sB, ψb (Ideal.Quotient.mk _ sB) = g sB := fun _ => rfl
  have heψ : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg (ψb x) = f x := by
    intro x
    obtain ⟨sB, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hψb]
    simp only [g, RingHom.comp_apply]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.deformationRestriction_baseMap]
    exact (RingHom.congr_fun hf1 sB).symm
  have hψinj : Function.Injective ψb := by
    intro x y hxy
    apply hinj
    rw [← heψ, ← heψ, hxy]
  obtain ⟨T', hT'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.exists_fractionRing_lift_of_birational f hinj hfr ψb hψinj
  refine ⟨T'.comp (Ideal.Quotient.mk _), ?_, fun sB => ?_⟩
  · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  · rw [RingHom.comp_apply]
    have := RingHom.congr_fun hf1 sB
    rw [RingHom.comp_apply, RingHom.comp_apply] at this
    rw [← this, hT', hψb]
    rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.FractionRingLift
