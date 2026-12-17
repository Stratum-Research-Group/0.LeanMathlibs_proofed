import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ZeroSectionChartHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.EvalVarFieldLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalPolydiscChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSectionFraction
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSectionFraction

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSectionFraction Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom

universe u

universe w w'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSectionFraction.zeroSectionModMonomial_baseMap {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S S₁ : Type w} {SB : Type w'} [CommRing S] [CommRing SB]
    [CommRing S₁]
    {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.BaseLogLift p CB l C} {N : ℕ} (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (sB : SB) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial G (G.ψ sB) = Ideal.Quotient.mk _ (B.L.Φ sB) := by
  have h := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.map_eq_zero_of_mem_span_range (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial G) _
    (fun i => by rw [map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial_polydiscVar, mul_zero]) (G.hψΦ sB)
  rwa [map_sub, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial_chartMap, sub_eq_zero] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSectionFraction.toQuotient_injective {Λ K : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field K] [Algebra Λ K] {p : ℕ} {π : IdealSheaf Λ K}
    {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) [Nontrivial c.S] : Function.Injective c.fch.ι := by
  have : IsNoetherianRing c.A := isNoetherianRing_of_fg c.chart.1
  have hcc : IsAdicComplete c.C.completionIdeal c.S := c.C.complete
  have hj := IsAdicComplete.le_jacobson_bot c.C.completionIdeal
  have hne : Ideal.span {∏ i, c.xA i ^ c.C.α i} ≠ ⊤ := by
    intro h
    have h1 := c.fch.hπ
    have h2 := Ideal.mem_map_of_mem c.fch.ι ((Ideal.eq_top_iff_one _).1 h)
    rw [h1, map_one, Ideal.mem_span_singleton'] at h2
    obtain ⟨y, hy⟩ := h2
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hy
    obtain ⟨z, hz⟩ := hy
    have hx : c.C.monomial ∈ c.C.completionIdeal := Ideal.subset_span (by simp)
    have hF : c.C.definingEquation p ∈ c.C.completionIdeal := Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.mul_mem_right _ _ hx)
    have h1 : (1 : c.S) ∈ c.C.completionIdeal := by
      have : (1 : c.S) = y * c.C.monomial - z * c.C.definingEquation p := by rw [hz]; ring
      rw [this]; exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ hF)
    have := Ideal.mem_jacobson_bot.1 (hj h1) (-1)
    simp at this
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := Ideal.iInf_pow_eq_bot_of_isDomain _ hne
  rw [← Ideal.mem_bot, ← h, Ideal.mem_iInf]
  exact fun m => (c.fch.modπ m).2 a ⟨0, by simp [ha]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.existsLiftToFractionField (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsLiftToFractionField Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ F₀ N l X' V R D _ S₁ _ G₀ g₀ hg hdom
  have := hB.noeth
  have : Nontrivial D.c.S := by have := D.dom; exact (Ideal.Quotient.mk (Ideal.span {(p : D.c.S)})).domain_nontrivial
  let ψ' : D.cB.S →+* (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) := (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))).comp ((Ideal.Quotient.mk (Ideal.span {G₀.FFn})).comp G₀.ψ)
  have hψFF : ψ' (D.cB.C.definingEquation p) = 0 := by
    obtain ⟨v₀, -, h⟩ := G₀.exists_isUnit_baseMap_eq_mul
    have h0 : Ideal.Quotient.mk (Ideal.span {G₀.FFn}) G₀.FFn = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simp only [ψ', RingHom.comp_apply, h, map_mul, h0, mul_zero, map_zero]
  let φ' : D.cB.A →+* (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) :=
    (Ideal.Quotient.lift (Ideal.span {D.cB.C.definingEquation p}) ψ' (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, hψFF, mul_zero])).comp D.cB.fch.ι
  have hφ : ∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a → φ' a = ψ' sB := fun a sB h => by
    simp only [φ', RingHom.comp_apply, ← h, Ideal.Quotient.lift_mk]
  let t : MvPolynomial (Fin l) D.cB.A →+* (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) :=
    MvPolynomial.eval₂Hom φ' (fun a => algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.B.v a))))
  have he : ∀ y, ∃ a' : D.c.A, (a' : K') = evalVar D.cB.A X'.v y ∧
      D.c.fch.ι a' = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg (t y) := by
    intro y
    induction y using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨sB, hsB⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι a)
      obtain ⟨a', h1, h2⟩ := D.hΦ a sB hsB
      refine ⟨a', by rw [h1, evalVar, MvPolynomial.eval₂Hom_C]; rfl, ?_⟩
      simp only [t, MvPolynomial.eval₂Hom_C, hφ a sB hsB, ψ', RingHom.comp_apply]
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway_algebraMap_mk, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSectionFraction.zeroSectionModMonomial_baseMap, h2]
    | add y z hy hz =>
      obtain ⟨a, h1, h2⟩ := hy
      obtain ⟨b, h3, h4⟩ := hz
      exact ⟨a + b, by rw [map_add, ← h1, ← h3]; rfl, by rw [map_add, map_add, map_add, h2, h4]⟩
    | mul_X y i hy =>
      obtain ⟨a, h1, h2⟩ := hy
      obtain ⟨b, h3, h4⟩ := D.hv i
      refine ⟨a * b, by rw [map_mul, ← h1, evalVar, MvPolynomial.eval₂Hom_X', ← h3]; rfl, ?_⟩
      rw [map_mul, map_mul, map_mul, h2, h4]
      simp only [t, MvPolynomial.eval₂Hom_X']
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway_algebraMap_mk, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial_chartMap]
  have ht : Function.Injective t := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨a', h1, h2⟩ := he y
    rw [hy, map_zero] at h2
    have h0 : a' = 0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSectionFraction.toQuotient_injective D.c (by rw [h2, map_zero])
    apply evalVar_injective D.cB.A X'.v X'.indep
    rw [← h1, h0, map_zero]; rfl
  let tL : MvPolynomial (Fin l) D.cB.A →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) := (algebraMap (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))).comp t
  have htL : Function.Injective tL := (IsFractionRing.injective (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))).comp ht
  obtain ⟨T, hT⟩ := exists_fieldHom_comp_eq_of_injective (evalVar D.cB.A X'.v) (evalVar_injective D.cB.A X'.v X'.indep)
    (eq_top_of_range_evalVar_subset D.cB.A X'.v D.cB.chart.2.1 X'.gen) tL htL
  refine ⟨T, fun a sB hs => ?_, fun a => ?_⟩
  · have h := hT (MvPolynomial.C a)
    simp only [evalVar, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, tL, t, hφ a sB hs] at h
    exact h
  · have h := hT (MvPolynomial.X a)
    simp only [evalVar, MvPolynomial.eval₂Hom_X', tL, t, RingHom.comp_apply] at h
    exact h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
