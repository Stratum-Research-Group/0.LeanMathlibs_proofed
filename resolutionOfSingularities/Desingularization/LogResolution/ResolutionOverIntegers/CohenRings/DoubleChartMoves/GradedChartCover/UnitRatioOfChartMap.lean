import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ChartPrimeRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalPolydiscChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSectionFraction Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.mul_eq_mul_of_inv_div_mul_eq {F : Type*} [Field F] (a b y x : F) (ha : a ≠ 0) (h : (a / b)⁻¹ * y = x) : a * x = b * y := by
  rw [← h, inv_div, ← mul_assoc, mul_div_cancel₀ _ ha]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.mul_eq_mul_of_mul_eq_of_inv_mul_eq {F : Type*} [Field F] (f x₁ y₁ x₂ y₂ : F) (hf : f ≠ 0) (e₁ : f * y₁ = x₁) (e₂ : f⁻¹ * y₂ = x₂) :
    x₁ * x₂ = y₁ * y₂ := by
  rw [← e₁, ← e₂, mul_mul_mul_comm, mul_inv_cancel₀ hf, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.exists_mul_eq_mul_not_mem_of_forall_dvr {O₀ : Type u} [CommRing O₀] [IsDomain O₀] (P : Ideal O₀) [hP : P.IsPrime]
    [IsNoetherianRing (Localization.AtPrime P)] [IsIntegrallyClosed (Localization.AtPrime P)]
    (a : FractionRing O₀) (b : O₀) (ha : a ≠ 0) (hb : algebraMap O₀ (FractionRing O₀) b ≠ 0)
    (hW : ∀ W : ValuationSubring (FractionRing O₀), IsDiscreteValuationRing W →
      (∀ x y : O₀, y ∉ P → algebraMap O₀ (FractionRing O₀) x / algebraMap O₀ (FractionRing O₀) y ∈ W) →
      (∀ x ∈ P, W.valuation (algebraMap O₀ (FractionRing O₀) x) < 1) →
      a / algebraMap O₀ (FractionRing O₀) b ∈ W ∧ (a / algebraMap O₀ (FractionRing O₀) b)⁻¹ ∈ W) :
    ∃ x y : O₀, y ∉ P ∧ x ∉ P ∧
      a * algebraMap O₀ (FractionRing O₀) y = algebraMap O₀ (FractionRing O₀) b * algebraMap O₀ (FractionRing O₀) x := by
  obtain ⟨x₁, y₁, hy₁, e₁⟩ := exists_mul_eq_of_forall_dvr_dominating_localizationAtPrime P _ (fun W hW' h1 h2 => (hW W hW' h1 h2).1)
  obtain ⟨x₂, y₂, hy₂, e₂⟩ := exists_mul_eq_of_forall_dvr_dominating_localizationAtPrime P _ (fun W hW' h1 h2 => (hW W hW' h1 h2).2)
  refine ⟨y₂, x₂, fun hx => ?_, hy₂, mul_eq_mul_of_inv_div_mul_eq _ _ _ _ ha e₂⟩
  have h3 := mul_eq_mul_of_mul_eq_of_inv_mul_eq _ _ _ _ _ (div_ne_zero ha hb) e₁ e₂
  rw [← map_mul, ← map_mul] at h3
  have h12 := IsFractionRing.injective O₀ (FractionRing O₀) h3
  have hin : y₁ * y₂ ∈ P := h12 ▸ P.mul_mem_left x₁ hx
  rcases hP.mem_or_mem hin with h | h
  · exact hy₁ h
  · exact hy₂ h

section

variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {mt : ℕ} {t : Fin mt → k} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {N : ℕ} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'}
  {V : PointSpace k K'} {R : Subalgebra k K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.exists_lift_eq_fraction_of_mem_subalgebra (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) {S₁ : Type u} [CommRing S₁] (G₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p D.B N S₁) (g₀ : S₁)
    (hg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial G₀ g₀ = 1) [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))]
    (T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))
    (hVal : ∀ (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime] (R' : Subalgebra k K'), R' ∈ spec D.c.A →
        (∀ a : D.c.A, (a : K') ∈ nonUnitsIn R' ↔ D.c.fch.ι a ∈ u) →
        ∀ W : ValuationSubring (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))), IsDiscreteValuationRing W →
          (∀ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀), y ∉ u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg) →
            algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) x / algebraMap _ _ y ∈ W) →
          (∀ x ∈ u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg), W.valuation (algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) x) < 1) →
          (∀ h ∈ R', T h ∈ W) ∧ ∀ i ∈ D.c.C.xs, W.valuation (T ((D.c.xA i : D.c.A) : K')) =
            W.valuation (algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.c.C.coord i))))))
    (hreg : ∀ (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime],
      IsRegularLocalRing (Localization.AtPrime (u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg))))
    (h : K') (hh : h ∈ D.c.A) (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime] :
    ∃ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀),
      y ∉ u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg) ∧ T h * algebraMap _ _ y = algebraMap _ _ x := by
  have hRL := hreg u
  have hN : IsNoetherianRing (Localization.AtPrime (u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg))) := hRL.toIsNoetherian
  have hIC : IsIntegrallyClosed (Localization.AtPrime (u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg))) :=
    Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing _
  exact exists_mul_eq_of_forall_dvr_dominating_localizationAtPrime _ (T h) (fun W hW h1 h2 => (hVal u (localizationAt D.c.A (chartPrime D u)) ⟨chartPrime D u, inferInstance, rfl⟩
    (mem_nonUnitsIn_localizationAt_chartPrime_iff D u) W hW h1 h2).1 h (Algebra.subset_adjoin (Or.inl hh)))

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.chartMap_coord_ne_zero_and_exists_unit_ratio [IsNoetherianRing k] (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) {S₁ : Type u} [CommRing S₁]
    (G₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p D.B N S₁) (g₀ : S₁)
    (hg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial G₀ g₀ = 1) [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))]
    (T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))
    (hψ : ∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a → T (algebraMap K K' (a : K)) =
        algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ψ sB))))
    (hv : ∀ a, T (X'.v a) = algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.B.v a)))))
    (hVal : ∀ (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime] (R' : Subalgebra k K'), R' ∈ spec D.c.A →
        (∀ a : D.c.A, (a : K') ∈ nonUnitsIn R' ↔ D.c.fch.ι a ∈ u) →
        ∀ W : ValuationSubring (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))), IsDiscreteValuationRing W →
          (∀ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀), y ∉ u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg) →
            algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) x / algebraMap _ _ y ∈ W) →
          (∀ x ∈ u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg), W.valuation (algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) x) < 1) →
          (∀ h ∈ R', T h ∈ W) ∧ ∀ i ∈ D.c.C.xs, W.valuation (T ((D.c.xA i : D.c.A) : K')) =
            W.valuation (algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.c.C.coord i))))))
    (hreg : ∀ (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime],
      IsRegularLocalRing (Localization.AtPrime (u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg))))
    (i : Fin D.c.n) (hi : i ∈ D.c.C.xs) :
    algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.c.C.coord i))) ≠ 0 ∧
      ∀ (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime], ∃ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀),
        y ∉ u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg) ∧ x ∉ u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg) ∧
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg y ∧
        T ((D.c.xA i : D.c.A) : K') * algebraMap _ _ y =
          algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.c.C.coord i)))) *
            algebraMap _ _ x := by
  have hσA := coordinate_ne_zero_of_mem_logCoords D i hi
  have hσ : ((D.c.xA i : D.c.A) : K') ≠ 0 := fun h => hσA (Subtype.ext h)
  have hθι : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
      (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.c.C.coord i))))) = D.c.fch.ι (D.c.xA i) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway_algebraMap_mk, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial_chartMap, D.c.hx]
  have hι0 : algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
      (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.c.C.coord i))) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hθι
    have h1 : (1 : D.c.S ⧸ Ideal.span {D.c.C.definingEquation p}) = 0 := toQuotient_mul_cancel_left_of_ne_zero D hσA (by rw [← hθι, zero_mul, zero_mul])
    have := D.dom
    have hnt : Nontrivial D.c.S := (Ideal.Quotient.mk (Ideal.span {(p : D.c.S)})).domain_nontrivial
    exact one_ne_zero (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSectionFraction.toQuotient_injective D.c (a₁ := 1) (a₂ := 0) (by rw [map_one, map_zero, h1]))
  refine ⟨hι0, fun u _ => ?_⟩
  have hRL := hreg u
  have hN : IsNoetherianRing (Localization.AtPrime (u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg))) := hRL.toIsNoetherian
  have hIC : IsIntegrallyClosed (Localization.AtPrime (u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg))) :=
    Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing _
  have hTσ : T ((D.c.xA i : D.c.A) : K') ≠ 0 := (map_ne_zero_iff _ T.injective).mpr hσ
  have hιF : algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))
      (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
        (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.c.C.coord i)))) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hι0
  have hWall : ∀ W : ValuationSubring (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))),
      IsDiscreteValuationRing W →
      (∀ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀), y ∉ u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg) →
        algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) x / algebraMap _ _ y ∈ W) →
      (∀ x ∈ u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg), W.valuation (algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) x) < 1) →
      T ((D.c.xA i : D.c.A) : K') / algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
        (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.c.C.coord i)))) ∈ W ∧
      (T ((D.c.xA i : D.c.A) : K') / algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
        (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.c.C.coord i)))))⁻¹ ∈ W := by
    intro W hW h1 h2
    have he := (hVal u (localizationAt D.c.A (chartPrime D u)) ⟨chartPrime D u, inferInstance, rfl⟩ (mem_nonUnitsIn_localizationAt_chartPrime_iff D u) W hW h1 h2).2 i hi
    have hv0 : W.valuation (algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))
        (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.c.C.coord i))))) ≠ 0 := (Valuation.ne_zero_iff _).mpr hιF
    have h1' : W.valuation (T ((D.c.xA i : D.c.A) : K') / algebraMap _ _ (algebraMap _
        (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
        (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.c.C.coord i))))) = 1 := by
      rw [map_div₀, he, div_self hv0]
    refine ⟨(W.valuation_le_one_iff _).mp h1'.le, (W.valuation_le_one_iff _).mp ?_⟩
    rw [map_inv₀, h1', inv_one]
  obtain ⟨y₂, x₂, hx₂, hy₂, hMulEq⟩ := exists_mul_eq_mul_not_mem_of_forall_dvr (u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg)) _ _ hTσ hιF hWall
  refine ⟨y₂, x₂, hx₂, hy₂, ?_, hMulEq⟩
  have hc := zeroSectionAway_eq_toQuotient_mul_of_lift_mul_eq D G₀ g₀ hg T hψ hv (D.c.xA i) _ x₂ (by rw [hMulEq, map_mul])
  rw [map_mul, hθι] at hc
  exact toQuotient_mul_cancel_left_of_ne_zero D hσA hc

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime
