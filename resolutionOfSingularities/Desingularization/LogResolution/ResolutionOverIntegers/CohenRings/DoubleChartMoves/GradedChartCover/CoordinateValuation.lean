import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.RealValuationExtension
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

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.valuation_eq_one_of_mem_of_inv_mem {L : Type u} [Field L] {W : ValuationSubring L} {y : L} (h0 : y ≠ 0) (hy : y ∈ W)
    (hi : y⁻¹ ∈ W) : W.valuation y = 1 :=
  (W.valuation_eq_one_iff ⟨y, hy⟩).mp (IsUnit.of_mul_eq_one (⟨_, hi⟩ : W) (Subtype.ext (mul_inv_cancel₀ h0)))

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {mt : ℕ} {t : Fin mt → k} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {N : ℕ} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'}
  {V : PointSpace k K'} {R : Subalgebra k K'}

set_option maxHeartbeats 1000000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.exists_algebraMap_eq_of_mem_adjoin (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) {S₁ : Type u} [CommRing S₁] (G₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p D.B N S₁) (g₀ : S₁)
    [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))]
    (T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))
    (hψ : ∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a → T (algebraMap K K' (a : K)) =
        algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ψ sB))))
    (hv : ∀ a, T (X'.v a) = algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.B.v a))))) :
    ∀ a ∈ Algebra.adjoin k ((algebraMap K K' '' (D.cB.A : Set K)) ∪ Set.range X'.v),
      ∃ x : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀), T a = algebraMap _ _ x := by
  have hA : ∀ y ∈ D.cB.A, ∃ x : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀),
      T (algebraMap K K' y) = algebraMap _ _ x := by
    intro y hy
    obtain ⟨sB, hsB⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι ⟨y, hy⟩)
    exact ⟨_, hψ _ sB hsB⟩
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨y, hy, rfl⟩ | ⟨b, rfl⟩
    · exact hA y hy
    · rw [hv b]; exact ⟨_, rfl⟩
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply k K K' r]
    exact hA _ (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a * b, by rw [map_mul, ha, hb, map_mul]⟩

set_option maxHeartbeats 1000000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.map_mem_valuationSubring_of_eq_div [IsNoetherianRing k] (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) {S₁ : Type u} [CommRing S₁] (G₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p D.B N S₁) (g₀ : S₁)
    (hg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial G₀ g₀ = 1) [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))]
    (T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))
    (hψ : ∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a → T (algebraMap K K' (a : K)) =
        algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ψ sB))))
    (hv : ∀ a, T (X'.v a) = algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.B.v a)))))
    (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime] (R' : Subalgebra k K')
    (hcorr : ∀ a : D.c.A, (a : K') ∈ nonUnitsIn R' ↔ D.c.fch.ι a ∈ u)
    (W : ValuationSubring (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))))
    (hW1 : ∀ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀), y ∉ u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg) →
      algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) x / algebraMap _ _ y ∈ W)
    (hden : ∀ h ∈ R', ∃ a ∈ Algebra.adjoin k ((algebraMap K K' '' (D.cB.A : Set K)) ∪ Set.range X'.v),
      ∃ s ∈ Algebra.adjoin k ((algebraMap K K' '' (D.cB.A : Set K)) ∪ Set.range X'.v), IsUnitIn R' s ∧ h = a / s) :
    ∀ h ∈ R', T h ∈ W := by
  intro h hh
  obtain ⟨a, ha, s, hs, hU, rfl⟩ := hden h hh
  obtain ⟨xa, hxa⟩ := exists_algebraMap_eq_of_mem_adjoin D G₀ g₀ T hψ hv a ha
  obtain ⟨xs, hxs⟩ := exists_algebraMap_eq_of_mem_adjoin D G₀ g₀ T hψ hv s hs
  have hsA : s ∈ D.c.A := by
    refine (Algebra.adjoin_le ?_ : _ ≤ D.c.A) hs
    rintro _ (⟨y, hy, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨sB, hsB⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι ⟨y, hy⟩)
      obtain ⟨a', h1, -⟩ := D.hΦ _ sB hsB
      exact h1 ▸ a'.2
    · obtain ⟨a', h1, -⟩ := D.hv b
      exact h1 ▸ a'.2
  have hc := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.zeroSectionAway_eq_toQuotient_mul_of_lift_mul_eq D G₀ g₀ hg T hψ hv ⟨s, hsA⟩ xs 1 (by rw [map_one, mul_one]; exact hxs)
  rw [map_one, mul_one] at hc
  have hxq : xs ∉ u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg) := by
    intro hm
    rw [Ideal.mem_comap, hc, ← hcorr] at hm
    exact hm.2 hU
  rw [map_div₀, hxa, hxs]
  exact hW1 xa xs hxq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.isUnitIn_coordinate_of_one_mem_pullback (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (R' : Subalgebra k K') (hR' : R' ∈ spec D.c.A)
    (hZ : (1 : K') ∈ pullback X'.F.X X'.F.π R') (i : Fin D.c.n) (hi : i ∈ D.c.C.xs) :
    IsUnitIn R' ((D.c.xA i : D.c.A) : K') := by
  have hAR : D.c.A ≤ R' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.le_of_mem_spec hR'
  rw [D.c.pi R' hR'] at hZ
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hZ
  have hr' : (r : K') * (((∏ j, D.c.xA j ^ D.c.C.α j : D.c.A)) : K') = 1 := hr
  have hm0 : (((∏ j, D.c.xA j ^ D.c.C.α j : D.c.A)) : K') ≠ 0 := right_ne_zero_of_mul_eq_one hr'
  have hm : IsUnitIn R' (((∏ j, D.c.xA j ^ D.c.C.α j : D.c.A)) : K') :=
    ⟨hAR (∏ j, D.c.xA j ^ D.c.C.α j).2, hm0, by rw [← eq_inv_of_mul_eq_one_left hr']; exact r.2⟩
  obtain ⟨d, hd⟩ : D.c.xA i ∣ ∏ j, D.c.xA j ^ D.c.C.α j :=
    (dvd_pow_self _ (by have := D.c.C.α_pos i hi; omega)).trans
      (Finset.dvd_prod_of_mem (fun j => D.c.xA j ^ D.c.C.α j) (Finset.mem_univ i))
  have hmt : (((∏ j, D.c.xA j ^ D.c.C.α j : D.c.A)) : K') =
      ((d : D.c.A) : K') * ((D.c.xA i : D.c.A) : K') := by
    rw [hd, Subalgebra.coe_mul, mul_comm]
  rw [hmt] at hm
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnitIn_of_mul_isUnitIn_right hm (hAR d.2) (hAR (D.c.xA i).2)

set_option maxHeartbeats 1000000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.valuation_map_coordinate_eq_of_one_mem_pullback (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) {S₁ : Type u} [CommRing S₁] (G₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p D.B N S₁) (g₀ : S₁)
    (hg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial G₀ g₀ = 1) [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))]
    (T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))
    (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime] (R' : Subalgebra k K') (hR' : R' ∈ spec D.c.A)
    (hcorr : ∀ a : D.c.A, (a : K') ∈ nonUnitsIn R' ↔ D.c.fch.ι a ∈ u)
    (W : ValuationSubring (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))))
    (hW1 : ∀ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀), y ∉ u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg) →
      algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) x / algebraMap _ _ y ∈ W)
    (hin : ∀ h ∈ R', T h ∈ W) (hZ : (1 : K') ∈ pullback X'.F.X X'.F.π R') (i : Fin D.c.n) (hi : i ∈ D.c.C.xs) :
    W.valuation (T ((D.c.xA i : D.c.A) : K')) =
      W.valuation (algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
        (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.c.C.coord i))))) := by
  have hU := isUnitIn_coordinate_of_one_mem_pullback D R' hR' hZ i hi
  have hx : algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
      (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.c.C.coord i))) ∉ u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg) := by
    rw [Ideal.mem_comap, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway_algebraMap_mk, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial_chartMap, ← D.c.hx, ← hcorr]
    exact fun h => h.2 hU
  rw [valuation_algebraMap_eq_one_of_not_mem (IsFractionRing.injective _ _) hW1 _ hx]
  refine valuation_eq_one_of_mem_of_inv_mem ((map_ne_zero_iff _ T.injective).2 hU.2.1) (hin _ hU.1) ?_
  rw [← map_inv₀]
  exact hin _ hU.2.2

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation
