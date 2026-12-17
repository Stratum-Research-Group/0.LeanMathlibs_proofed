import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.DvrDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.LiftToFractionField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartAdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.MonomialGeneratorIdentities
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtBoundaryPrime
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.exists_eq_div_of_forall_subfield_eq_top {P K' : Type*} [CommRing P] [IsDomain P] [Field K'] (ρ : P →+* K') (hρ : Function.Injective ρ)
    (hgen : ∀ s : Subfield K', Set.range ρ ⊆ s → s = ⊤) (x : K') : ∃ a b, ρ b ≠ 0 ∧ x = ρ a / ρ b := by
  let ρe : FractionRing P →+* K' := IsFractionRing.lift hρ
  have h1 : ρe.fieldRange = ⊤ := hgen _ (by
    rintro _ ⟨y, rfl⟩
    exact ⟨algebraMap P _ y, IsFractionRing.lift_algebraMap hρ y⟩)
  have hx : x ∈ ρe.fieldRange := by rw [h1]; trivial
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := P) z
  refine ⟨a, b, (map_ne_zero_iff _ hρ).mpr (nonZeroDivisors.ne_zero hb), ?_⟩
  rw [map_div₀]
  simp only [ρe, IsFractionRing.lift_algebraMap]

section

variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {mt : ℕ} {t : Fin mt → k} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {N : ℕ} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'}
  {V : PointSpace k K'} {R : Subalgebra k K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.toQuotient_mul_cancel_left_of_ne_zero [IsNoetherianRing k] (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) {a : D.c.A} (ha : a ≠ 0)
    {x y : D.c.S ⧸ Ideal.span {D.c.C.definingEquation p}} (h : D.c.fch.ι a * x = D.c.fch.ι a * y) : x = y := by
  have : IsNoetherianRing D.c.A := isNoetherianRing_of_fg D.c.chart.1
  obtain ⟨e, he⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.exists_ringEquiv_adicCompletion_of_chartOfAffine D.c.C D.c.fch
  have hr := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.isSMulRegular_algebraMap_of_flat
    (A := AdicCompletion (Ideal.span {∏ i, D.c.xA i ^ D.c.C.α i}) D.c.A) (IsSMulRegular.of_ne_zero (M := D.c.A) ha)
  apply e.injective
  apply hr
  simp only [smul_eq_mul, ← he, ← map_mul, h]

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.zeroSectionAway_eq_toQuotient_mul_of_lift_mul_eq [IsNoetherianRing k] (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) {S₁ : Type u} [CommRing S₁] (G₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p D.B N S₁) (g₀ : S₁)
    (hg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial G₀ g₀ = 1) [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))]
    (T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))
    (hψ : ∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a → T (algebraMap K K' (a : K)) =
        algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ψ sB))))
    (hv : ∀ a, T (X'.v a) = algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.B.v a)))))
    (h : D.c.A) (x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
    (hxy : T (h : K') * algebraMap _ _ y = algebraMap _ _ x) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg x = D.c.fch.ι h * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg y := by
  let ψ' : D.cB.S →+* (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) :=
    (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))).comp
      ((Ideal.Quotient.mk (Ideal.span {G₀.FFn})).comp G₀.ψ)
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
  let tt : MvPolynomial (Fin l) D.cB.A →+* (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) :=
    MvPolynomial.eval₂Hom φ' (fun a => algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.B.v a))))
  have he : ∀ y, ∃ a' : D.c.A, (a' : K') = evalVar D.cB.A X'.v y ∧
      D.c.fch.ι a' = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg (tt y) := by
    intro y
    induction y using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨sB, hsB⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι a)
      obtain ⟨a', h1, h2⟩ := D.hΦ a sB hsB
      refine ⟨a', by rw [h1, evalVar, MvPolynomial.eval₂Hom_C]; rfl, ?_⟩
      simp only [tt, MvPolynomial.eval₂Hom_C, hφ a sB hsB, ψ', RingHom.comp_apply]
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
      simp only [tt, MvPolynomial.eval₂Hom_X']
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway_algebraMap_mk, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial_chartMap]
  have hT : T.comp (evalVar D.cB.A X'.v) = (algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))).comp tt := by
    apply MvPolynomial.ringHom_ext
    · intro a
      obtain ⟨sB, hsB⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι a)
      simp only [RingHom.comp_apply, evalVar, MvPolynomial.eval₂Hom_C, tt, hφ a sB hsB]
      exact hψ a sB hsB
    · intro a
      simp only [RingHom.comp_apply, evalVar, MvPolynomial.eval₂Hom_X', tt]
      exact hv a
  have hT' : ∀ z, T (evalVar D.cB.A X'.v z) = algebraMap _ _ (tt z) := fun z => by
    rw [← RingHom.comp_apply, hT]; rfl
  obtain ⟨a, b, hb0, hab⟩ := exists_eq_div_of_forall_subfield_eq_top (evalVar D.cB.A X'.v) (evalVar_injective D.cB.A X'.v X'.indep)
    (eq_top_of_range_evalVar_subset D.cB.A X'.v D.cB.chart.2.1 X'.gen) (h : K')
  have htb : algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) (tt b) ≠ 0 := by
    rw [← hT']; exact (map_ne_zero_iff _ T.injective).mpr hb0
  rw [hab, map_div₀, hT', hT', div_mul_eq_mul_div, div_eq_iff htb, ← map_mul, ← map_mul] at hxy
  have h3 := congrArg (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg) (IsFractionRing.injective (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) _ hxy)
  obtain ⟨a', ha1, ha2⟩ := he a
  obtain ⟨b', hb1, hb2⟩ := he b
  have hab' : a' = b' * h := Subtype.ext (by
    show (a' : K') = (b' : K') * (h : K')
    rw [ha1, hb1, hab, mul_div_cancel₀ _ hb0])
  rw [map_mul, map_mul, ← ha2, ← hb2, hab', map_mul] at h3
  refine toQuotient_mul_cancel_left_of_ne_zero D (a := b') (fun h0 => hb0 (by rw [← hb1, h0]; rfl)) ?_
  linear_combination -h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.coordinate_ne_zero_of_mem_logCoords (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (i : Fin D.c.n) (hi : i ∈ D.c.C.xs) : D.c.xA i ≠ 0 := fun h0 =>
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.generator_ne_zero D.c.C D.c.fch (Finset.prod_eq_zero (Finset.mem_univ i) (by
    rw [h0]; exact zero_pow (Nat.one_le_iff_ne_zero.1 (D.c.C.α_pos i hi))))

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime
