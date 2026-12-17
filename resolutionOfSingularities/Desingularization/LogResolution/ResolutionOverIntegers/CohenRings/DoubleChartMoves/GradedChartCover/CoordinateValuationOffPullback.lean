import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ChartLiftSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalPolydiscChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ValuationLiftHypotheses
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

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {mt : ℕ} {t : Fin mt → k} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {N : ℕ} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'}
  {V : PointSpace k K'} {R : Subalgebra k K'}

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.map_mem_and_valuation_coordinate_eq_of_one_not_mem_pullback [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φ : k →+* k}
    (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sb t φ) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsWittLiftOfUntiltPoint.{u}) (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsTubePointOfChartLift k p κ red sb t φ)
    (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsOpenMoveOfWittLift k p κ red sb t φ) (hnv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety k)
    [FaithfulSMul k K'] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (hN1 : 1 ≤ N) (hB : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N))
    (hAC : MonicPolynomialsHaveRoots Vp) (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ) (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.StandingHypotheses p F₀ X' V Vp N)
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (S₁ : Type u) [CommRing S₁] (G₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p D.B N S₁) (g₀ : S₁)
    (hg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial G₀ g₀ = 1) [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))]
    (T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))
    (hψ : ∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a → T (algebraMap K K' (a : K)) =
        algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ψ sB))))
    (hv : ∀ a, T (X'.v a) = algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.B.v a)))))
    (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime] (R' : Subalgebra k K') (hR' : R' ∈ spec D.c.A)
    (hcorr : ∀ a : D.c.A, (a : K') ∈ nonUnitsIn R' ↔ D.c.fch.ι a ∈ u)
    (W : ValuationSubring (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))))
    (hWd : IsDiscreteValuationRing W)
    (hW1 : ∀ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀), y ∉ u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg) →
      algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) x / algebraMap _ _ y ∈ W)
    (hW2 : ∀ x ∈ u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway G₀ g₀ hg),
      W.valuation (algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) x) < 1)
    (hZ : (1 : K') ∉ pullback X'.F.X X'.F.π R') :
    (∀ h ∈ R', T h ∈ W) ∧ ∀ i ∈ D.c.C.xs, W.valuation (T ((D.c.xA i : D.c.A) : K')) =
      W.valuation (algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
        (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.c.C.coord i))))) := by
  classical
  have hinjE : Function.Injective (algebraMap (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
      (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))) := IsFractionRing.injective _ _
  have := hW.charZero
  have := hW.noeth
  have : CharZero K' := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k K')
  have : FaithfulSMul k K := (faithfulSMul_iff_algebraMap_injective k K).2 (Function.Injective.of_comp
    (f := algebraMap K K') (by
      rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]; exact FaithfulSMul.algebraMap_injective k K'))
  have : CharZero (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) :=
    (RingHom.charZero_iff T.injective).1 inferInstance
  obtain ⟨v, hv'⟩ := exists_real_valuation_isEquiv W hWd
  let ℓ : S₁ →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) :=
    (algebraMap (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) _).comp
      ((algebraMap (S₁ ⧸ Ideal.span {G₀.FFn}) _).comp (Ideal.Quotient.mk (Ideal.span {G₀.FFn})))
  have hlt : ∀ z, v (ℓ z) < 1 ↔ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial G₀ z ∈ u := fun z =>
    (lt_one_iff_valuation_lt_one hv' (ℓ z)).trans ((valuation_algebraMap_lt_one_iff_mem hinjE hW1 hW2
      (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) z))).trans (by rw [Ideal.mem_comap, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionAway_algebraMap_mk]))
  have hle : ∀ z, v (ℓ z) ≤ 1 := fun z => (le_one_iff_mem hv' _).2 (algebraMap_mem_of_forall_div_mem hW1 _)
  have hsc : ∀ R₂ ∈ spec D.c.A, ∀ i, algebraMap k K' (t i) ∈ pullback X'.F.X X'.F.π R₂ := by
    intro R₂ hR₂ i
    obtain ⟨Wm, ⟨Jm, -, hWJ⟩, hVW⟩ := hS.2.2.2
    subst hWJ
    obtain ⟨R₀, hR₀, hd₀⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.exists_dominates_of_mem_normalizedBlowup (hVW.1 (D.c.sub hR₂))
    exact Submodule.subset_span ⟨R₀, hR₀, hd₀,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing k) F₀.algebraMap_mem_boundaryIdeal X' R₀ hR₀ i⟩
  obtain ⟨ξ, η₁, hξ, hη₀⟩ := exists_untiltRing_hom_untiltRingNorm_eq hW hAC hF1 D.c hsc G₀ (fun z => v (ℓ z))
    ⟨(congrArg v ℓ.map_zero).trans v.map_zero, (congrArg v ℓ.map_one).trans v.map_one,
      fun x y => (congrArg v (ℓ.map_mul x y)).trans (v.map_mul _ _),
      fun x y => (congrArg v (ℓ.map_add x y)).trans_le (v.map_add _ _)⟩ hle (fun z hz => by
      obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hz
      rw [hlt, map_add, map_mul, map_mul, map_natCast, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial_chartMap]
      have h1 := prime_mem_of_one_not_mem_pullback D u R' hR' hcorr hZ
      rw [map_natCast] at h1
      exact u.add_mem (u.mul_mem_left _ h1) (u.mul_mem_left _ (monomial_mem_of_one_not_mem_pullback D u R' hR' hcorr hZ)))
  have hC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp ξ hξ
  have : IsDomain (UntiltRing Vp ξ) := hC.2.1
  have hFF0 : ℓ G₀.FFn = 0 := by
    simp only [ℓ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  let η₂ : S₁ →+* UntiltField Vp ξ := (algebraMap (UntiltRing Vp ξ) (UntiltField Vp ξ)).comp η₁
  have hη₂ : ∀ z, untiltFieldNorm Vp ξ (η₂ z) = v (ℓ z) := fun z => by rw [← hη₀, ← hC.2.2.2.2.2.1]; rfl
  have hz0 : ∀ z, η₂ z = 0 ↔ ℓ z = 0 := fun z => by rw [← hC.2.2.2.2.1, hη₂, valuation_eq_zero_iff]
  let η₃ : S₁ ⧸ Ideal.span {G₀.FFn} →+* UntiltField Vp ξ := Ideal.Quotient.lift _ η₂ (fun x hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul, (hz0 _).2 hFF0, mul_zero])
  obtain ⟨η, hη, hη'⟩ := exists_ringHom_extend_of_norm_eq (E := Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
    (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀) η₃ (untiltFieldNorm Vp ξ) hC.2.2.1 hC.2.2.2.2.1 v (fun q => by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact hη₂ z)
  have hη₁ : ∀ z, algebraMap (UntiltRing Vp ξ) (UntiltField Vp ξ) (η₁ z) = (η.comp ℓ) z := fun z =>
    (hη' (Ideal.Quotient.mk _ z)).symm
  obtain ⟨τ, β, J, hJt, hJb, hJmk⟩ := hL p O Vp hAC D.c.C D.cB.C D.B N G₀ ξ hξ η₁
  have hnorm : ∀ z, untiltNorm Vp ξ (J z) = v (ℓ z) := fun z => by
    rw [← untiltFieldNorm_algebraMap_mk Vp hξ, hJmk, hη₁, RingHom.comp_apply, hη]
  have hτ : ∀ i, Vp.v (τ i) = v (ℓ (G₀.ι₁ (D.c.C.coord i))) := fun i => by rw [← untiltNorm_teichmuller Vp hξ, ← hJt, hnorm]
  have hβ : ∀ b, Vp.v (β b) < 1 := fun b => by
    rw [← untiltNorm_teichmuller Vp hξ, ← hJb, hnorm, hlt, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial_polydiscVar]
    exact u.zero_mem
  have hFF : ℓ G₀.FFn = 0 := hFF0
  have hxα : ℓ (G₀.ι₁ (∏ i, D.c.C.coord i ^ D.c.C.α i)) ≠ 0 := map_chartMap_monomial_ne_zero (C := D.c.C) G₀ ℓ hFF
  have hprod : Vp.v (∏ i, τ i ^ D.c.C.α i) = v (ℓ (G₀.ι₁ (∏ i, D.c.C.coord i ^ D.c.C.α i))) := by
    simp only [map_prod, map_pow, hτ]
  have hlift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp D.c.C (J.comp G₀.ι₁) τ := by
    refine ⟨fun i _ => ⟨1, isUnit_one, by rw [mul_one, RingHom.comp_apply, hJt]⟩, fun h0 => ?_, ?_⟩
    · have h1 : v (ℓ (G₀.ι₁ (∏ i, D.c.C.coord i ^ D.c.C.α i))) = 0 := by rw [← hprod, h0, map_zero]
      exact hxα ((valuation_eq_zero_iff _).1 h1)
    · rw [hprod, hlt, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial_chartMap]
      exact monomial_mem_of_one_not_mem_pullback D u R' hR' hcorr hZ
  have hdist : IsDistinguished Vp ((J.comp G₀.ι₁) (D.c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp D.c.n D.c.S D.c.C _ τ hlift
  have hres : ∀ s, Vp.v (WittVector.constantCoeff ((J.comp G₀.ι₁) s)) < 1 ↔ Ideal.Quotient.mk _ s ∈ u := fun s => by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.norm_lt_one_iff_valuation_constantCoeff_lt_one hξ, RingHom.comp_apply, hnorm, hlt, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial_chartMap]
  obtain ⟨P, hPt, hPl, hPc⟩ := hP hW K K' F₀ N X' V O Vp hS D.c u R' hR' hcorr _ τ hlift hdist hres
  have hJFF : J G₀.FFn ∈ Ideal.span {ξ} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hJmk]
    apply IsFractionRing.injective (UntiltRing Vp ξ) (UntiltField Vp ξ)
    rw [hη₁, map_zero, RingHom.comp_apply, hFF, map_zero]
  obtain ⟨Q, -, hQv, hMove⟩ := hQ hW K K' F₀ N X' V O Vp hN1 hB hAC hS R D S₁ G₀ ξ hξ J β τ hβ hJb hJFF hJt
    P hPt hPl (η.comp T)
    (fun a sB hsB => by rw [hJmk, hη₁]; simp only [RingHom.comp_apply]; rw [hψ a sB hsB]; rfl)
    (fun a => by rw [hJmk, hη₁]; simp only [RingHom.comp_apply]; rw [hv a]; rfl)
  obtain ⟨hSnc, -, hEq, Wm, hWm, hVW⟩ := hS
  obtain ⟨R'', hR''V, hsame, hmono⟩ := hEq.2 P hPt Q hMove
  have hWv : IsNormalVariety Wm := by
    obtain ⟨Jm, hJm, rfl⟩ := hWm
    exact (hnv K' l X'.F X'.F.X Jm X'.F.var X'.F.inv hJm.1 hJm.2.1).1
  have e : R'' = R' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.eq_of_isCenter_of_isCenter (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) hWv P (hVW.1 hR''V) (hVW.1 (D.c.sub hR')) hsame.1 hPc
  subst e
  have hQvT : ∀ h, Q.seminorm h = (v (T h) : ℝ) := fun h => by rw [hQv, RingHom.comp_apply, hη]
  refine ⟨fun h hh => ?_, fun i hi => ?_⟩
  · have h1 := (hsame.2.1.2 h hh).1
    rw [hQvT] at h1
    exact (le_one_iff_mem hv' _).1 (by exact_mod_cast h1)
  · have hne : ((D.c.xA i : D.c.A) : K') ≠ 0 := fun h => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime.coordinate_ne_zero_of_mem_logCoords D i hi (Subtype.ext h)
    have hm := hmono _ (coordinate_mem_boundaryMonoid D R'' hR' i hi hne)
    have hPv := seminorm_apply_eq_of_isChartLift D.c (AlgHom.id k K') P _ τ hPl (D.c.xA i) (D.c.C.coord i) (D.c.hx i).symm (τ i) (by rw [RingHom.comp_apply, hJt])
    rw [hQvT] at hm
    have h2 : (v (T ((D.c.xA i : D.c.A) : K')) : ℝ) = (Vp.v (τ i) : ℝ) := hm.trans hPv
    rw [hτ i] at h2
    exact (valuation_eq_iff_of_isEquiv hv' _ _).1 (by exact_mod_cast h2)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation
