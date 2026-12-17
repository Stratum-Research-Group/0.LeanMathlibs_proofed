import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.ConstantCoeffQuotientMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.WindowData
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient

universe u

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.existsWindowMapOfWindowData (Λ : Type u) [CommRing Λ] (p : ℕ) [Fact p.Prime] {m : ℕ} (t : Fin m → Λ) : ExistsWindowMapOfWindowData Λ p t := by
  intro K K' _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp R D j₁ τ₁ W hL hD
  obtain ⟨τB, ρ, ιB, h, s0, a0, r, gen, num, numx, hBaseLift, hπB, hρ, hFF0, hcc0, ht, hker, hA0, hA0f, hs0, ha0, hs0n, hgen,
    hnum, hbd0, hx⟩ := W
  have hπ : Vp.v (∏ i, τB i ^ D.cB.C.α i) < 1 := hBaseLift.2.2
  set ι0 := evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι ιB (∏ i, τB i ^ D.cB.C.α i) h hFF0 (fun a => j₁ (D.B.v a)) with hι0
  have hk : ∀ c : Λ, ∃ x, evalToField D x = algebraMap Λ K' c := fun c =>
    ⟨MvPolynomial.C (algebraMap Λ D.cB.A c), by
      simp only [evalToField, MvPolynomial.eval₂Hom_C]; rw [IsScalarTower.algebraMap_apply Λ K K']; rfl⟩
  obtain ⟨κA, hκA⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.exists_adjoin_ringHom_mul_pow_eq Vp (∏ i, τB i ^ D.cB.C.α i) h (evalToField D) ι0 hk hker hA0 hA0f s0 num (fun i => ((gen i : D.c.A) : K')) a0 hπ ha0
    hs0 hnum (fun ε ψ g hψ hg => hs0n ε ψ hψ g hg) (fun i ε ψ g hψ hg => hbd0 i ε ψ hψ g hg)
  let κ1 : D.c.A →+* _ := κA.comp (Subalgebra.inclusion (le_of_eq hgen)).toRingHom
  have hκ1 : ∀ (y : D.c.A) a d, (y : K') * evalToField D s0 ^ d = evalToField D a → κ1 y * ι0 s0 ^ d = ι0 a :=
    fun y a d hy => hκA (Subalgebra.inclusion (le_of_eq hgen) y) a d hy
  have hccPhi : MvPowerSeries.constantCoeff (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h) = j₁ D.B.L.v * j₁ (D.c.C.definingEquation p) := by
    rw [← hFF0, hcc0, D.B.L.map_equation_eq_unit_mul, map_mul]
  have hsp : Ideal.span {j₁ (D.c.C.definingEquation p)} = Ideal.span {MvPowerSeries.constantCoeff (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)} := by
    rw [hccPhi, Ideal.span_singleton_mul_left_unit (D.B.L.v_unit.map j₁)]
  have hd : IsDistinguished Vp (MvPowerSeries.constantCoeff (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) := by
    rw [← NewtonApproximation.constantCoeffAlgHom_apply]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.isDistinguished_map_distinguishedPowerSeries Vp (∏ i, τB i ^ D.cB.C.α i) h hπ _
  let jb : (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p}) →+* WittVector p O ⧸ Ideal.span {MvPowerSeries.constantCoeff (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)} :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp j₁) fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem, ← hsp]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hjb : ∀ s, jb (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (j₁ s) := fun _ => rfl
  have hev : ∀ x, ∃ a' : D.c.A, (a' : K') = evalToField D x ∧ jb (D.c.fch.ι a') = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.constantCoeffQuotientMap (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h) (ι0 x) := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨sB, hsB⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι a)
      obtain ⟨a', h1, h2⟩ := D.hΦ a sB hsB
      refine ⟨a', by rw [h1]; simp [evalToField], ?_⟩
      rw [h2, hjb, hι0, evalToPowerSeriesQuotient, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, ← hsB, Ideal.Quotient.lift_mk,
        RingHom.comp_apply, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.constantCoeffQuotientMap_mk, hcc0]
    | add x y hx hy =>
      obtain ⟨a, h1, h2⟩ := hx; obtain ⟨b, h3, h4⟩ := hy
      exact ⟨a + b, by rw [map_add, ← h1, ← h3]; rfl, by rw [map_add, map_add, map_add, map_add, h2, h4]⟩
    | mul_X x i hx =>
      obtain ⟨a, h1, h2⟩ := hx; obtain ⟨b, h3, h4⟩ := D.hv i
      refine ⟨a * b, by rw [map_mul, ← h1, Subalgebra.coe_mul, h3]; simp [evalToField], ?_⟩
      rw [map_mul, map_mul, map_mul, map_mul, h2, h4, hjb, hι0, evalToPowerSeriesQuotient, MvPolynomial.eval₂Hom_X', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.constantCoeffQuotientMap_mk]
      simp
  have hdom := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp _ hd).2.1
  have hy : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.constantCoeffQuotientMap (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h) (ι0 s0) ≠ 0 := by
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (ι0 s0)
    have h1 := hs0n 0 (NewtonApproximation.constantCoeffAlgHom _) (NewtonApproximation.isOpenUnitBallPoint_constantCoeffAlgHom Vp _) g hg
    rw [NewtonApproximation.constantCoeffAlgHom_apply, NewtonApproximation.constantCoeffAlgHom_apply] at h1
    rw [← hg, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.constantCoeffQuotientMap_mk, Ne, Ideal.Quotient.eq_zero_iff_mem, ← (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd).2.2.2.2.1, h1]
    exact fun h0 => ha0 (Vp.eq_zero _ h0)
  have hA : ∀ y : D.c.A, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.constantCoeffQuotientMap (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h) (κ1 y) = jb (D.c.fch.ι y) := by
    intro y
    obtain ⟨d, a, hda⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.exists_mul_pow_eq_of_mem_adjoin (evalToField D) hk s0 num (fun i => ((gen i : D.c.A) : K')) hnum (y := (y : K'))
      (by rw [← hgen]; exact y.2)
    obtain ⟨s', h1, h2⟩ := hev s0
    obtain ⟨a', h3, h4⟩ := hev a
    have e1 : y * s' ^ d = a' := Subtype.ext (by rw [h3, ← hda, ← h1]; simp)
    have e2 := congrArg (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.constantCoeffQuotientMap (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) (hκ1 y a d hda)
    rw [map_mul, map_pow, ← h4, ← e1, map_mul, map_mul, map_pow, map_pow, h2] at e2
    exact mul_right_cancel₀ (pow_ne_zero d hy) e2
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.exists_map_monomial_eq_teichmuller_mul hL
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.isAdicComplete_map_idealOfConstAndVars Vp (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h) hd _ hL.2.1 hL.2.2
  obtain ⟨ψ, hψ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.exists_extend_of_isAdicComplete D.c ((WeightedFiltrationFrobeniusLift.idealOfConstAndVars _ (WittVector.teichmuller p (∏ i, τ₁ i ^ D.c.C.α i))).map
      (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h}))) κ1 (by
    obtain ⟨g, hg, hc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.exists_mk_eq_of_constantCoeffQuotientMap_eq ((hA _).trans (by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.toQuotient_prod_pow_eq_mk_monomial, hjb]))
    rw [← hg]; exact Ideal.mem_map_of_mem _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.mem_idealOfConstAndVars_of_constantCoeff_eq_mul (hc.trans hw)))
  let κ : D.c.S →+* _ := ψ.comp (Ideal.Quotient.mk _)
  have hκ : ∀ (y : D.c.A) s, Ideal.Quotient.mk _ s = D.c.fch.ι y → κ s = κ1 y := fun y s hs => by
    rw [← hψ, ← hs]; rfl
  have hFF : κ (D.c.C.definingEquation p) = 0 := by
    show ψ (Ideal.Quotient.mk _ _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  have hcc : ∀ s, ∃ g, Ideal.Quotient.mk _ g = κ s ∧ MvPowerSeries.constantCoeff g = j₁ s := by
    intro s
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.exists_mk_eq_of_constantCoeffQuotientMap_eq ?_
    have hO := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartLiftOfUntiltPoint.isAdicComplete_span_teichmuller Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hd _ hL.2.1 hL.2.2).toIsHausdorff
    rw [← sub_eq_zero]
    refine hO.haus _ fun k => ?_
    obtain ⟨y, z, hz⟩ := (D.c.fch.modπ k).1 s
    have e1 : Ideal.Quotient.mk _ s = D.c.fch.ι y + D.c.fch.ι (∏ i, D.c.xA i ^ D.c.C.α i) ^ k * Ideal.Quotient.mk _ z := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.toQuotient_prod_pow_eq_mk_monomial, ← map_pow, ← map_mul, ← hz]; ring
    have e2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.constantCoeffQuotientMap (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h) (κ s) - Ideal.Quotient.mk _ (j₁ s) =
        jb (D.c.fch.ι (∏ i, D.c.xA i ^ D.c.C.α i)) ^ k * (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.constantCoeffQuotientMap (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h) (κ z) - jb (Ideal.Quotient.mk _ z)) := by
      rw [← hjb s, show κ s = ψ (Ideal.Quotient.mk _ s) from rfl, e1]
      simp only [map_add, map_mul, map_pow ψ, map_pow jb, map_pow (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.constantCoeffQuotientMap (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)), hψ, hA]
      show _ = _ * (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.constantCoeffQuotientMap (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h) (ψ (Ideal.Quotient.mk _ z)) - _)
      ring
    rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top, e2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.toQuotient_prod_pow_eq_mk_monomial, hjb, hw, map_mul, mul_pow, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k)
  have hbd : ∀ i ∈ D.c.C.xs, ∀ (ε : Fin (D.cB.n + l) → O)
      (ψ : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O) g,
      IsOpenUnitBallPoint Vp ε ψ → Ideal.Quotient.mk _ g = κ (D.c.C.coord i) →
      untiltNorm Vp (ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) (ψ g) ≤ Vp.v (τ₁ i) := by
    intro i hi ε ψ g hψ hg
    obtain ⟨heq, hnorm⟩ := hx i hi
    have hc1 := hκ1 (D.c.xA i) (numx i) 1 (by rw [pow_one]; exact heq)
    obtain ⟨g0, hg0⟩ := Ideal.Quotient.mk_surjective (ι0 s0)
    rw [pow_one, ← hκ _ _ (D.c.hx i).symm, ← hg, ← hg0, ← map_mul] at hc1
    have hr := hnorm ε ψ hψ _ hc1
    rw [map_mul, (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.isDistinguished_map_distinguishedPowerSeries Vp (∏ i, τB i ^ D.cB.C.α i) h hπ ψ)).2.1, hs0n ε ψ hψ g0 hg0] at hr
    exact le_of_eq (mul_right_cancel₀ (fun h0 => ha0 (Vp.eq_zero _ h0)) hr)
  exact ⟨κ, hFF, hcc, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.exists_mk_coord_eq_add_logFactor_mul Vp D.c.C j₁ τ₁ (∏ i, τB i ^ D.cB.C.α i) h κ hπ hL hsp hFF hcc hbd,
    fun y s hs a d hy => by rw [hκ y s hs]; exact hκ1 y a d hy⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
