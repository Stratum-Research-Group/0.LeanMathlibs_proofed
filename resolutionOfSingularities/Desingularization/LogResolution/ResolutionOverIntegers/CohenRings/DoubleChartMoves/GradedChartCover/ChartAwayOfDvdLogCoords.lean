import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogLiftChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogLiftStrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LogCoordinateRemoval end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LogCoordinateRemoval
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart 

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.refinementMap_isAdicAwayCompletion {p n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (h : S) :
    (∀ (M : ℕ) (z : AdicCompletion (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h)), ∃ (s : S) (k : ℕ),
      z * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refinementMap C h h ^ k - Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refinementMap C h s ∈ (C.completionIdeal.map (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refinementMap C h)) ^ M) ∧
    ∀ (M : ℕ) (s : S), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refinementMap C h s ∈ (C.completionIdeal.map (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refinementMap C h)) ^ M → ∃ k : ℕ, h ^ k * s ∈ C.completionIdeal ^ M := by
  have e1 : C.completionIdeal.map (algebraMap S (Localization.Away h)) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.refinementIdeal C h := by
    rw [StrictLogChart.completionIdeal, Ideal.map_span, Set.image_pair, map_natCast]; rfl
  have e2 : C.completionIdeal.map (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refinementMap C h) = (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.refinementIdeal C h).map (algebraMap (Localization.Away h)
      (AdicCompletion (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h))) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refinementMap, ← Ideal.map_map, e1]
  have hfg := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refinementIdeal_fg C h
  rw [e2]
  refine ⟨fun M z => ?_, fun M s hs => ?_⟩
  · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval _ (Localization.Away h) M z)
    have h1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.sub_algebraMap_mem_of_eval_eq _ hfg z x hx.symm
    obtain ⟨k, s, hs⟩ := IsLocalization.Away.surj h x
    refine ⟨s, k, ?_⟩
    have e : z * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refinementMap C h h ^ k - Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refinementMap C h s =
        (z - algebraMap (Localization.Away h) _ x) * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refinementMap C h h ^ k := by
      simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refinementMap, RingHom.comp_apply]
      rw [← hs, map_mul, map_pow]; ring
    rw [e]; exact Ideal.mul_mem_right _ _ h1
  · have h0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.eval_eq_zero_of_mem_map_pow _ hfg _ hs
    have h1 : AdicCompletion.eval (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h) M (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refinementMap C h s) =
        Submodule.Quotient.mk (algebraMap S (Localization.Away h) s) := by
      show AdicCompletion.eval _ _ M (algebraMap (Localization.Away h) (AdicCompletion _ (Localization.Away h)) _) = _
      rw [AdicCompletion.algebraMap_apply, AdicCompletion.eval_of]; simp
    rw [h1, Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top, ← e1, ← Ideal.map_pow,
      IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers h)] at h0
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h0
    exact ⟨k, hk⟩

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime] {π : IdealSheaf k K} {V : PointSpace k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.pow_mem_piece {j : ℕ} (G : TorusGrading k K j) {d : Fin j → ℤ} {x : K} (hx : x ∈ G.pc d) (n : ℕ) : x ^ n ∈ G.pc (n • d) := by
  induction n with
  | zero => simpa using G.one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ ih hx

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.toAdjoinInv (A : Subalgebra k K) (f : K) : A →+* Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A f :=
  (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_adjoinInv A f)).toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.exists_chartAway_of_dvd_logCoords (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π V) (f : c.A) (h0 : (f : K) ≠ 0) (h : c.S)
    (hfh : Ideal.Quotient.mk _ h = c.fch.ι f) (Ud : Finset (Fin c.n)) (hUd : ∀ i ∈ Ud, c.xA i ∣ f)
    (hne : (c.C.xs \ Ud).Nonempty) :
    ∃ (S' : Type u) (_ : CommRing S') (C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p c.n S')
      (E' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartOfAffine C' (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c.A f) (Ideal.span {∏ i, toAdjoinInv c.A f (c.xA i) ^ C'.α i}))
      (θ : c.S →+* S'), C'.xs = c.C.xs \ Ud ∧ (∀ i, C'.α i = if i ∈ Ud then 0 else c.C.α i) ∧
      (∀ i, C'.coord i = θ (c.C.coord i)) ∧ C'.definingEquation p = θ (c.C.definingEquation p) ∧ C'.completionIdeal = c.C.completionIdeal.map θ ∧
      (∃ w, IsUnit w ∧ θ c.C.monomial = C'.monomial * w) ∧
      (∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a → Ideal.Quotient.mk _ (θ s) = E'.ι (toAdjoinInv c.A f a)) ∧
      IsUnit (θ h) ∧ (∀ (M : ℕ) (z : S'), ∃ (s : c.S) (n : ℕ), z * θ h ^ n - θ s ∈ (c.C.completionIdeal.map θ) ^ M) ∧
      ∀ (M : ℕ) (s : c.S), θ s ∈ (c.C.completionIdeal.map θ) ^ M → ∃ n : ℕ, h ^ n * s ∈ c.C.completionIdeal ^ M := by
  classical
  have hCN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian.{u}
  letI alg1 : Algebra c.A (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c.A f) := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInvAlgebra c.A f
  haveI : IsLocalization.Away f (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c.A f) := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isLocalization_away_adjoinInv f.2 h0
  have hinc : ∀ a, algebraMap c.A (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c.A f) a = toAdjoinInv c.A f a := fun a => rfl
  obtain ⟨E1, hE1⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.exists_refine_chartOfAffine_away hp.out hCN c.C c.fch f h hfh.symm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c.A f)
  let C1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.refine hp.out hCN c.C h
  let θ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refinementMap c.C h
  have hE : ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
      Ideal.Quotient.mk (Ideal.span {C1.definingEquation p}) (θ s) = E1.ι (toAdjoinInv c.A f a) := fun a s hs => by
    rw [← hinc, hE1, ← hs, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refinementQuotientMap_mk]
  have hEx : ∀ i, E1.ι (toAdjoinInv c.A f (c.xA i)) = Ideal.Quotient.mk _ (C1.coord i) := fun i => (hE _ _ (c.hx i).symm).symm
  have huA : ∀ i ∈ Ud, IsUnit (toAdjoinInv c.A f (c.xA i)) := fun i hi =>
    isUnit_of_dvd_unit (map_dvd (toAdjoinInv c.A f) (hUd i hi)) (IsLocalization.Away.algebraMap_isUnit f)
  have huS : ∀ i ∈ Ud, IsUnit (C1.coord i) := fun i hi =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.isUnit_of_isUnit_mk_definingEquation C1 (hEx i ▸ (huA i hi).map E1.ι)
  let β : Fin c.n → ℕ := fun i => if i ∈ Ud then 0 else c.C.α i
  have split : ∀ {T : Type u} [CommRing T] (y : Fin c.n → T),
      ∏ i, y i ^ c.C.α i = (∏ i, y i ^ β i) * ∏ i ∈ Ud, y i ^ c.C.α i := fun y => by
    have e : ∏ i ∈ Ud, y i ^ c.C.α i = ∏ i, if i ∈ Ud then y i ^ c.C.α i else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [e, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [β]; split_ifs <;> simp
  have hwA : IsUnit (∏ i ∈ Ud, toAdjoinInv c.A f (c.xA i) ^ c.C.α i) := IsUnit.prod_iff.2 fun i hi => (huA i hi).pow _
  have hwS : IsUnit (∏ i ∈ Ud, C1.coord i ^ c.C.α i) := IsUnit.prod_iff.2 fun i hi => (huS i hi).pow _
  obtain ⟨w', hw'⟩ := hwA.exists_right_inv
  have hx1 : C1.monomial = (∏ i, C1.coord i ^ β i) * ∏ i ∈ Ud, C1.coord i ^ c.C.α i := split C1.coord
  obtain ⟨C', E', hxs, hα, ht', hg, hE'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.exists_chartOfAffine_of_associated_monomial C1 E1 β (c.C.xs \ Ud) hne
    (fun l hl => by
      rw [Finset.mem_sdiff] at hl
      simp only [β, if_neg hl.2]; exact c.C.α_pos l hl.1)
    (fun l hl => by
      simp only [β]; split_ifs with hU
      · rfl
      · exact c.C.α_zero l fun hx => hl (Finset.mem_sdiff.2 ⟨hx, hU⟩))
    ((∏ i ∈ Ud, C1.coord i ^ c.C.α i) * C1.g) 1 isUnit_one (by rw [one_mul, StrictLogChart.definingEquation, hx1, mul_assoc])
    (∏ i, toAdjoinInv c.A f (c.xA i) ^ β i) (∏ i, toAdjoinInv c.A f (c.xA i) ^ c.C.α i) w' (∏ i ∈ Ud, toAdjoinInv c.A f (c.xA i) ^ c.C.α i)
    (by rw [map_prod, map_prod]; exact Finset.prod_congr rfl fun i _ => by rw [map_pow, map_pow, hEx])
    (by rw [StrictLogChart.monomial, map_prod, map_prod]; exact Finset.prod_congr rfl fun i _ => by rw [map_pow, map_pow, hEx]; rfl)
    (by rw [Ideal.map_span, Set.image_singleton, map_prod]; simp only [map_pow, hinc])
    (by rw [split, mul_comm w', mul_assoc, hw', mul_one]) (by rw [split, mul_comm])
  have hx' : C'.monomial = ∏ i, C1.coord i ^ β i := by simp only [StrictLogChart.monomial, hα, ht']
  have hθx : θ c.C.monomial = C'.monomial * ∏ i ∈ Ud, C1.coord i ^ c.C.α i := by
    rw [hx', ← hx1]; exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refine_monomial hp.out hCN c.C h).symm
  have hFF : C'.definingEquation p = θ (c.C.definingEquation p) := by
    have e : θ (c.C.definingEquation p) = C1.definingEquation p := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refine_definingEquation hp.out hCN c.C h).symm
    rw [e, StrictLogChart.definingEquation, StrictLogChart.definingEquation, hg, hx', hx1, mul_assoc]
  have hcc : C'.completionIdeal = c.C.completionIdeal.map θ := by
    rw [StrictLogChart.completionIdeal, StrictLogChart.completionIdeal, Ideal.map_span, Set.image_pair, map_natCast, hθx, Ideal.span_insert, Ideal.span_insert,
      Ideal.span_singleton_mul_right_unit hwS]
  exact ⟨_, inferInstance, C', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.ChartIdealCongruence.congrIdeal E' (by rw [hα]), θ, hxs, fun i => by rw [hα],
    fun i => by rw [ht']; rfl, hFF, hcc, ⟨_, hwS, hθx⟩, fun a s hs => hE' _ _ (hE a s hs),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.isUnit_refinementMap_self c.C h, (refinementMap_isAdicAwayCompletion c.C h).1, (refinementMap_isAdicAwayCompletion c.C h).2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway
