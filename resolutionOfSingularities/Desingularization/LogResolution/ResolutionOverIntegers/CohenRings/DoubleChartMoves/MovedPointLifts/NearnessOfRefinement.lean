import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ChartRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.LiftsOfSamePoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointSurjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLiftFormalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.PartialDerivationsExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u

namespace NearnessEstimates
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates 

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.isUnitIn_algebraMap_of_forall_mem [Algebra K K'] {RB : Subalgebra k K} {R : Subalgebra k K'}
    (hmap : ∀ x ∈ RB, algebraMap K K' x ∈ R) {x : K} (hx : IsUnitIn RB x) : IsUnitIn R (algebraMap K K' x) :=
  ⟨hmap x hx.1, (map_ne_zero _).mpr hx.2.1, by rw [← map_inv₀]; exact hmap _ hx.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.prod_pow_mul_eq_prod_pow_pow {n : ℕ} {S : Type*} [CommRing S] (t : Fin n → S) (α : Fin n → ℕ) (N : ℕ) :
    ∏ m, t m ^ (N * α m) = (∏ m, t m ^ α m) ^ N := by
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [← pow_mul, mul_comm]
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.v_constantCoeff_lt_one_of_isDistinguished (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    V.v (WittVector.constantCoeff ξ) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  have e : WittVector.constantCoeff (WittVector.teichmuller p a + (p : WittVector p O) * w) = a := by
    rw [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero]
    exact WittVector.teichmuller_coeff_zero p a
  rw [e]; exact ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.v_constantCoeff_mul_lt_one_of_isDistinguished (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    V.v (WittVector.constantCoeff (x * ξ)) < 1 := by
  rw [map_mul, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one _)) (v_constantCoeff_lt_one_of_isDistinguished V hξ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.v_constantCoeff_eq_one_of_isUnit (V : PerfectCompleteValuation p O) {x : WittVector p O} (hx : IsUnit x) :
    V.v (WittVector.constantCoeff x) = 1 :=
  (UntiltLocalRing.isUnit_iff_v_eq_one V _).mp (hx.map _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.isUnit_of_isNear (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type*} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    {j j' : S →+* WittVector p O} (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j') (hd : IsDistinguished V (j' (C.definingEquation p))) {s : S}
    (hs : IsUnit (j s)) : IsUnit (j' s) := by
  rw [UntiltLocalRing.isUnit_iff_isUnit_coeff_zero, ← WittVector.constantCoeff_apply, UntiltLocalRing.isUnit_iff_v_eq_one V]
  have e : WittVector.constantCoeff (j' s) =
      WittVector.constantCoeff (j' s - j s) + WittVector.constantCoeff (j s) := by
    rw [← map_add, sub_add_cancel]
  rw [e, Valuation.map_add_eq_of_lt_right]
  · exact v_constantCoeff_eq_one_of_isUnit V hs
  · rw [v_constantCoeff_eq_one_of_isUnit V hs]
    obtain ⟨ϖ, hϖ, h⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_sub_mem_span_of_isNear hsc
    obtain ⟨a, b, e'⟩ := Ideal.mem_span_pair.1 (h s)
    rw [← e', map_add]
    refine Valuation.map_add_lt _ ?_ (v_constantCoeff_mul_lt_one_of_isDistinguished V hd b)
    rw [map_mul, map_mul, show WittVector.constantCoeff (WittVector.teichmuller p ϖ) = ϖ from
      WittVector.teichmuller_coeff_zero p ϖ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one _)) hϖ
end

end NearnessEstimates

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u

namespace NearnessEstimates
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates 

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.sub_logLift_mem_span_definingEquation {π : IdealSheaf k K} {U : PointSpace k K} (c c' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (Ψ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C)
    (hΨ : ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
      ∃ a'' : c'.A, (a'' : K) = (a : K) ∧ c'.fch.ι a'' = Ideal.Quotient.mk _ (Ψ.Φ s))
    (ι : K →ₐ[k] K') (Q : UntiltPoint Vp k K' t)
    (j : c.S →+* WittVector p O) (j' : c'.S →+* WittVector p O) (τ : Fin c.n → O) (τ' : Fin c'.n → O)
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c ι Q j τ) (hj' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c' ι Q j' τ') (s : c.S) :
    j s - j' (Ψ.Φ s) ∈ Ideal.span {j' (c'.C.definingEquation p)} := by
  obtain ⟨τB, hB, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality.exists_isLift_comp_toRingHom Vp c.C c'.C Ψ j' τ' hj'.2.1
  have hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c ι Q (j'.comp Ψ.Φ) τB := by
    refine ⟨hj.1, hB, fun a s hs => ?_⟩
    obtain ⟨a', h1, h2⟩ := hΨ a s hs
    obtain ⟨h, hη⟩ := hj'.2.2 a' (Ψ.Φ s) h2.symm
    refine ⟨h1 ▸ h, ?_⟩
    rw [RingHom.comp_apply, hη]
    congr 1
    exact Subtype.ext (congrArg ι h1)
  have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LiftDifference.sub_mem_span_definingEquation c ι Q j _ τ τB hj hL s
  rwa [RingHom.comp_apply j' Ψ.Φ (c.C.definingEquation p), Ψ.map_equation_eq_unit_mul, map_mul,
    Ideal.span_singleton_mul_left_unit (Ψ.v_unit.map j')] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.isNear_refinement_of_isNear {n₁ n'' : ℕ} {S₁ S'' : Type u} [CommRing S₁] [CommRing S''] (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₁ S₁)
    (C'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n'' S'') (ι : S₁ →+* S'') (f : S₁) (hFF : ι (C₁.definingEquation p) ∈ Ideal.span {C''.definingEquation p})
    (hloc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.IsLocalizationModPMonomial C₁ ι f) (j'' jbb : S'' →+* WittVector p O) {τ₁ τb : Fin n₁ → O}
    {τ'' : Fin n'' → O} (h₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C₁ (j''.comp ι) τ₁) (hb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C₁ (jbb.comp ι) τb)
    (hbb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C'' jbb τ'') (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp C₁ (j''.comp ι) (jbb.comp ι))
    (hf : IsUnit (jbb (ι f))) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp C'' j'' jbb := by
  obtain ⟨ϖ, hϖ, hs⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_sub_mem_span_of_isNear hsc
  obtain ⟨c, hc, hle⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_lt_one_le_valuation Vp (max (max (Vp.v ϖ) (Vp.v (∏ i, τ₁ i ^ C₁.α i)))
    (max (Vp.v (∏ i, τb i ^ C₁.α i)) (Vp.v (∏ i, τ'' i ^ C''.α i)))) (max_lt (max_lt hϖ h₁.2.2) (max_lt hb.2.2 hbb.2.2))
  set I := Ideal.span ({WittVector.teichmuller p c, jbb (C''.definingEquation p)} : Set (WittVector p O)) with hI
  have hT : ∀ a, Vp.v a ≤ Vp.v c → WittVector.teichmuller p a ∈ I := fun a h => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.teichmuller_mem_span_of_le Vp h _
  have hFI : jbb (C''.definingEquation p) ∈ I := Ideal.subset_span (by simp)
  have hs' : ∀ s, jbb (ι s) - j'' (ι s) ∈ I := fun s => by
    refine (Ideal.span_le.2 (Set.insert_subset_iff.2 ⟨hT ϖ (((le_max_left _ _).trans (le_max_left _ _)).trans hle),
      Set.singleton_subset_iff.2 ?_⟩) : _ ≤ I) (hs s)
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hFF
    rw [SetLike.mem_coe, RingHom.comp_apply, ← hz, map_mul]
    exact I.mul_mem_left _ hFI
  have hp : (p : WittVector p O) ∈ I := by
    obtain ⟨W, -, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hbb
    have e : (p : WittVector p O) = jbb (C''.definingEquation p) + jbb (∏ i, C''.coord i ^ C''.α i) * jbb C''.g := by
      rw [StrictLogChart.definingEquation, StrictLogChart.monomial, map_sub, map_mul, map_natCast]; ring
    rw [e, hW, mul_assoc]
    exact I.add_mem hFI (I.mul_mem_right _ (hT _ (((le_max_right _ _).trans (le_max_right _ _)).trans hle)))
  have hkill : ∀ (j : S'' →+* WittVector p O) (τ : Fin n₁ → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C₁ (j.comp ι) τ →
      Vp.v (∏ i, τ i ^ C₁.α i) ≤ Vp.v c → ∀ z ∈ Ideal.span {(p : S''), ι C₁.monomial}, j z ∈ I := by
    intro j τ hj hτ z hz
    obtain ⟨W, -, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hj
    obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.1 hz
    rw [map_add, map_mul, map_mul, map_natCast, show j (ι C₁.monomial) = _ from hW]
    exact I.add_mem (I.mul_mem_left _ hp) (I.mul_mem_left _ (I.mul_mem_right _ (hT _ hτ)))
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span c hc fun s => ?_
  obtain ⟨s₁, m, h⟩ := hloc s
  have e1 := hkill j'' τ₁ h₁ (((le_max_right _ _).trans (le_max_left _ _)).trans hle) _ h
  have e2 := hkill jbb τb hb (((le_max_left _ _).trans (le_max_right _ _)).trans hle) _ h
  have e3 := hs' (f ^ m)
  have e4 := hs' s₁
  simp only [map_sub, map_mul, map_pow] at e1 e2 e3
  refine (Ideal.unit_mul_mem_iff_mem I (hf.pow m)).1 ?_
  have e : jbb (ι f) ^ m * (jbb s - j'' s) = (jbb (ι f) ^ m * jbb s - jbb (ι s₁)) - (j'' (ι f) ^ m * j'' s - j'' (ι s₁)) +
      (jbb (ι s₁) - j'' (ι s₁)) - (jbb (ι f) ^ m - j'' (ι f) ^ m) * j'' s := by ring
  rw [e]
  exact I.sub_mem (I.add_mem (I.sub_mem e2 e1) e4) (I.mul_mem_right _ e3)

end NearnessEstimates

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
