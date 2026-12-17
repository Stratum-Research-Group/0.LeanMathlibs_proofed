import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CoefficientDivisibility
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement

open MvPowerSeries

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality.prod_pow_teichmuller_mul_unit {ι : Type*} [Fintype ι] (g : ι → WittVector p O) (b : ι → ℕ) (c : ι → O)
    (hg : ∀ i, b i ≠ 0 → ∃ w : WittVector p O, IsUnit w ∧ g i = WittVector.teichmuller p (c i) * w) :
    ∃ W : WittVector p O, IsUnit W ∧
      ∏ i, g i ^ b i = WittVector.teichmuller p (∏ i, c i ^ b i) * W := by
  have : ∀ i, ∃ w : WittVector p O, IsUnit w ∧
      g i ^ b i = WittVector.teichmuller p (c i ^ b i) * w := by
    intro i
    by_cases hb : b i = 0
    · exact ⟨1, isUnit_one, by simp [hb]⟩
    · obtain ⟨w, hw, he⟩ := hg i hb
      exact ⟨w ^ b i, hw.pow _, by rw [he, mul_pow, map_pow]⟩
  choose w hw he using this
  refine ⟨∏ i, w i, isUnit_finset_prod_of_forall_isUnit _ _ hw, ?_⟩
  rw [Finset.prod_congr rfl (fun i _ => he i), Finset.prod_mul_distrib, map_prod]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality.valuation_eq_one_of_isUnit (V : PerfectCompleteValuation p O) {x : O} (hx : IsUnit x) : V.v x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have h1 : V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have h2 := V.le_one (u : O)
  have h3 := V.le_one ((u⁻¹ : Oˣ) : O)
  refine le_antisymm h2 ?_
  calc (1 : NNReal) = V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) := h1.symm
    _ ≤ V.v (u : O) := mul_le_of_le_one_right' h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality.valuation_eq_of_teichmuller_mul_unit_eq (V : PerfectCompleteValuation p O) {c c' : O} {W W' : WittVector p O} (hW : IsUnit W)
    (hW' : IsUnit W')
    (h : WittVector.teichmuller p c * W = WittVector.teichmuller p c' * W') : V.v c = V.v c' := by
  have h0 := congrArg (WittVector.constantCoeff (p := p) (R := O)) h
  have hc : ∀ d : O, WittVector.constantCoeff (WittVector.teichmuller p d) = d := fun d =>
    WittVector.teichmuller_coeff_zero p d
  rw [map_mul, map_mul, hc, hc] at h0
  have := congrArg V.v h0
  rwa [map_mul, map_mul, valuation_eq_one_of_isUnit V (hW.map _), valuation_eq_one_of_isUnit V (hW'.map _), mul_one, mul_one] at this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement

open MvPowerSeries

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n n' : ℕ} {S : Type w} {S' : Type w'} [CommRing S] [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality.exists_isLift_comp_toRingHom (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n' S')
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C')
    (j' : S' →+* WittVector p O) (τ' : Fin n' → O) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C' j' τ') :
    ∃ τ : Fin n → O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C (j'.comp L.Φ) τ ∧
      V.v (∏ i, τ i ^ C.α i) = V.v (∏ l, τ' l ^ C'.α l) := by
  have hxi : ∀ i ∈ C.xs, ∃ w : WittVector p O, IsUnit w ∧
      j' (L.Φ (C.coord i)) = WittVector.teichmuller p (∏ l, τ' l ^ L.a i l) * w := by
    intro i hi
    obtain ⟨W, hW, he⟩ := prod_pow_teichmuller_mul_unit (fun l => j' (C'.coord l)) (L.a i) τ' (fun l hl => by
      have hl' : l ∈ C'.xs := by
        by_contra h
        exact hl (L.a_zero i l h)
      exact hL.1 l hl')
    have he' : ∏ l, j' (C'.coord l) ^ L.a i l =
        WittVector.teichmuller p (∏ l, τ' l ^ L.a i l) * W := he
    refine ⟨W * j' (L.u i), hW.mul ((L.u_unit i).map j'), ?_⟩
    rw [L.hx i hi, map_mul]
    simp only [map_prod, map_pow]
    rw [he', mul_assoc]
    simp only [map_prod, map_pow]
  set τ : Fin n → O := fun i => ∏ l, τ' l ^ L.a i l with hτ
  obtain ⟨W1, hW1, e1⟩ := prod_pow_teichmuller_mul_unit (fun i => j' (L.Φ (C.coord i))) C.α τ (fun i hi => hxi i (by
    by_contra h
    exact hi (C.α_zero i h)))
  obtain ⟨W2, hW2, e2⟩ := prod_pow_teichmuller_mul_unit (fun l => j' (C'.coord l)) C'.α τ' (fun l hl => hL.1 l (by
    by_contra h
    exact hl (C'.α_zero l h)))
  have e1' : ∏ i, j' (L.Φ (C.coord i)) ^ C.α i =
      WittVector.teichmuller p (∏ i, τ i ^ C.α i) * W1 := e1
  have e2' : ∏ l, j' (C'.coord l) ^ C'.α l =
      WittVector.teichmuller p (∏ l, τ' l ^ C'.α l) * W2 := e2
  have hπ := congrArg j' L.hπ
  simp only [map_prod, map_mul, map_pow] at hπ
  rw [e1', e2', mul_assoc] at hπ
  have hv := valuation_eq_of_teichmuller_mul_unit_eq V hW1 (hW2.mul (L.wπ_unit.map j')) hπ
  refine ⟨τ, ⟨fun i hi => hxi i hi, ?_, ?_⟩, hv⟩
  · intro h0
    rw [h0, map_zero] at hv
    exact hL.2.1 (V.eq_zero _ hv.symm)
  · rw [hv]
    exact hL.2.2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement

open MvPowerSeries

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n n' : ℕ} {S : Type w} {S' : Type w'} [CommRing S] [CommRing S']

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality.logUnitFactor (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n' S')
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C') (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (i : Fin n) :
    MvPowerSeries (Fin n') (WittVector p O) :=
  (∏ l, (1 + X l) ^ L.a i l) *
    (algebraMap (WittVector p O) _ (Ring.inverse (j' (L.u i))) * J' (L.u i))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality.constantCoeff_logUnitFactor (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n' S')
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C') (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (hJ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C' j' J')
    (i : Fin n) :
    constantCoeff (logUnitFactor C C' L j' J' i) = 1 := by
  have hu : IsUnit (j' (L.u i)) := (L.u_unit i).map j'
  rw [logUnitFactor, map_mul, map_mul, hJ'.1, map_prod]
  simp only [map_pow, map_add, map_one, constantCoeff_X, add_zero, one_pow,
    Finset.prod_const_one, one_mul, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, constantCoeff_C]
  exact Ring.inverse_mul_cancel _ hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality.formalExpansion_prod_coord_pow (C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n' S') (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O))
    (hJ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C' j' J') (a : Fin n' → ℕ) (ha : ∀ l, l ∉ C'.xs → a l = 0) :
    J' (∏ l, C'.coord l ^ a l) =
      algebraMap (WittVector p O) _ (j' (∏ l, C'.coord l ^ a l)) * ∏ l, (1 + X l) ^ a l := by
  rw [map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_pow, map_pow, map_pow]
  by_cases hl : l ∈ C'.xs
  · rw [hJ'.2 l, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor, if_pos hl, ← mul_pow]
    congr 1
    ring
  · rw [ha l hl, pow_zero, pow_zero, pow_zero, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality.formalExpansion_toRingHom_coord_eq_mul_logUnitFactor (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n' S')
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C') (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (hJ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C' j' J')
    (i : Fin n) (hi : i ∈ C.xs) :
    J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) * logUnitFactor C C' L j' J' i := by
  have hu : IsUnit (j' (L.u i)) := (L.u_unit i).map j'
  have hc : algebraMap (WittVector p O) (MvPowerSeries (Fin n') (WittVector p O)) (j' (L.u i)) *
      algebraMap (WittVector p O) _ (Ring.inverse (j' (L.u i))) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
  rw [L.hx i hi, map_mul, map_mul, map_mul,
    formalExpansion_prod_coord_pow C' j' J' hJ' (L.a i) (fun l hl => L.a_zero i l hl), logUnitFactor]
  linear_combination (-(algebraMap (WittVector p O) (MvPowerSeries (Fin n') (WittVector p O))
    (j' (∏ l, C'.coord l ^ L.a i l)) * (∏ l, (1 + X l) ^ L.a i l) * J' (L.u i))) * hc

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement

open MvPowerSeries

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n n' : ℕ} {S : Type w} {S' : Type w'} [CommRing S] [CommRing S']

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality.coordinateDifference (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n' S')
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C') (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (i : Fin n) :
    MvPowerSeries (Fin n') (WittVector p O) :=
  if i ∈ C.xs then logUnitFactor C C' L j' J' i - 1
  else J' (L.Φ (C.coord i)) - algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality.constantCoeff_coordinateDifference (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n' S')
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C') (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (hJ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C' j' J')
    (i : Fin n) :
    constantCoeff (coordinateDifference C C' L j' J' i) = 0 := by
  rw [coordinateDifference]
  split_ifs
  · rw [map_sub, constantCoeff_logUnitFactor C C' L j' J' hJ', map_one, sub_self]
  · rw [map_sub, hJ'.1, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, constantCoeff_C, sub_self]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality.formalExpansion_toRingHom_coord_eq_add_coordinateDifference (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n' S')
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C') (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (hJ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C' j' J')
    (i : Fin n) :
    J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
      algebraMap (WittVector p O) _ (j' (L.Φ (C.logFactor i))) * coordinateDifference C C' L j' J' i := by
  rw [coordinateDifference, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor]
  split_ifs with hi
  · rw [formalExpansion_toRingHom_coord_eq_mul_logUnitFactor C C' L j' J' hJ' i hi]
    ring
  · rw [map_one, map_one, map_one]
    ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality.subst_coordinateDifference_apply (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n' S')
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C') (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O))
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (hJ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C' j' J') (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C (j'.comp L.Φ) J) (s : S) :
    subst (coordinateDifference C C' L j' J') (J s) = J' (L.Φ s) := by
  have hE := constantCoeff_coordinateDifference C C' L j' J' hJ'
  have ha : HasSubst (coordinateDifference C C' L j' J') := hasSubst_of_constantCoeff_zero hE
  have key : (substAlgHom ha).toRingHom.comp J = J'.comp L.Φ := by
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.ringHom_ext_mvPowerSeries_of_coord C _ _ (fun i => ?_) ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hJ.2 i, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, coe_substAlgHom,
        subst_X ha, formalExpansion_toRingHom_coord_eq_add_coordinateDifference C C' L j' J' hJ' i]
      rfl
    · intro x
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [constantCoeff_subst_of_constantCoeff_eq_zero hE, hJ.1, hJ'.1]
      rfl
  have := RingHom.congr_fun key s
  simpa [coe_substAlgHom] using this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.logLiftFormalExpansionFunctorial (V : PerfectCompleteValuation p O) (n n' : ℕ) (S : Type w) (S' : Type w') [CommRing S]
    [CommRing S'] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLiftFormalExpansionFunctorial V n n' S S' := by
  intro C C' L j' τ' J' J hL hJ' hJ
  exact ⟨FormalExpansionFunctoriality.exists_isLift_comp_toRingHom V C C' L j' τ' hL, FormalExpansionFunctoriality.coordinateDifference C C' L j' J',
    FormalExpansionFunctoriality.constantCoeff_coordinateDifference C C' L j' J' hJ', FormalExpansionFunctoriality.formalExpansion_toRingHom_coord_eq_add_coordinateDifference C C' L j' J' hJ',
    FormalExpansionFunctoriality.subst_coordinateDifference_apply C C' L j' J' J hJ' hJ⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
