import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointsFromFormalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u w

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : PerfectCompleteValuation p O)

noncomputable def constantCoeffAlgHom (n : ℕ) : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O :=
  { MvPowerSeries.constantCoeff (σ := Fin n) (R := WittVector p O) with
    commutes' := fun a => by
      show MvPowerSeries.constantCoeff _ = a
      rw [MvPowerSeries.algebraMap_apply]; simp }

theorem constantCoeffAlgHom_apply {n : ℕ} (f : MvPowerSeries (Fin n) (WittVector p O)) :
    constantCoeffAlgHom (p := p) (O := O) n f = MvPowerSeries.constantCoeff f := rfl

theorem isOpenUnitBallPoint_constantCoeffAlgHom (n : ℕ) : IsOpenUnitBallPoint V (0 : Fin n → O) (constantCoeffAlgHom n) := by
  refine ⟨fun i => by simp, fun i => ?_⟩
  rw [constantCoeffAlgHom_apply]; simp

theorem untiltNorm_le_one (ξ x : WittVector p O) : untiltNorm V ξ x ≤ 1 := by
  unfold untiltNorm
  apply csInf_le (OrderBot.bddBelow _)
  refine ⟨1, ?_, V.v.map_one⟩
  show x ∈ Ideal.span ({WittVector.teichmuller p 1, ξ} : Set (WittVector p O))
  have h1 : (1 : WittVector p O) ∈
      Ideal.span ({WittVector.teichmuller p 1, ξ} : Set (WittVector p O)) := by
    have := Ideal.subset_span (α := WittVector p O)
      (s := ({WittVector.teichmuller p 1, ξ} : Set (WittVector p O))) (Set.mem_insert _ _)
    simpa using this
  rw [Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one]; trivial

theorem untiltNorm_congr_of_span_eq {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (x : WittVector p O) : untiltNorm V ξ x = untiltNorm V ξ' x := by
  unfold untiltNorm
  have : ∀ c : O, Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O)) := by
    intro c
    rw [Set.insert_eq, Set.insert_eq, Ideal.span_union, Ideal.span_union, h]
  simp_rw [this]

variable {n : ℕ} {S : Type w} [CommRing S]

theorem untiltNorm_le_max_chartDistance (hAC : MonicPolynomialsHaveRoots V) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j j' : S →+* WittVector p O}
    {τ τ' : Fin n → O}
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (hj' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ') (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j')
    (hd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' < 1) (s : S) :
    untiltNorm V (j' (C.definingEquation p)) (j' s) ≤ max (untiltNorm V (j (C.definingEquation p)) (j s)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j') := by
  obtain ⟨⟨J, hJ⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) n S C j
  obtain ⟨h, hΦ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.formalExpansionEquationIsDistinguishedSeries V n S C j τ J hj hJ
  obtain ⟨ε, ψ, hε, hspan, hcong⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointSurjective V n S hAC C j j' τ τ' J hj hj' hJ hc hd
  obtain ⟨hlift2, hrad⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointIsLiftWithDistEqRadius V n S C j τ J ε ψ hj hJ hε
  have hd2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j (ψ.toRingHom.comp J) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.distIndependentOfLift_of_existsUniqueFormalExpansionMap V n S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap n S) hAC C j j j' (ψ.toRingHom.comp J)
      τ τ τ' τ hj hj hj' hlift2
      (fun s => by simp) (fun s => by
        have := (Ideal.neg_mem_iff _).2 (hcong s)
        simpa using this) hc hd
  rw [hd2] at hrad
  have hπ₀ : V.v (∏ i, τ i ^ C.α i) < 1 := hj.2.2
  have hbd : ∀ ε' ψ', IsOpenUnitBallPoint V ε' ψ' → ballRadius V ε' < 1 →
      untiltNorm V (ψ' (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)) (ψ' (J s)) ≤ 1 := fun _ _ _ _ => untiltNorm_le_one V _ _
  have key := ChartDistanceProperties.schwarzLemma V n (∏ i, τ i ^ C.α i) h (J s) 1 1 hπ₀ one_pos le_rfl hbd ε ψ
    (constantCoeffAlgHom n) hε (isOpenUnitBallPoint_constantCoeffAlgHom V n) (by rw [← hrad]; exact hd)
  rw [← hΦ, mul_one, mul_one, one_mul, constantCoeffAlgHom_apply, constantCoeffAlgHom_apply, hJ.1, hJ.1, ← hrad] at key
  have e1 : untiltNorm V (ψ (J (C.definingEquation p))) (ψ (J s)) = untiltNorm V (j' (C.definingEquation p)) (j' s) := by
    rw [untiltNorm_congr_of_span_eq V hspan]
    have hd' : IsDistinguished V (j' (C.definingEquation p)) :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := n) (S := S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) C j' τ' hj'
    exact (ChartDistanceProperties.untiltNormIsValuation V _ hd').2.2.2.2.2.2.1 (ψ (J s)) (j' s) (by
      have := (Ideal.neg_mem_iff _).2 (hcong s); simpa using this)
  rw [e1] at key
  exact key
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : PerfectCompleteValuation p O)

theorem untiltNorm_prod {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {ι : Type*} (s : Finset ι)
    (f : ι → WittVector p O) :
    untiltNorm V ξ (∏ i ∈ s, f i) = ∏ i ∈ s, untiltNorm V ξ (f i) := by
  classical
  have UN := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  induction s using Finset.induction_on with
  | empty => simpa using UN.2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, UN.2.1, ih]

theorem untiltNorm_pow {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) (m : ℕ) :
    untiltNorm V ξ (x ^ m) = untiltNorm V ξ x ^ m := by
  have h := untiltNorm_prod V hξ (Finset.range m) (fun _ => x)
  simpa using h

theorem untiltNorm_teichmuller_mul_unit {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (c : O) {w : WittVector p O}
    (hw : IsUnit w) :
    untiltNorm V ξ (WittVector.teichmuller p c * w) = V.v c := by
  have UN := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [UN.2.1, UN.1, UN.2.2.2.2.2.2.2.2.2.1 w hw, mul_one]

theorem untiltNorm_neg {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNorm V ξ (-x) = untiltNorm V ξ x := by
  have UN := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [neg_eq_neg_one_mul, UN.2.1, UN.2.2.2.2.2.2.2.2.2.1 _ isUnit_one.neg, one_mul]

theorem untiltNorm_eq_of_untiltNorm_sub_lt {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {a b : WittVector p O}
    (h : untiltNorm V ξ (a - b) < untiltNorm V ξ b) :
    untiltNorm V ξ a = untiltNorm V ξ b := by
  have UN := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have h1 : untiltNorm V ξ a ≤ untiltNorm V ξ b := by
    have := UN.2.2.1 (a - b) b
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le le_rfl)
  have h2 : untiltNorm V ξ b ≤ max (untiltNorm V ξ (b - a)) (untiltNorm V ξ a) := by
    have := UN.2.2.1 (b - a) a; rwa [sub_add_cancel] at this
  rw [← neg_sub, untiltNorm_neg V hξ] at h2
  rcases le_max_iff.1 h2 with h3 | h3
  · exact absurd (lt_of_lt_of_le h h3) (lt_irrefl _)
  · exact le_antisymm h1 h3

variable {n : ℕ} {S : Type w} [CommRing S]

theorem logCoord_ne_zero_of_isLift (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j : S →+* WittVector p O} {τ : Fin n → O}
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) {i : Fin n}
    (hi : i ∈ C.xs) : τ i ≠ 0 := by
  intro h0
  apply hj.2.1
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [h0]; exact zero_pow (by have := C.α_pos i hi; omega))

theorem untiltNorm_boundaryMonomial_eq_valuation (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j : S →+* WittVector p O} {τ : Fin n → O}
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) : untiltNorm V ξ (j (∏ i, C.coord i ^ C.α i)) = V.v (∏ i, τ i ^ C.α i) := by
  classical
  rw [map_prod, untiltNorm_prod V hξ, map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [map_pow, untiltNorm_pow V hξ, map_pow]
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, hw, he⟩ := hj.1 i hi
    rw [he, untiltNorm_teichmuller_mul_unit V hξ _ hw]
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem valuation_logCoord_eq_of_chartDistance_lt_one (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j j' : S →+* WittVector p O} {τ τ' : Fin n → O}
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (hj' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ')
    (hd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' < 1) {i : Fin n} (hi : i ∈ C.xs) :
    V.v (τ' i) = V.v (τ i) := by
  have hd' : IsDistinguished V (j' (C.definingEquation p)) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := n) (S := S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) C j' τ' hj'
  obtain ⟨w, hw, he⟩ := hj.1 i hi
  obtain ⟨w', hw', he'⟩ := hj'.1 i hi
  have hb : untiltNorm V (j' (C.definingEquation p)) (j (C.coord i)) = V.v (τ i) := by
    rw [he, untiltNorm_teichmuller_mul_unit V hd' _ hw]
  have hb' : untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i)) = V.v (τ' i) := by
    rw [he', untiltNorm_teichmuller_mul_unit V hd' _ hw']
  have hpos : 0 < V.v (τ i) :=
    pos_iff_ne_zero.2 (fun h => logCoord_ne_zero_of_isLift V C hj hi (V.eq_zero _ h))
  have hle : untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) /
      untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i)) ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' :=
    Finset.le_sup (f := fun i => untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) /
      untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i))) (Finset.mem_univ i)
  have hν : C.logFactor i = C.coord i := by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor, hi]
  rw [hν, hb] at hle
  have hlt : untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) <
      untiltNorm V (j' (C.definingEquation p)) (j (C.coord i)) := by
    rw [hb]
    have := lt_of_le_of_lt hle hd
    rwa [div_lt_one hpos] at this
  rw [← hb', ← hb]
  exact untiltNorm_eq_of_untiltNorm_sub_lt V hd' hlt

theorem valuation_boundaryMonomial_eq_of_chartDistance_lt_one (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j j' : S →+* WittVector p O} {τ τ' : Fin n → O}
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (hj' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ')
    (hd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' < 1) :
    V.v (∏ i, τ' i ^ C.α i) = V.v (∏ i, τ i ^ C.α i) := by
  classical
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ C.xs
  · rw [map_pow, map_pow, valuation_logCoord_eq_of_chartDistance_lt_one V C hj hj' hd hi]
  · rw [C.α_zero i hi, pow_zero, pow_zero]
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma
