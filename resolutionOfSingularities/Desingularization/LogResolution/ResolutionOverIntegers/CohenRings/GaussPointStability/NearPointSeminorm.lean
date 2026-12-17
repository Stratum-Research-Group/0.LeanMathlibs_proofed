import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable (hCy : UntiltFieldIsValued V)
variable {π : IdealSheaf k K} {U : PointSpace k K}

theorem valuation_constantCoeff_sub_lt_one_of_isNear {n : ℕ} {S : Type*} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j j' : S →+* WittVector p O}
    (hd : IsDistinguished V (j' (C.definingEquation p))) (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j') (s : S) :
    V.v (WittVector.constantCoeff (j' s - j s)) < 1 := by
  obtain ⟨ϖ, hϖ, hs⟩ := h
  have h1 := hs s
  simp only [RingHom.coe_comp, Function.comp_apply] at h1
  rw [← map_sub, Ideal.mem_span_singleton'] at h1
  obtain ⟨y, hy⟩ := h1
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hy
  obtain ⟨z, hz⟩ := hy
  obtain ⟨a, w, ha, -, hξ⟩ := hd
  have e : j' s - j s = y * WittVector.teichmuller p ϖ - z * j' (C.definingEquation p) := by linear_combination hz
  rw [e, hξ, map_sub, map_mul, map_mul, map_add, map_mul, PowerSeriesReductionMap.constantCoeff_teichmuller, PowerSeriesReductionMap.constantCoeff_teichmuller, map_natCast,
    CharP.cast_eq_zero, zero_mul, add_zero]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' (V.le_one _)) hϖ
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' (V.le_one _)) ha

include hCy in
theorem seminorm_eq_one_of_isNear (c : ZariskiChart p π U) (ι : K →ₐ[k] K') (P Q : UntiltPoint V k K' t) {j j' : c.S →+* WittVector p O}
    {τ τ' : Fin c.n → O} (hP : IsChartLift c ι P j τ) (hQ : IsChartLift c ι Q j' τ') (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j')
    (a : c.A) (h : P.seminorm (ι ((a : c.A) : K)) = 1) : Q.seminorm (ι ((a : c.A) : K)) = 1 := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (c.fch.ι a)
  have hd' : IsDistinguished V (j' (c.C.definingEquation p)) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := c.n) (S := c.S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) c.C j' τ' hQ.2.1
  rw [seminorm_eq_norm_of_isChartLift hCy c ι P hP a s hs] at h
  rw [seminorm_eq_norm_of_isChartLift hCy c ι Q hQ a s hs]
  have hP1 : ¬ untiltNorm V P.ξ (j s) < 1 := by
    intro hl; have : (untiltNorm V P.ξ (j s) : ℝ) < 1 := by exact_mod_cast hl
    rw [h] at this; exact lt_irrefl _ this
  rw [norm_lt_one_iff_valuation_constantCoeff_lt_one P.dist] at hP1
  have hQ1 : ¬ V.v (WittVector.constantCoeff (j' s)) < 1 := by
    intro hl
    apply hP1
    have e : WittVector.constantCoeff (j s) =
        WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j' s - j s) := by rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hl (valuation_constantCoeff_sub_lt_one_of_isNear hd' hsc s))
  rw [← norm_lt_one_iff_valuation_constantCoeff_lt_one Q.dist, not_lt] at hQ1
  obtain ⟨-, -, -, -, -, hle1, -⟩ := ChartDistanceProperties.untiltNormIsValuation V Q.ξ Q.dist
  have := le_antisymm (hle1 (j' s)) hQ1
  rw [this]; rfl

include hCy in
theorem exists_isChartLift_of_monomial_seminorm_pos_lt_one (hX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartPointExtendsAlongChartMap.{u}) (hAC : MonicPolynomialsHaveRoots V) (c : ZariskiChart p π U) (ι : K →ₐ[k] K')
    (Q : UntiltPoint V k K' t) (hQc : ∀ a ∈ c.A, ι a ∈ Q.R ∧ Q.seminorm (ι a) ≤ 1)
    (hpos : 0 < Q.seminorm (ι ((∏ i, c.xA i ^ c.C.α i : c.A) : K)))
    (hlt : Q.seminorm (ι ((∏ i, c.xA i ^ c.C.α i : c.A) : K)) < 1) :
    ∃ (j' : c.S →+* WittVector p O) (τ' : Fin c.n → O), IsChartLift c ι Q j' τ' := by
  have := (hCy Q.ξ Q.dist).2.1
  let φ : c.A →+* Q.R := RingHom.codRestrict (ι.toRingHom.comp c.A.val.toRingHom) Q.R (fun a => (hQc a a.2).1)
  let g : c.A →+* UntiltField V Q.ξ := (Q.η : Q.R →+* UntiltField V Q.ξ).comp φ
  have hg : ∀ a : c.A, g a = Q.η ⟨ι ((a : c.A) : K), (hQc _ a.2).1⟩ := fun a => rfl
  have hgv : ∀ a : c.A, Q.seminorm (ι ((a : c.A) : K)) = (untiltFieldNorm V Q.ξ (g a) : ℝ) := fun a => by
    rw [hg]; exact seminorm_def Q (hQc _ a.2).1
  have hin : ∀ a, ∃ x : UntiltRing V Q.ξ, algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) x = g a := fun a => by
    have h1 : untiltFieldNorm V Q.ξ (g a) ≤ 1 := by
      have := (hQc _ a.2).2; rw [hgv] at this; exact_mod_cast this
    obtain ⟨x, hx⟩ := ((hCy Q.ξ Q.dist).2.2.2.2.2.2 (g a)).1 h1
    exact ⟨x, hx⟩
  have hinj := IsFractionRing.injective (UntiltRing V Q.ξ) (UntiltField V Q.ξ)
  let f : c.A → UntiltRing V Q.ξ := fun a => (hin a).choose
  have hf : ∀ a, algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (f a) = g a := fun a => (hin a).choose_spec
  let g₀ : c.A →+* UntiltRing V Q.ξ :=
    { toFun := f
      map_one' := hinj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [map_mul, hf, hf, hf, map_mul])
      map_zero' := hinj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [map_add, hf, hf, hf, map_add]) }
  have hg₀ : ∀ a, algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (g₀ a) = g a := hf
  have hnorm₀ : untiltRingNorm V Q.ξ (g₀ (∏ i, c.xA i ^ c.C.α i)) < 1 := by
    rw [← (hCy Q.ξ Q.dist).2.2.2.2.2.1, hg₀]
    rw [hgv] at hlt; exact_mod_cast hlt
  obtain ⟨η, hηg⟩ := hX p π U c O V hAC hCy Q.ξ Q.dist g₀ hnorm₀
  have hFF : η (c.C.definingEquation p) = 0 := by
    rw [hηg 0 (c.C.definingEquation p) (by rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl), map_zero]
  have hg0 : g (∏ i, c.xA i ^ c.C.α i) ≠ 0 := by
    intro h0; rw [hgv, h0] at hpos
    rw [(hCy Q.ξ Q.dist).2.2.2.2.1 0 |>.2 rfl] at hpos; exact lt_irrefl _ hpos
  have hxi : ∀ i ∈ c.C.xs, η (c.C.coord i) ≠ 0 := by
    intro i hi h0
    apply hg0
    have hti : η (c.C.coord i) = g₀ (c.xA i) := hηg (c.xA i) (c.C.coord i) (c.hx i).symm
    have hgi : g (c.xA i) = 0 := by rw [← hg₀, ← hti, h0, map_zero]
    simp only [map_prod, map_pow]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hgi]; exact zero_pow (by have := c.C.α_pos i hi; omega))
  have hnorm : untiltRingNorm V Q.ξ (η (∏ i, c.C.coord i ^ c.C.α i)) < 1 := by
    rw [hηg _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.toQuotient_prod_coordinate_pow_exponent c).symm]; exact hnorm₀
  obtain ⟨j', τ', hL, hmk, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsLiftOfPoint V c.n c.S hAC c.C Q.ξ η Q.dist hFF hxi hnorm
  exact ⟨j', τ', hQc, hL, fun a s hs => ⟨(hQc _ a.2).1, by rw [hmk s, hηg a s hs, hg₀, hg]⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm
