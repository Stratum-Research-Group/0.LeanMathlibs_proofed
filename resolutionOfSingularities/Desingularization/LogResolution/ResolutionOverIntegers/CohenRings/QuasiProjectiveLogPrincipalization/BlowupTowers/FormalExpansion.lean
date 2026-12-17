import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.CoeffProdOneAddXPow
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DistinguishedPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormLtOneIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StratumMapInjectivity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
namespace VanishingLogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart MvPowerSeries NNReal

universe u w
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
variable {n : ℕ} {S : Type w} [CommRing S]

theorem v_constantCoeff_comp_sub_lt_one {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O}
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)}
    (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J) {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hb : IsOpenUnitBallPoint V ε ψ) (s : S) :
    V.v (WittVector.constantCoeff ((ψ.toRingHom.comp J) s - j s)) < 1 := by
  set g := J s - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (j s) with hg
  have hg0 : MvPowerSeries.constantCoeff g = 0 := by
    rw [hg, map_sub, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart.constantCoeff_algebraMap, hGG.1 s, sub_self]
  obtain ⟨G, hG⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart.exists_eq_sum_X_mul_of_constantCoeff_eq_zero g hg0
  have e : (ψ.toRingHom.comp J) s - j s = ψ g := by
    rw [hg, map_sub, AlgHom.commutes]; rfl
  rw [e, hG.1, map_sum, map_sum]
  apply V.v.map_sum_lt one_ne_zero
  intro i _
  rw [map_mul, hb.2 i, map_mul, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
    map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (V.le_one _)) (hb.1 i)

theorem exists_formalExpansion_monomial_eq (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J) (b : Fin n → ℕ)
    (hb : ∀ i, b i ≠ 0 → i ∈ C.xs) :
    ∃ W : WittVector p O, IsUnit W ∧ J (∏ i, C.coord i ^ b i) =
      MvPowerSeries.C (WittVector.teichmuller p (∏ i, τ₀ i ^ b i) * W) *
        ∏ i, (1 + X i : MvPowerSeries (Fin n) (WittVector p O)) ^ b i := by
  classical
  have hw : ∀ i, ∃ w : WittVector p O, IsUnit w ∧ (J (C.coord i)) ^ b i =
      (MvPowerSeries.C (WittVector.teichmuller p (τ₀ i) * w) * (1 + X i)) ^ b i := by
    intro i
    by_cases h0 : b i = 0
    · exact ⟨1, isUnit_one, by rw [h0, pow_zero, pow_zero]⟩
    · have hi := hb i h0
      obtain ⟨w, hwu, hjw⟩ := hL.1 i hi
      refine ⟨w, hwu, ?_⟩
      congr 1
      rw [hG.2 i, show C.logFactor i = C.coord i from if_pos hi, hjw, MvPowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, mul_add, mul_one]
  choose w hwu hwe using hw
  refine ⟨∏ i, w i ^ b i, ⟨∏ i, (hwu i).unit ^ b i, by simp [Units.coe_prod]⟩, ?_⟩
  rw [map_prod]
  simp_rw [map_pow, hwe, mul_pow]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [map_mul, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib]

theorem residue_eq_zero_iff (x : WittVector p O) :
    letI := UntiltLocalRing.isLocalRing V
    ((IsLocalRing.residue O).comp WittVector.constantCoeff) x = 0 ↔
      V.v (WittVector.constantCoeff x) < 1 := by
  let _ := UntiltLocalRing.isLocalRing V
  rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    UntiltLocalRing.mem_nonunits_iff_v_lt_one]

theorem algHom_apply_C (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (x : WittVector p O) : ψ (MvPowerSeries.C x) = x := by
  simpa [MvPowerSeries.algebraMap_apply] using ψ.commutes x

theorem untiltNorm_eq_v_mul_of_isOpenUnitBallPoint (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J) (s t₀ u : S)
    (G : MvPowerSeries (Fin n) (WittVector p O))
    (σ : O) (ht₀ : ¬ V.v (WittVector.constantCoeff (j t₀)) < 1)
    (heq : J (t₀ * s) = MvPowerSeries.C (WittVector.teichmuller p σ) * G + J (C.definingEquation p) * J u)
    (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hbp : IsOpenUnitBallPoint V ε ψ) :
    untiltNorm V (ψ (J (C.definingEquation p))) (ψ (J s)) = V.v σ * untiltNorm V (ψ (J (C.definingEquation p))) (ψ G) := by
  have hL' := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointIsLiftWithDistEqRadius V n S C j τ₀ J ε ψ hL hG hbp).1
  have hd : IsDistinguished V (ψ (J (C.definingEquation p))) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C _ τ₀ hL'
  have UN := ChartDistanceProperties.untiltNormIsValuation V _ hd
  have hsc := v_constantCoeff_comp_sub_lt_one V hG hbp t₀
  have h1 : untiltNorm V (ψ (J (C.definingEquation p))) (ψ (J t₀)) = 1 := by
    refine le_antisymm (UN.2.2.2.2.2.1 _) (not_lt.1 fun h => ht₀ ?_)
    have h2 := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltNorm_lt_one_iff hd _).1 h
    have e : WittVector.constantCoeff (j t₀) =
        WittVector.constantCoeff (ψ (J t₀)) -
          WittVector.constantCoeff ((ψ.toRingHom.comp J) t₀ - j t₀) := by
      rw [map_sub]
      show _ = WittVector.constantCoeff (ψ (J t₀)) - (WittVector.constantCoeff (ψ (J t₀)) - _)
      ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 hsc)
  calc untiltNorm V (ψ (J (C.definingEquation p))) (ψ (J s))
      = untiltNorm V (ψ (J (C.definingEquation p))) (ψ (J t₀)) * untiltNorm V (ψ (J (C.definingEquation p))) (ψ (J s)) := by
        rw [h1, one_mul]
    _ = untiltNorm V (ψ (J (C.definingEquation p))) (ψ (J (t₀ * s))) := by rw [map_mul J, map_mul ψ, UN.2.1]
    _ = untiltNorm V (ψ (J (C.definingEquation p))) (ψ (MvPowerSeries.C (WittVector.teichmuller p σ) * G)) := by
        refine UN.2.2.2.2.2.2.1 _ _ ?_
        rw [heq, map_add, add_sub_cancel_left, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    _ = V.v σ * untiltNorm V (ψ (J (C.definingEquation p))) (ψ G) := by rw [map_mul, UN.2.1, algHom_apply_C, UN.1]

end VanishingLogCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
