import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StratumMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CoefficientDivisibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ReductionWithLiftedGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace TeichmullerRescaling

theorem rescale_C {σ R : Type*} [CommRing R] (a : σ → R) (x : R) :
    rescale a (C x : MvPowerSeries σ R) = C x := by
  classical
  refine MvPowerSeries.ext fun I => ?_
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · rw [h, Finsupp.prod_zero_index, one_mul]
  · rw [mul_zero]

theorem rescale_X_of_eq_one {σ R : Type*} [CommRing R] (a : σ → R) (i : σ) (hi : a i = 1) :
    rescale a (X i : MvPowerSeries σ R) = X i := by
  classical
  refine MvPowerSeries.ext fun I => ?_
  rw [coeff_rescale, coeff_X]
  split_ifs with h
  · rw [h, Finsupp.prod_single_index (by simp), hi, one_pow, one_mul]
  · rw [mul_zero]

end TeichmullerRescaling

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerRescaling in
theorem valuation_constantCoeff_coeff_lt_one_of_vanishingLogCoordinates (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type w} [CommRing S] (C : StrictLogChart p n S)
    (j : S →+* WittVector p O)
    (τ₀ : Fin n → O) (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (hL : IsLift V C j τ₀)
    (hG : IsFormalExpansionMap C j J)
    (f : S) (I : Fin n →₀ ℕ) (hI : ∃ i ∈ vanishingLogCoordinates V C τ₀, I i ≠ 0) :
    V.v (WittVector.constantCoeff (MvPowerSeries.coeff I (J f))) < 1 := by
  classical
  have := UntiltLocalRing.isLocalRing V
  set φ : WittVector p O →+* IsLocalRing.ResidueField O :=
    (IsLocalRing.residue O).comp WittVector.constantCoeff with hφ
  have hres : ∀ x : WittVector p O, φ x = 0 ↔ V.v (WittVector.constantCoeff x) < 1 := by
    intro x
    rw [hφ, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      UntiltLocalRing.mem_nonunits_iff_v_lt_one]
  set a : Fin n → IsLocalRing.ResidueField O := fun i => if i ∈ vanishingLogCoordinates V C τ₀ then 0 else 1
    with ha
  set J1 : S →+* MvPowerSeries (Fin n) (IsLocalRing.ResidueField O) :=
    (MvPowerSeries.map φ).comp J with hJ1
  set J2 := (rescale a).comp J1 with hJ2
  have hcc1 : constantCoeff.comp J1 = φ.comp j := by
    ext s
    simp only [hJ1, RingHom.comp_apply, constantCoeff_map, hG.1 s]
  have hcc2 : constantCoeff.comp J2 = φ.comp j := by
    rw [← hcc1]
    ext s
    simp only [hJ2, RingHom.comp_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
      Finsupp.prod_zero_index, one_mul]
  have hJt : ∀ i, J1 (C.coord i) =
      MvPowerSeries.C (φ (j (C.coord i))) + MvPowerSeries.C (φ (j (C.logFactor i))) * X i := by
    intro i
    rw [hJ1, RingHom.comp_apply, hG.2 i, map_add, map_mul, MvPowerSeries.algebraMap_apply,
      MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply,
      MvPowerSeries.map_C, MvPowerSeries.map_C, MvPowerSeries.map_X]
  have hfix : ∀ i, rescale a (J1 (C.coord i)) = J1 (C.coord i) := by
    intro i
    by_cases hi : i ∈ vanishingLogCoordinates V C τ₀
    · obtain ⟨hix, hτ⟩ := Finset.mem_filter.mp hi
      obtain ⟨w, _, hw⟩ := hL.1 i hix
      have h0 : φ (j (C.coord i)) = 0 := by
        rw [hres, hw, map_mul, PowerSeriesReductionMap.constantCoeff_teichmuller, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (V.le_one _)) hτ
      have hν : C.logFactor i = C.coord i := by rw [StrictLogChart.logFactor, if_pos hix]
      rw [hJt, hν, h0, map_zero, zero_mul, add_zero, map_zero]
    · have hai : a i = 1 := by rw [ha]; exact if_neg hi
      rw [hJt, map_add, map_mul, rescale_C, rescale_C, rescale_X_of_eq_one a i hai]
  haveI := UntiltNormEstimates.isHausdorff_span_C_sup_ker_constantCoeff (σ := Fin n) (0 : IsLocalRing.ResidueField O)
    (fun x hx => zero_dvd_iff.1 (Ideal.mem_span_singleton.1 (by simpa only [pow_one] using hx 1)))
  have hp0 : ((p : ℕ) : MvPowerSeries (Fin n) (IsLocalRing.ResidueField O)) = 0 := by
    rw [← map_natCast (MvPowerSeries.C (σ := Fin n) (R := IsLocalRing.ResidueField O)),
      ← map_natCast (IsLocalRing.residue O), CharP.cast_eq_zero, map_zero, map_zero]
  have hp : ((p : ℕ) : MvPowerSeries (Fin n) (IsLocalRing.ResidueField O)) ^ 1 ∈
      Ideal.span {MvPowerSeries.C (0 : IsLocalRing.ResidueField O)} ⊔
        RingHom.ker (constantCoeff (σ := Fin n) (R := IsLocalRing.ResidueField O)) := by
    rw [pow_one, hp0]; exact Ideal.zero_mem _
  have hinj := NilpotentLifting.injective_toReductionWithLiftedGenerators (t := fun i => C.coord i)
    (NilpotentLifting.isPBasisSpanningModPrime_of_isPBasis (show NilpotentLifting.IsPAdicPBasisPair p (fun i => C.coord i) from C.fpair).2.2) _ hp
    (RingHom.ker (constantCoeff (σ := Fin n) (R := IsLocalRing.ResidueField O))) le_sup_right
  have heq : J2 = J1 := by
    apply hinj
    refine Subtype.ext (Prod.ext (RingHom.ext fun s => Ideal.Quotient.eq.mpr ?_)
      (funext fun i => hfix i))
    rw [RingHom.mem_ker, map_sub, ← RingHom.comp_apply constantCoeff J2, hcc2,
      ← RingHom.comp_apply constantCoeff J1, hcc1, sub_self]
  have e := congrArg (MvPowerSeries.coeff I) (RingHom.congr_fun heq f)
  rw [hJ2, RingHom.comp_apply, coeff_rescale] at e
  have h0 : (I.prod fun i m => a i ^ m) = 0 := by
    obtain ⟨i, hi, hIi⟩ := hI
    refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hIi) ?_
    rw [ha]
    simp only [if_pos hi]
    exact zero_pow hIi
  rw [h0, zero_mul, hJ1, RingHom.comp_apply, coeff_map] at e
  exact (hres _).mp e.symm

theorem stratumMapWellDefinedInjective_of_stratumMapInjective (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] (hSI : StratumMapInjective V n S) :
    StratumMapWellDefinedInjective V n S :=
  fun C j τ₀ J hL hG f => ⟨fun I hI => valuation_constantCoeff_coeff_lt_one_of_vanishingLogCoordinates V C j τ₀ J hL hG f I hI, hSI C j τ₀ J hL hG f⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
