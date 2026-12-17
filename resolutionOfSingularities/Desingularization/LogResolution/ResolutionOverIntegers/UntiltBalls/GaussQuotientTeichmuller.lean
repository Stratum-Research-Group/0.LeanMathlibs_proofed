import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap

open WittVector MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem nontrivial_of_perfectCompleteValuation (_V : PerfectCompleteValuation p O) : Nontrivial O :=
  CharP.nontrivial_of_char_ne_one (R := O) (Fact.out : Nat.Prime p).ne_one

theorem isDomain_of_perfectCompleteValuation (V : PerfectCompleteValuation p O) : IsDomain O := by
  have := nontrivial_of_perfectCompleteValuation V
  have : NoZeroDivisors O := ⟨fun {a b} hab => by
    have h := congrArg V.v hab
    rw [map_mul, map_zero, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (V.eq_zero _ h)
    · exact Or.inr (V.eq_zero _ h)⟩
  exact NoZeroDivisors.to_isDomain O

theorem constantCoeff_teichmuller (a : O) : constantCoeff (WittVector.teichmuller p a) = a := by
  rw [constantCoeff_apply, teichmuller_coeff_zero]

theorem constantCoeff_p_eq_zero : constantCoeff (p : WittVector p O) = 0 := by
  rw [map_natCast, CharP.cast_eq_zero]

theorem exists_eq_p_mul_of_constantCoeff_eq_zero (x : WittVector p O) (hx : constantCoeff x = 0) :
    ∃ y : WittVector p O, x = (p : WittVector p O) * y := by
  have hmem : x ∈ RingHom.ker (constantCoeff : WittVector p O →+* O) := hx
  rw [ker_constantCoeff, Ideal.mem_span_singleton] at hmem
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y, hy⟩

theorem p_ne_zero (V : PerfectCompleteValuation p O) : (p : WittVector p O) ≠ 0 := by
  have := nontrivial_of_perfectCompleteValuation V
  intro h
  have h1 := coeff_p_one (p := p) (R := O)
  rw [h, zero_coeff] at h1
  exact zero_ne_one h1

theorem teichmuller_ne_zero {a : O} (ha : a ≠ 0) : (WittVector.teichmuller p a) ≠ 0 := by
  intro h
  apply ha
  rw [← constantCoeff_teichmuller (p := p) a, h, map_zero]

theorem distinguishedPowerSeries_eq_of_eq_mul {n : ℕ} (π₀ ϖ c : O) (hc : π₀ = ϖ * c)
    (h : MvPowerSeries (Fin n) (WittVector p O)) :
    distinguishedPowerSeries π₀ h = C (p : WittVector p O) - C (WittVector.teichmuller p ϖ) *
      C (WittVector.teichmuller p c) * h := by
  simp only [distinguishedPowerSeries, hc, map_mul, ← c_eq_algebraMap]

theorem map_constantCoeff_C {n : ℕ} (a : WittVector p O) :
    MvPowerSeries.map (σ := Fin n) (WittVector.constantCoeff : WittVector p O →+* O) (C a) =
      C (WittVector.constantCoeff a) :=
  map_C _ _

theorem mem_span_distinguishedPowerSeries_of_teichmuller_mul_mem (V : PerfectCompleteValuation p O) {n : ℕ} (π₀ ϖ : O)
    (h f : MvPowerSeries (Fin n) (WittVector p O))
    (hϖ : ϖ ≠ 0) (hle : V.v π₀ ≤ V.v ϖ)
    (hf : algebraMap (WittVector p O) _ (WittVector.teichmuller p ϖ) * f ∈
      Ideal.span {distinguishedPowerSeries π₀ h}) : f ∈ Ideal.span {distinguishedPowerSeries π₀ h} := by
  have := isDomain_of_perfectCompleteValuation V
  obtain ⟨c, hc⟩ := V.dvd_of_le π₀ ϖ hle
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hf
  rw [distinguishedPowerSeries_eq_of_eq_mul π₀ ϖ c hc h] at hg ⊢
  change g * (C (p : WittVector p O) - C (WittVector.teichmuller p ϖ) *
    C (WittVector.teichmuller p c) * h) = C (WittVector.teichmuller p ϖ) * f at hg
  let φ : MvPowerSeries (Fin n) (WittVector p O) →+* MvPowerSeries (Fin n) O :=
    MvPowerSeries.map WittVector.constantCoeff
  have hg' := congrArg φ hg
  simp only [φ, map_mul, map_sub, map_constantCoeff_C, constantCoeff_teichmuller, constantCoeff_p_eq_zero, map_zero] at hg'
  have hCϖ : (C ϖ : MvPowerSeries (Fin n) O) ≠ 0 := by
    rw [Ne, ← map_zero C, C_inj]; exact hϖ
  have h0 : φ (f + C (WittVector.teichmuller p c) * h * g) = 0 := by
    simp only [φ, map_mul, map_add, map_constantCoeff_C, constantCoeff_teichmuller]
    have : C ϖ * (MvPowerSeries.map WittVector.constantCoeff f +
        C c * MvPowerSeries.map WittVector.constantCoeff h *
          MvPowerSeries.map WittVector.constantCoeff g) = 0 := by
      linear_combination -hg'
    exact (mul_eq_zero.mp this).resolve_left hCϖ
  have hk : ∀ m, ∃ y : WittVector p O,
      MvPowerSeries.coeff m (f + C (WittVector.teichmuller p c) * h * g) =
        (p : WittVector p O) * y := fun m => by
    apply exists_eq_p_mul_of_constantCoeff_eq_zero
    have := congrArg (MvPowerSeries.coeff m) h0
    rwa [coeff_map, map_zero] at this
  choose k hk using hk
  let K : MvPowerSeries (Fin n) (WittVector p O) := k
  have hK : f + C (WittVector.teichmuller p c) * h * g = C (p : WittVector p O) * K := by
    ext m; rw [coeff_C_mul, hk m]; rfl
  have hP : (C (p : WittVector p O) : MvPowerSeries (Fin n) (WittVector p O)) ≠ 0 := by
    rw [Ne, ← map_zero C, C_inj]; exact p_ne_zero V
  have hT : (C (WittVector.teichmuller p ϖ) : MvPowerSeries (Fin n) (WittVector p O)) ≠ 0 := by
    rw [Ne, ← map_zero C, C_inj]; exact teichmuller_ne_zero hϖ
  have e1 : C (p : WittVector p O) * (g - C (WittVector.teichmuller p ϖ) * K) = 0 := by
    linear_combination hg + C (WittVector.teichmuller p ϖ) * hK
  have hgk := sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left hP)
  have e2 : C (WittVector.teichmuller p ϖ) * (f - (C (p : WittVector p O) -
      C (WittVector.teichmuller p ϖ) * C (WittVector.teichmuller p c) * h) * K) = 0 := by
    rw [hgk] at hg
    linear_combination -hg
  have hf' := sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left hT)
  rw [hf']
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem gaussQuotTeichmullerTorsionFree (V : PerfectCompleteValuation p O) (n : ℕ) : GaussQuotTeichmullerTorsionFree V n :=
  fun π₀ ϖ h f _ hϖ hle hf => PowerSeriesReductionMap.mem_span_distinguishedPowerSeries_of_teichmuller_mul_mem V π₀ ϖ h f hϖ hle hf

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
