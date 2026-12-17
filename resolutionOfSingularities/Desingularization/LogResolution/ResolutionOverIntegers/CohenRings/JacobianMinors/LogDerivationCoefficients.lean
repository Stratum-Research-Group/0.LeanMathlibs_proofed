import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.LogDerivation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p]

theorem wittVector_iInf_pow_smul_eq_bot : (⨅ k : ℕ, (Ideal.span {(p : WittVector p O)}) ^ k •
    (⊤ : Submodule (WittVector p O) (WittVector p O))) = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  apply WittVector.ext
  intro m
  have h := (Submodule.mem_iInf _).1 hy (m + 1)
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow] at h
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 h
  rw [WittVector.mul_pow_charP_coeff_zero a (Nat.lt_succ_self m)]
  simp

variable {A : Type w} [CommRing A] {n : ℕ}

theorem coeff_single_one_mul (f g : MvPowerSeries (Fin n) A) (k : Fin n) :
    MvPowerSeries.coeff (Finsupp.single k 1) (f * g) =
      MvPowerSeries.constantCoeff f * MvPowerSeries.coeff (Finsupp.single k 1) g +
      MvPowerSeries.coeff (Finsupp.single k 1) f * MvPowerSeries.constantCoeff g := by
  classical
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_cons, Finset.sum_map,
    Finset.sum_singleton, Function.Embedding.coe_prodMap, Prod.map, Finsupp.single_zero, Function.Embedding.coeFn_mk,
    Nat.succ_eq_add_one, zero_add, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [Function.Embedding.refl_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

end

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

theorem coeff_single_one_eq_logDerivation (C : StrictLogChart p n S) (j : S →+* WittVector p O) (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J) (k : Fin n) (s : S) :
    MvPowerSeries.coeff (Finsupp.single k 1) (J s) = j (C.logDerivation Fact.out k s) := by
  classical
  let δ : S →+ WittVector p O :=
    { toFun := fun s => MvPowerSeries.coeff (Finsupp.single k 1) (J s) - j (C.logDerivation Fact.out k s)
      map_zero' := by simp
      map_add' := fun a b => by simp only [map_add]; ring }
  have hδ : ∀ s, δ s = MvPowerSeries.coeff (Finsupp.single k 1) (J s) - j (C.logDerivation Fact.out k s) := fun s => rfl
  have hmul : ∀ a b, δ (a * b) = j a • δ b + j b • δ a := by
    intro a b
    simp only [hδ, map_mul, coeff_single_one_mul, hJ.1, Derivation.leibniz, smul_eq_mul, map_add]
    ring
  have hc : ∀ i, δ (C.coord i) = 0 := by
    intro i
    rw [hδ, hJ.2 i, StrictLogChart.logDerivation_coord]
    have hne : Finsupp.single k 1 ≠ (0 : Fin n →₀ ℕ) := Finsupp.single_ne_zero.2 one_ne_zero
    rw [← MvPowerSeries.c_eq_algebraMap, map_add, MvPowerSeries.coeff_C, if_neg hne, zero_add,
      MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
    by_cases hik : i = k
    · subst hik; simp
    · have : Finsupp.single k 1 ≠ Finsupp.single i 1 :=
        fun h => hik ((Finsupp.single_left_inj one_ne_zero).1 h).symm
      simp [this, hik]
  have h := map_eq_zero_of_map_pBasis_eq_zero p (Fact.out : p.Prime).pos j δ hmul C.coord (exists_sum_pow_mul_monomial_add_mul_of_isPAdicPBasisPair p C.coord C.fpair) hc wittVector_iInf_pow_smul_eq_bot s
  rw [hδ, sub_eq_zero] at h
  exact h

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound
