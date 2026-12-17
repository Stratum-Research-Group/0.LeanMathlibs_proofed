import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.UnramifiedLiftUniqueness

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace FormallyUnramifiedPowerSeriesLiftUnique

variable {σ : Type*} {B : Type*} [CommRing B]

def idealOfOrderGe (σ B : Type*) [CommRing B] (n : ℕ) : Ideal (MvPowerSeries σ B) where
  carrier := {F | ∀ d : σ →₀ ℕ, Finsupp.degree d < n → coeff d F = 0}
  add_mem' {F G} hF hG d hd := by rw [map_add, hF d hd, hG d hd, add_zero]
  zero_mem' d _ := by simp
  smul_mem' c F hF d hd := by
    classical
    rw [smul_eq_mul, coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h1 : Finsupp.degree (p.1 + p.2) = Finsupp.degree p.1 + Finsupp.degree p.2 := map_add _ _ _
    rw [hp] at h1
    rw [hF p.2 (by omega), mul_zero]

theorem mul_mem_idealOfOrderGe {m n : ℕ} {F G : MvPowerSeries σ B} (hF : F ∈ idealOfOrderGe σ B m)
    (hG : G ∈ idealOfOrderGe σ B n) : F * G ∈ idealOfOrderGe σ B (m + n) := by
  classical
  intro d hd
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h1 : Finsupp.degree (p.1 + p.2) = Finsupp.degree p.1 + Finsupp.degree p.2 := map_add _ _ _
  rw [hp] at h1
  by_cases h : Finsupp.degree p.1 < m
  · rw [hF p.1 h, zero_mul]
  · rw [hG p.2 (by omega), mul_zero]

theorem idealOfOrderGe_sq_le_succ {n : ℕ} (hn : 1 ≤ n) : idealOfOrderGe σ B n ^ 2 ≤ idealOfOrderGe σ B (n + 1) := by
  rw [pow_two, Ideal.mul_le]
  intro F hF G hG d hd
  exact mul_mem_idealOfOrderGe hF hG d (by omega)

end FormallyUnramifiedPowerSeriesLiftUnique

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.FormallyUnramifiedPowerSeriesLiftUnique in
theorem formallyUnramifiedPowerSeriesLiftUnique : FormallyUnramifiedPowerSeriesLiftUnique.{u} := by
  intro P E B _ _ _ _ _ σ _ f g hP h0
  let _ : Algebra P (MvPowerSeries σ B) := (f.comp (algebraMap P E)).toAlgebra
  let f' : E →ₐ[P] MvPowerSeries σ B := { f with commutes' := fun r => rfl }
  let g' : E →ₐ[P] MvPowerSeries σ B :=
    { g with commutes' := fun r => (RingHom.congr_fun hP r).symm }
  have key : ∀ n, 1 ≤ n → ∀ x, f x - g x ∈ idealOfOrderGe σ B n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro x d hd
      have hd0 : d = 0 := by
        have : Finsupp.degree d = 0 := by omega
        exact (Finsupp.degree_eq_zero_iff d).mp this
      subst hd0
      rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0 x, sub_self]
    | succ n hn ih =>
      let I := idealOfOrderGe σ B (n + 1)
      let K : Ideal (MvPowerSeries σ B ⧸ I) := (idealOfOrderGe σ B n).map (Ideal.Quotient.mk I)
      have hK : IsNilpotent K := by
        refine ⟨2, ?_⟩
        rw [Ideal.zero_eq_bot, ← le_bot_iff, ← Ideal.map_pow]
        refine (Ideal.map_mono (idealOfOrderGe_sq_le_succ hn)).trans ?_
        rw [Ideal.map_le_iff_le_comap]
        intro F hF
        rw [Ideal.mem_comap, Ideal.mem_bot]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hF
      have heq : (Ideal.Quotient.mkₐ P I).comp f' = (Ideal.Quotient.mkₐ P I).comp g' := by
        apply Algebra.FormallyUnramified.ext (I := K) hK
        intro x
        rw [Ideal.Quotient.eq]
        have : (Ideal.Quotient.mkₐ P I).comp f' x - (Ideal.Quotient.mkₐ P I).comp g' x =
            Ideal.Quotient.mk I (f x - g x) := by simp [f', g']
        rw [this]
        exact Ideal.mem_map_of_mem _ (ih x)
      intro x
      have := AlgHom.congr_fun heq x
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
      exact Ideal.Quotient.eq.mp this
  ext x d
  have := key (Finsupp.degree d + 1) (by omega) x d (by omega)
  rwa [map_sub, sub_eq_zero] at this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
