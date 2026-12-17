import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u
open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace UntiltPointSubalgebra
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
  {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {m : ℕ} {t : Fin m → Λ}

theorem seminorm_eq_untiltFieldNorm (P : UntiltPoint V Λ K t) {f : K} (h : f ∈ P.R) :
    P.seminorm f = (untiltFieldNorm V P.ξ (P.η ⟨f, h⟩) : ℝ) := by
  unfold UntiltPoint.seminorm; rw [dif_pos h]

noncomputable def toLocalSeminorm (hC : UntiltFieldIsValued V) (P : UntiltPoint V Λ K t) : LocalSeminorm Λ K where
  R := P.R
  v := P.seminorm
  junk x hx := by unfold UntiltPoint.seminorm; rw [dif_neg hx]
  nonneg x := by unfold UntiltPoint.seminorm; split_ifs <;> simp
  one := by
    obtain ⟨-, hD, hmul, -, h0, -, -⟩ := hC P.ξ P.dist
    have := hD
    rw [seminorm_eq_untiltFieldNorm P P.R.one_mem]
    have e : (⟨1, P.R.one_mem⟩ : P.R) = 1 := rfl
    rw [e, map_one]
    have h1 := hmul 1 1
    rw [one_mul] at h1
    have hne : untiltFieldNorm V P.ξ 1 ≠ 0 := fun h => one_ne_zero ((h0 1).1 h)
    have : untiltFieldNorm V P.ξ 1 = 1 := by
      have h2 : untiltFieldNorm V P.ξ 1 * 1 = untiltFieldNorm V P.ξ 1 * untiltFieldNorm V P.ξ 1 := by rw [mul_one]; exact h1
      exact (mul_left_cancel₀ hne h2).symm
    rw [this]; simp
  mul x hx y hy := by
    obtain ⟨-, -, hmul, -, -, -, -⟩ := hC P.ξ P.dist
    rw [seminorm_eq_untiltFieldNorm P hx, seminorm_eq_untiltFieldNorm P hy, seminorm_eq_untiltFieldNorm P (P.R.mul_mem hx hy)]
    have e : (⟨x * y, P.R.mul_mem hx hy⟩ : P.R) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, map_mul, hmul, NNReal.coe_mul]
  add x hx y hy := by
    obtain ⟨-, -, -, hadd, -, -, -⟩ := hC P.ξ P.dist
    rw [seminorm_eq_untiltFieldNorm P hx, seminorm_eq_untiltFieldNorm P hy, seminorm_eq_untiltFieldNorm P (P.R.add_mem hx hy)]
    have e : (⟨x + y, P.R.add_mem hx hy⟩ : P.R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, ← NNReal.coe_max, NNReal.coe_le_coe]
    exact hadd _ _
  triv c := by
    have hm : algebraMap Λ K c ∈ P.R := P.R.algebraMap_mem c
    rw [seminorm_eq_untiltFieldNorm P hm]
    have e : (⟨algebraMap Λ K c, hm⟩ : P.R) = algebraMap Λ P.R c := rfl
    rw [e]
    exact_mod_cast P.bdd c
  supp x hx := by
    obtain ⟨-, -, -, -, h0, -, -⟩ := hC P.ξ P.dist
    rw [seminorm_eq_untiltFieldNorm P hx, NNReal.coe_eq_zero, h0, P.ker ⟨x, hx⟩]

end UntiltPointSubalgebra

theorem untiltPointHasSeminorm (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : UntiltPointHasSeminorm Λ t := by
  intro K _ _ _ p _ O _ _ _ V hC P
  exact ⟨UntiltPointSubalgebra.toLocalSeminorm hC P, rfl, fun _ => rfl⟩

namespace FrobeniusLiftBase
namespace UntiltPointLocalSeminorm
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
  {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {m : ℕ} {t : Fin m → Λ}
theorem seminorm_eq_untiltFieldNorm (P : UntiltPoint V Λ K t) {f : K} (h : f ∈ P.R) : P.seminorm f = (untiltFieldNorm V P.ξ (P.η ⟨f, h⟩) : ℝ) :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.seminorm_eq_untiltFieldNorm P h
noncomputable abbrev toLocalSeminorm (hC : UntiltFieldIsValued V) (P : UntiltPoint V Λ K t) : LocalSeminorm Λ K := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm hC P
end UntiltPointLocalSeminorm
theorem untiltPointHasSeminorm_of_commRing (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : UntiltPointHasSeminorm Λ t := untiltPointHasSeminorm Λ t
end FrobeniusLiftBase

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
