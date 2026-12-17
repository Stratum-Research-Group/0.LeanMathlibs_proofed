import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

namespace SeminormPoint

variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

lemma seminorm_eq_untiltFieldNorm_of_mem (P : UntiltPoint V k K) {f : K} (h : f ∈ P.R) :
    P.seminorm f = (untiltFieldNorm V P.ξ (P.η ⟨f, h⟩) : ℝ) := by
  unfold UntiltPoint.seminorm; rw [dif_pos h]

noncomputable def toSeminormPoint (hC : UntiltFieldIsValued V) (P : UntiltPoint V k K) : LocalSeminorm k K where
  R := P.R
  v := P.seminorm
  junk x hx := by unfold UntiltPoint.seminorm; rw [dif_neg hx]
  nonneg x := by unfold UntiltPoint.seminorm; split_ifs <;> simp
  one := by
    obtain ⟨-, hD, hmul, -, h0, -, -⟩ := hC P.ξ P.dist
    have := hD
    rw [seminorm_eq_untiltFieldNorm_of_mem P P.R.one_mem]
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
    rw [seminorm_eq_untiltFieldNorm_of_mem P hx, seminorm_eq_untiltFieldNorm_of_mem P hy, seminorm_eq_untiltFieldNorm_of_mem P (P.R.mul_mem hx hy)]
    have e : (⟨x * y, P.R.mul_mem hx hy⟩ : P.R) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, map_mul, hmul, NNReal.coe_mul]
  add x hx y hy := by
    obtain ⟨-, -, -, hadd, -, -, -⟩ := hC P.ξ P.dist
    rw [seminorm_eq_untiltFieldNorm_of_mem P hx, seminorm_eq_untiltFieldNorm_of_mem P hy, seminorm_eq_untiltFieldNorm_of_mem P (P.R.add_mem hx hy)]
    have e : (⟨x + y, P.R.add_mem hx hy⟩ : P.R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, ← NNReal.coe_max, NNReal.coe_le_coe]
    exact hadd _ _
  triv c := by
    obtain ⟨-, -, -, -, -, -, hle⟩ := hC P.ξ P.dist
    have hm : algebraMap k K c ∈ P.R := P.R.algebraMap_mem c
    rw [seminorm_eq_untiltFieldNorm_of_mem P hm]
    have e : (⟨algebraMap k K c, hm⟩ : P.R) = algebraMap k P.R c := rfl
    rw [e, AlgHom.commutes, IsScalarTower.algebraMap_apply k (UntiltRing V P.ξ) (UntiltField V P.ξ)]
    have := (hle (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (algebraMap k (UntiltRing V P.ξ) c))).2 ⟨_, rfl⟩
    exact_mod_cast this
  supp x hx := by
    obtain ⟨-, -, -, -, h0, -, -⟩ := hC P.ξ P.dist
    rw [seminorm_eq_untiltFieldNorm_of_mem P hx, NNReal.coe_eq_zero, h0, P.ker ⟨x, hx⟩]

end SeminormPoint

theorem existsSeminormPointUnder (k : Type u) [CommRing k] : ExistsSeminormPointUnder k := by
  intro K _ _ _ p _ O _ _ _ V _ hC P
  exact ⟨SeminormPoint.toSeminormPoint hC P, rfl, fun _ => rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
