import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GaussExtensionPushData
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IteratedExpansion
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem X_mem_polynomialsIn (S : Subalgebra vk.integer K) {σ : Type} (i : σ) :
    (X i : MvPowerSeries σ K) ∈ polynomialSubalgebra S σ :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem C_mem_polynomialsIn {S : Subalgebra vk.integer K} {σ : Type} {f : K} (hf : f ∈ S) :
    (C f : MvPowerSeries σ K) ∈ polynomialSubalgebra S σ :=
  Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)

noncomputable def prodOneAddXPow (N : ℕ) (M : ℕ) : MvPowerSeries (Fin N) K := ∏ i : Fin N, (1 + X i) ^ M

theorem unitSeries_mem_polynomialsIn (S : Subalgebra vk.integer K) (N M : ℕ) :
    (prodOneAddXPow N M : MvPowerSeries (Fin N) K) ∈ polynomialSubalgebra S (Fin N) :=
  Subalgebra.prod_mem _ fun i _ =>
    Subalgebra.pow_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _) (X_mem_polynomialsIn S i)) _

theorem constantCoeff_unitSeries (N M : ℕ) : constantCoeff (prodOneAddXPow N M : MvPowerSeries (Fin N) K) = 1 := by
  simp [prodOneAddXPow, map_prod]

theorem prod_one_add_X_pow_eq_mul (N : ℕ) (a : Fin N → ℕ) (m : ℕ) (ha : ∀ i, a i ≤ m) :
    (∏ i : Fin N, ((1 : MvPowerSeries (Fin N) K) + X i) ^ m) =
      (∏ i : Fin N, ((1 : MvPowerSeries (Fin N) K) + X i) ^ (m - a i)) * ∏ i : Fin N, ((1 : MvPowerSeries (Fin N) K) + X i) ^ a i := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Nat.sub_add_cancel (ha i)]

theorem exists_unitSeries_mul_expansion_mem_polynomialsIn {j : ℕ} {G : TorusGrading vk K j} {tor : LocalPresentation vk K} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsTorusPresentation G tor) {S : Subalgebra vk.integer K}
    (hS : G.IsHomogeneousSubalgebra S) {f : K} (hf : f ∈ S) : ∃ M : ℕ, ∀ n : ℕ, prodOneAddXPow tor.N (M + n) * tor.τ f ∈ polynomialSubalgebra S (Fin tor.N) := by
  obtain ⟨-, -, hN, hτ⟩ := h
  have hf' : f ∈ ⨆ l, (G.pc l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule S := hS (by simpa using hf)
  refine Submodule.iSup_induction _ (motive := fun x => ∃ M : ℕ, ∀ n : ℕ,
    prodOneAddXPow tor.N (M + n) * tor.τ x ∈ polynomialSubalgebra S (Fin tor.N)) hf' ?_ ?_ ?_
  · intro l x hx
    obtain ⟨hxl, hxS⟩ := Submodule.mem_inf.1 hx
    have hxS' : x ∈ S := by simpa using hxS
    let a : Fin tor.N → ℕ := fun i => (-l (Fin.cast hN i)).toNat
    refine ⟨∑ i, a i, fun n => ?_⟩
    have hle : ∀ i, a i ≤ ∑ i, a i + n := fun i =>
      le_trans (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (Nat.le_add_right _ _)
    have e := hτ l x hxl
    rw [prodOneAddXPow, prod_one_add_X_pow_eq_mul tor.N a _ hle, mul_assoc, mul_comm _ (tor.τ x), e]
    refine Subalgebra.mul_mem _ ?_ (Subalgebra.mul_mem _ (C_mem_polynomialsIn hxS') ?_)
    · exact Subalgebra.prod_mem _ fun i _ =>
        Subalgebra.pow_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _) (X_mem_polynomialsIn S i)) _
    · exact Subalgebra.prod_mem _ fun i _ =>
        Subalgebra.pow_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _) (X_mem_polynomialsIn S i)) _
  · exact ⟨0, fun n => by rw [map_zero, mul_zero]; exact Subalgebra.zero_mem _⟩
  · rintro x y ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
    refine ⟨M₁ + M₂, fun n => ?_⟩
    rw [map_add, mul_add]
    have e₁ : M₁ + M₂ + n = M₁ + (M₂ + n) := by omega
    have e₂ : M₁ + M₂ + n = M₂ + (M₁ + n) := by omega
    refine Subalgebra.add_mem _ ?_ ?_
    · rw [e₁]; exact h₁ _
    · rw [e₂]; exact h₂ _

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IteratedExpansion
