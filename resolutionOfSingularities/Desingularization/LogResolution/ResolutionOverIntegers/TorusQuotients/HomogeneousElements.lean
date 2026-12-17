import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SubalgebraLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroRootGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorNormalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LastWeightHomogeneity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']

theorem zpow_mem_of_inv_mem {A : Subalgebra k K'} {x : K'} (hx : x ∈ A) (hx' : x⁻¹ ∈ A) (n : ℤ) : x ^ n ∈ A := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact pow_mem hx m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem hx' m

theorem isHomogeneous_bot {j : ℕ} (G : TorusGrading k K' j) : G.IsHomogeneous (⊥ : Subalgebra k K') := by
  intro x hx
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hx
  apply Submodule.mem_iSup_of_mem 0
  refine Submodule.mem_inf.2 ⟨?_, hx⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c G.one

theorem adjoin_bot_union (S : Set K') :
    Algebra.adjoin k (((⊥ : Subalgebra k K') : Set K') ∪ S) = Algebra.adjoin k S := by
  apply le_antisymm
  · exact Algebra.adjoin_le (Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra k K') ≤ _) hx)
      Algebra.subset_adjoin)
  · exact Algebra.adjoin_mono Set.subset_union_right

theorem mem_spanIn_homogeneous_of_lastWeight_unit [FaithfulSMul k K'] (hGrad : GradingProperties k) {j : ℕ} (G : TorusGrading k K' (j + 1)) {A R : Subalgebra k K'}
    (hAinv : G.IsHomogeneous A) (hRA : R ∈ spec A) {u : K'} {wu : Fin (j + 1) → ℤ} {r : ℕ} (hr : 0 < r)
    (hu : u ∈ G.pc wu) (hwu : wu (Fin.last j) = r) (huA : u ∈ A) (huA' : u⁻¹ ∈ A) (hu0 : u ≠ 0) (l : ℤ)
    {x : K'} (hxR : x ∈ R) {d : Fin j → ℤ} (hx : x ∈ G.pc (Fin.snoc d l)) :
    x ∈ spanIn R {y | y ∈ A ∧ ∃ d : Fin j → ℤ, y ∈ G.pc (Fin.snoc d l)} := by
  have hAR := RadiusTorsor.le_of_mem_spec hRA
  have hx1 : x ∈ spanIn R {1} := by
    have : x = (⟨x, hxR⟩ : R) • (1 : K') := by simp [Algebra.smul_def]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨h, hhA, ⟨wh, hwh⟩, hhU, hhx⟩ :=
    hGrad.denom hAinv hRA (S := {1}) (fun f hf => ⟨0, by rw [hf]; exact G.one⟩) ⟨_, hx⟩ hx1
  have hhxA : h * x ∈ A := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hhx
    rw [← ha]; simp [Algebra.smul_def]
  set m : ℤ := wh (Fin.last j)
  set y : K' := h ^ (r - 1) * u ^ (-m) * (h * x) with hy
  have hyA : y ∈ A := mul_mem (mul_mem (pow_mem hhA _) (zpow_mem_of_inv_mem huA huA' _)) hhxA
  have hyw : y ∈ G.pc (((r - 1 : ℕ) • wh + (-m) • wu) + (wh + Fin.snoc d l)) :=
    G.mul _ _ _ _ (G.mul _ _ _ _ (ExtendedGrading.pow_mem_piece hwh _) (ExtendedGrading.zpow_mem_piece hu _)) (G.mul _ _ _ _ hwh hx)
  have hlast : (((r - 1 : ℕ) • wh + (-m) • wu) + (wh + Fin.snoc d l) : Fin (j + 1) → ℤ) (Fin.last j) = l := by
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Fin.snoc_last, hwu, smul_eq_mul,
      nsmul_eq_mul]
    have : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    rw [this]; ring
  have hyS : y ∈ {y | y ∈ A ∧ ∃ d : Fin j → ℤ, y ∈ G.pc (Fin.snoc d l)} := by
    refine ⟨hyA, Fin.init (((r - 1 : ℕ) • wh + (-m) • wu) + (wh + Fin.snoc d l)), ?_⟩
    have e := Fin.snoc_init_self (α := fun _ => ℤ) (((r - 1 : ℕ) • wh + (-m) • wu) + (wh + Fin.snoc d l))
    rw [hlast] at e
    rw [e]; exact hyw
  have hh0 : h ≠ 0 := hhU.2.1
  have hinvR : (h⁻¹) ^ r * u ^ m ∈ R := mul_mem (pow_mem hhU.2.2 _) (zpow_mem_of_inv_mem (hAR huA) (hAR huA') _)
  have hxe : x = ((h⁻¹) ^ r * u ^ m) * y := by
    rw [hy]
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel, zpow_neg]
    have h1 : h ^ r' * h⁻¹ ^ r' = 1 := by rw [← mul_pow, mul_inv_cancel₀ hh0, one_pow]
    have h2 : u ^ m * (u ^ m)⁻¹ = 1 := mul_inv_cancel₀ (zpow_ne_zero _ hu0)
    calc x = x * (h * h⁻¹) * (h ^ r' * h⁻¹ ^ r') * (u ^ m * (u ^ m)⁻¹) := by
            rw [h1, h2, mul_inv_cancel₀ hh0]; ring
      _ = _ := by ring
  rw [hxe]
  have : ((h⁻¹) ^ r * u ^ m) * y = (⟨_, hinvR⟩ : R) • y := rfl
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hyS)

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LastWeightHomogeneity
