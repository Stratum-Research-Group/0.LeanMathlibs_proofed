import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ValuationSubalgebraDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup

def nonnegOrthant (r : ℕ) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | ∀ i, 0 ≤ a i}
  add_mem' := fun ha hb i => add_nonneg (ha i) (hb i)
  zero_mem' := fun _ => le_rfl

theorem mem_nonnegOrthant {r : ℕ} {a : Fin r → ℤ} : a ∈ nonnegOrthant r ↔ ∀ i, 0 ≤ a i := Iff.rfl

theorem isInterior_const_one {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i) :
    IsInterior Q (fun _ => 1) := by
  refine ⟨(hQ _).2 (fun _ => zero_le_one), fun a ha => ⟨∑ i, (a i).toNat, (hQ _).2 (fun i => ?_)⟩⟩
  have h1 : ((a i).toNat : ℤ) ≤ ((∑ l, (a l).toNat : ℕ) : ℤ) := by
    exact_mod_cast Finset.single_le_sum (f := fun l => (a l).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : a i ≤ ((a i).toNat : ℤ) := Int.self_le_toNat _
  rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, mul_one]
  omega

theorem isProdNatOrthant_nonnegOrthant {r₁ b : ℕ} {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)} (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i) :
    IsProdNatOrthant Q (nonnegOrthant r₁) := by
  intro q
  rw [hQ, mem_nonnegOrthant]
  constructor
  · intro h; exact ⟨fun i => h _, fun j => h _⟩
  · rintro ⟨h1, h2⟩ i
    induction i using Fin.addCases with
    | left i => exact h1 i
    | right j => exact h2 j

theorem eq_append_of_natAdd_eq_zero {r₁ b : ℕ} (α : Fin (r₁ + b) → ℤ) (h : ∀ j, α (Fin.natAdd r₁ j) = 0) :
    α = Fin.append (fun i => α (Fin.castAdd b i)) 0 := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [Fin.append_left]
  | right j => simp [Fin.append_right, h j]

theorem const_one_eq_append {r₁ b : ℕ} : (fun _ => (1 : ℤ) : Fin (r₁ + b) → ℤ) = Fin.append (fun _ => (1 : ℤ)) 1 := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [Fin.append_left]
  | right j => simp [Fin.append_right]

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_mem_of_nonneg {R' : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ} (he : ∀ i, (e i : K) ∈ R') {a : Fin r → ℤ}
    (ha : ∀ i, 0 ≤ a i) : unitMonomial e a ∈ R' := by
  unfold unitMonomial; rw [Units.coe_prod]; refine Subalgebra.prod_mem _ (fun i _ => ?_)
  rw [Units.val_zpow_eq_zpow_val, ← Int.toNat_of_nonneg (ha i), zpow_natCast]; exact R'.pow_mem (he i) _

theorem unitMonomial_add_eq_mul {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  unfold unitMonomial; rw [← Units.val_mul, ← Finset.prod_mul_distrib]; congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_); rw [Pi.add_apply, zpow_add]

theorem unitMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  induction n with
  | zero => simp [unitMonomial]
  | succ n ih => rw [succ_nsmul, unitMonomial_add_eq_mul, ih, pow_succ]

theorem radicalIn_unitMonomial_subset_of_one_le {R' : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ} (he : ∀ i, (e i : K) ∈ R') {β β' : Fin r → ℤ}
    (hβ : ∀ i, 0 ≤ β i) (hβ' : ∀ i, 1 ≤ β' i) : radicalIn R' {unitMonomial e β'} ⊆ radicalIn R' {unitMonomial e β} := by
  apply Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop.radicalIn_singleton_subset
  set n := ∑ i, (β i).toNat
  have hd : ∀ i, 0 ≤ (n • β' - β) i := by
    intro i
    have h1 : ((β i).toNat : ℤ) ≤ ((n : ℕ) : ℤ) := by
      exact_mod_cast Finset.single_le_sum (f := fun l => (β l).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : β i ≤ ((β i).toNat : ℤ) := Int.self_le_toNat _
    have h3 := hβ' i
    rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
    nlinarith
  refine ⟨unitMonomial_mem_of_nonneg he (fun i => le_trans zero_le_one (hβ' i)), n, ?_⟩
  rw [← unitMonomial_nsmul, show n • β' = β + (n • β' - β) by abel, unitMonomial_add_eq_mul]
  exact Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop.mem_spanIn_singleton_iff.2 ⟨_, unitMonomial_mem_of_nonneg he hd, by ring⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup
