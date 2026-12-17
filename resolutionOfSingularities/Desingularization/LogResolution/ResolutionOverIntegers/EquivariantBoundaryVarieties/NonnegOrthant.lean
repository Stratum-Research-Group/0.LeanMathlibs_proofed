import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialUnitFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLoci
open scoped BigOperators
open IsLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

def nonnegOrthant (t : ℕ) : AddSubmonoid (Fin t → ℤ) where
  carrier := {a | ∀ i, 0 ≤ a i}
  add_mem' ha hb i := add_nonneg (ha i) (hb i)
  zero_mem' _ := le_rfl

theorem single_mem_nonnegOrthant {t : ℕ} (i : Fin t) : (Pi.single i 1 : Fin t → ℤ) ∈ nonnegOrthant t := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem eq_sum_toNat_smul_single_of_mem_nonnegOrthant {t : ℕ} (a : Fin t → ℤ) (ha : a ∈ nonnegOrthant t) :
    a = ∑ i, (a i).toNat • (Pi.single i 1 : Fin t → ℤ) := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [Int.toNat_of_nonneg (ha j)]
  · intro i _ hij; simp [Ne.symm hij]
  · simp

theorem nonnegOrthant_fg (t : ℕ) : (nonnegOrthant t).FG := by
  classical
  let s := Finset.univ.image (fun i => (Pi.single i 1 : Fin t → ℤ))
  refine (AddSubmonoid.fg_iff _).2 ⟨↑s, le_antisymm ?_ ?_, s.finite_toSet⟩
  · rw [AddSubmonoid.closure_le]
    intro a ha
    simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha
    obtain ⟨i, rfl⟩ := ha
    exact single_mem_nonnegOrthant i
  · intro a ha
    rw [eq_sum_toNat_smul_single_of_mem_nonnegOrthant a ha]
    exact AddSubmonoid.sum_mem _ fun i _ =>
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp [s])) _

theorem mem_nonnegOrthant_of_nsmul_mem (t : ℕ) : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ nonnegOrthant t → a ∈ nonnegOrthant t := by
  intro a n hn h i
  have := h i
  simp only [Pi.smul_apply, nsmul_eq_mul] at this
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  exact nonneg_of_mul_nonneg_right (by linarith) hn'

theorem closure_nonnegOrthant_eq_top (t : ℕ) : AddSubgroup.closure (nonnegOrthant t : Set (Fin t → ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  have e : a = (fun i => ((a i).toNat : ℤ)) - (fun i => ((-a i).toNat : ℤ)) := by
    funext i; simp only [Pi.sub_apply]; omega
  rw [e]
  refine AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ?_) (AddSubgroup.subset_closure ?_) <;>
    intro i <;> positivity

variable {K : Type u} [Field K]

def unitsOfNeZero {t : ℕ} (x : Fin t → K) (hx0 : ∀ i, x i ≠ 0) : Fin t → Kˣ := fun i => Units.mk0 (x i) (hx0 i)

theorem coe_prod_unitsOfNeZero_zpow_of_mem_nonnegOrthant {t : ℕ} (x : Fin t → K) (hx0 : ∀ i, x i ≠ 0) (a : Fin t → ℤ) (ha : a ∈ nonnegOrthant t) :
    ((∏ i, unitsOfNeZero x hx0 i ^ a i : Kˣ) : K) = monomial x (fun i => (a i).toNat) := by
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, unitsOfNeZero, Units.val_mk0, monomial]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg (ha i)]

theorem coe_prod_unitsOfNeZero_natCast_zpow {t : ℕ} (x : Fin t → K) (hx0 : ∀ i, x i ≠ 0) (b : Fin t → ℕ) :
    ((∏ i, unitsOfNeZero x hx0 i ^ ((b i : ℕ) : ℤ) : Kˣ) : K) = monomial x b := by
  rw [coe_prod_unitsOfNeZero_zpow_of_mem_nonnegOrthant x hx0 (fun i => (b i : ℤ)) (fun i => by positivity)]
  simp

variable {k : Type u} [CommRing k] [Algebra k K]

theorem monomial_mem {R : Subalgebra k K} {t : ℕ} {x : Fin t → K} (hx : ∀ i, x i ∈ R) (b : Fin t → ℕ) : monomial x b ∈ R :=
  Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hx i) _

theorem coe_monomial {R : Subalgebra k K} {t : ℕ} (x : Fin t → R) (b : Fin t → ℕ) :
    ((monomial x b : R) : K) = monomial (fun i => (x i : K)) b := by
  simp [monomial]

theorem mem_radicalIn_singleton_iff {R : Subalgebra k K} (m z : R) :
    (z : K) ∈ radicalIn R {(m : K)} ↔ z ∈ (Ideal.span {m}).radical := by
  have e : ({(m : K)} : Set K) = Subtype.val '' ({m} : Set R) := by simp
  constructor
  · rintro ⟨-, n, hn⟩
    rw [e, show ((z : K) ^ n) = ((z ^ n : R) : K) by simp, MonomialDegreeIdeal.coe_mem_spanIn_iff] at hn
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨z.2, n, ?_⟩
    rw [e, show ((z : K) ^ n) = ((z ^ n : R) : K) by simp, MonomialDegreeIdeal.coe_mem_spanIn_iff]
    exact hn

theorem spanIn_subset_radicalIn_singleton {R : Subalgebra k K} (m : R) {T : Set K} (hT : T ⊆ radicalIn R {(m : K)}) :
    spanIn R T ⊆ radicalIn R {(m : K)} := by
  intro w hw
  unfold spanIn at hw
  rw [SetLike.mem_coe] at hw
  induction hw using Submodule.span_induction with
  | mem y hy => exact hT hy
  | zero => exact (mem_radicalIn_singleton_iff m 0).2 (Ideal.zero_mem _)
  | add a b _ _ ha hb =>
    have haR : a ∈ R := ha.1
    have hbR : b ∈ R := hb.1
    have := (mem_radicalIn_singleton_iff m (⟨a, haR⟩ + ⟨b, hbR⟩)).2
      (Ideal.add_mem _ ((mem_radicalIn_singleton_iff m ⟨a, haR⟩).1 ha) ((mem_radicalIn_singleton_iff m ⟨b, hbR⟩).1 hb))
    simpa using this
  | smul c a _ ha =>
    have haR : a ∈ R := ha.1
    have := (mem_radicalIn_singleton_iff m (c * ⟨a, haR⟩)).2 (Ideal.mul_mem_left _ c ((mem_radicalIn_singleton_iff m ⟨a, haR⟩).1 ha))
    simpa [Subalgebra.smul_def] using this

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus
