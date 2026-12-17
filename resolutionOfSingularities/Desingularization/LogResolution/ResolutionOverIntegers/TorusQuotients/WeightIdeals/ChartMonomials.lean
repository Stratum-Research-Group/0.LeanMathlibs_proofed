import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.DecompositionOfOne
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {a x : K} : x ∈ spanIn R {a} ↔ ∃ ρ ∈ R, x = ρ * a := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨ρ, rfl⟩; exact ⟨ρ, ρ.2, rfl⟩
  · rintro ⟨ρ, hρ, rfl⟩; exact ⟨⟨ρ, hρ⟩, rfl⟩

section
variable {R : Subalgebra k K} {F : K} (C : LogCoordinates R (spanIn R {F}))

noncomputable def monomial (a : Fin C.r → ℤ) : K := ((∏ i, C.e i ^ a i : Kˣ) : K)

theorem monomial_add (a b : Fin C.r → ℤ) : monomial C (a + b) = monomial C a * monomial C b := by
  simp only [monomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem monomial_zero : monomial C 0 = 1 := by simp [monomial]

theorem monomial_single (i : Fin C.r) : monomial C (Pi.single i 1) = (C.e i : K) := by
  unfold monomial
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem monomial_nsmul (n : ℕ) (a : Fin C.r → ℤ) : monomial C (n • a) = monomial C a ^ n := by
  induction n with
  | zero => simp [monomial_zero]
  | succ n ih => rw [succ_nsmul, monomial_add, ih, pow_succ]

variable (hC : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i)
include hC

theorem monomial_mem {a : Fin C.r → ℤ} (ha : ∀ i, 0 ≤ a i) : monomial C a ∈ R := C.mem a ((hC a).2 ha)

theorem chartUnits_mem (i : Fin C.r) : (C.e i : K) ∈ R := by
  rw [← monomial_single]; exact monomial_mem C hC fun j => by simp [Pi.single_apply]; split_ifs <;> norm_num

theorem exists_eq_isUnitIn_mul_monomial_of_pow_mem_spanIn (hF : F ∈ R) {m : K} (hm : m ∈ R) (hm0 : m ≠ 0) {N : ℕ} (hN : F ^ N ∈ spanIn R {m}) :
    ∃ a : Fin C.r → ℤ, (∀ i, 0 ≤ a i) ∧ ∃ u, IsUnitIn R u ∧ m = u * monomial C a := by
  have hsub : spanIn R {F} ⊆ radicalIn R {m} := by
    intro x hx
    obtain ⟨ρ, hρ, rfl⟩ := mem_spanIn_singleton_iff.1 hx
    refine ⟨R.mul_mem hρ hF, N, ?_⟩
    obtain ⟨σ, hσ, hσe⟩ := mem_spanIn_singleton_iff.1 hN
    exact mem_spanIn_singleton_iff.2 ⟨ρ ^ N * σ, R.mul_mem (R.pow_mem hρ N) hσ, by rw [mul_pow, hσe]; ring⟩
  obtain ⟨a, ha, u, hu, he⟩ := C.mono m hm hm0 hsub
  exact ⟨a, (hC a).1 ha, u, hu, he⟩

theorem eq_of_monomial_eq_isUnitIn_mul {a b : Fin C.r → ℤ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) {u : K} (hu : IsUnitIn R u)
    (he : monomial C a = u * monomial C b) : a = b :=
  C.inj a ((hC a).2 ha) b ((hC b).2 hb) u hu he

theorem exists_eq_isUnitIn_mul_monomial_one_le (hF : F ∈ R) (hF0 : F ≠ 0) :
    ∃ a : Fin C.r → ℤ, (∀ i, 1 ≤ a i) ∧ ∃ u, IsUnitIn R u ∧ F = u * monomial C a := by
  obtain ⟨a, ha, u, hu, hFe⟩ := exists_eq_isUnitIn_mul_monomial_of_pow_mem_spanIn C hC hF hF hF0 (N := 1) (by
    rw [pow_one]; exact mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, by ring⟩)
  refine ⟨a, fun i => ?_, u, hu, hFe⟩
  obtain ⟨a₀, ha₀, hcof, hrad⟩ := C.bdry
  have ha₀i : 1 ≤ a₀ i := by
    obtain ⟨n, hn⟩ := hcof (Pi.single i 1) ((hC _).2 fun j => by
      simp [Pi.single_apply]; split_ifs <;> norm_num)
    have := (hC _).1 hn i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply] at this
    have h0 := (hC a₀).1 ha₀ i
    rcases (show a₀ i = 0 ∨ 1 ≤ a₀ i by omega) with h | h
    · rw [h] at this; simp at this
    · exact h
  have hFr : F ∈ R ∧ ∃ n : ℕ, F ^ n ∈ spanIn R (spanIn R {F}) :=
    ⟨hF, 1, Submodule.subset_span (by rw [pow_one]; exact mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, by ring⟩)⟩
  have hFr' : F ∈ radicalIn R {monomial C a₀} := by
    have : F ∈ radicalIn R (spanIn R {F}) := by unfold radicalIn; exact hFr
    rw [hrad] at this; exact this
  obtain ⟨-, N, hN⟩ := hFr'
  obtain ⟨σ, hσ, hσe⟩ := mem_spanIn_singleton_iff.1 hN
  have hσ0 : σ ≠ 0 := by
    rintro rfl; rw [zero_mul] at hσe; exact hF0 (pow_eq_zero_iff'.1 hσe).1
  obtain ⟨b, hb, u', hu', hσb⟩ := exists_eq_isUnitIn_mul_monomial_of_pow_mem_spanIn C hC hF hσ hσ0 (N := N) (mem_spanIn_singleton_iff.2
    ⟨monomial C a₀, monomial_mem C hC ((hC a₀).1 ha₀), by rw [hσe]; ring⟩)
  have key : monomial C (N • a) = (u' / u ^ N) * monomial C (b + a₀) := by
    have hu0 : u ^ N ≠ 0 := pow_ne_zero _ hu.2.1
    have : monomial C a ^ N = F ^ N / u ^ N := by
      rw [eq_div_iff hu0]
      calc monomial C a ^ N * u ^ N = (u * monomial C a) ^ N := by ring
        _ = F ^ N := congrArg (· ^ N) hFe.symm
    rw [monomial_nsmul, monomial_add, this, hσe, hσb]; field_simp
  have hU : IsUnitIn R (u' / u ^ N) := by
    refine ⟨?_, div_ne_zero hu'.2.1 (pow_ne_zero _ hu.2.1), ?_⟩
    · rw [div_eq_mul_inv, ← inv_pow]; exact R.mul_mem hu'.1 (R.pow_mem hu.2.2 _)
    · rw [inv_div, div_eq_mul_inv]; exact R.mul_mem (R.pow_mem hu.1 _) hu'.2.2
  have := eq_of_monomial_eq_isUnitIn_mul C hC (a := N • a) (b := b + a₀) (fun j => by
      simp only [Pi.smul_apply, nsmul_eq_mul]; exact mul_nonneg (Nat.cast_nonneg _) (ha j))
    (fun j => add_nonneg (hb j) ((hC a₀).1 ha₀ j)) hU key
  have hi := congrFun this i
  simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply] at hi
  have := hb i
  by_contra hlt
  push_neg at hlt
  have : (N : ℤ) * a i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by omega)
  omega

theorem chartUnits_eq_of_mem_spanIn (hF : F ∈ R) (hF0 : F ≠ 0) {i j : Fin C.r} (h : (C.e j : K) ∈ spanIn R {(C.e i : K)}) :
    j = i := by
  obtain ⟨ρ, hρ, hρe⟩ := mem_spanIn_singleton_iff.1 h
  have hρ0 : ρ ≠ 0 := by rintro rfl; rw [zero_mul] at hρe; exact Units.ne_zero _ hρe
  obtain ⟨a, ha, u, hu, hFe⟩ := exists_eq_isUnitIn_mul_monomial_one_le C hC hF hF0
  have hsplit : F = u * monomial C (a - (Pi.single j (1 : ℤ) : Fin C.r → ℤ)) * (C.e i : K) * ρ := by
    refine hFe.trans ?_
    calc u * monomial C a = u * monomial C ((a - (Pi.single j (1 : ℤ) : Fin C.r → ℤ)) + Pi.single j 1) := by simp
      _ = _ := by rw [monomial_add, monomial_single, hρe]; ring
  have hnn : ∀ l, 0 ≤ (a - (Pi.single j (1 : ℤ) : Fin C.r → ℤ)) l := fun l => by
    simp only [Pi.sub_apply, Pi.single_apply]; split_ifs <;> linarith [ha l]
  obtain ⟨c, hc, u', hu', hρc⟩ := exists_eq_isUnitIn_mul_monomial_of_pow_mem_spanIn C hC hF hρ hρ0 (N := 1) (by
    rw [pow_one]; exact mem_spanIn_singleton_iff.2 ⟨u * monomial C (a - (Pi.single j (1 : ℤ) : Fin C.r → ℤ)) * (C.e i : K),
      R.mul_mem (R.mul_mem hu.1 (monomial_mem C hC hnn)) (chartUnits_mem C hC i), hsplit⟩)
  have key : monomial C (Pi.single j 1) = u' * monomial C (c + Pi.single i 1) := by
    rw [monomial_single, hρe, hρc, monomial_add, monomial_single]; ring
  have := eq_of_monomial_eq_isUnitIn_mul C hC (fun l => by simp [Pi.single_apply]; split_ifs <;> norm_num)
    (fun l => add_nonneg (hc l) (by simp [Pi.single_apply]; split_ifs <;> norm_num)) hu' key
  have hi := congrFun this i
  simp only [Pi.add_apply, Pi.single_eq_same] at hi
  by_contra hji
  rw [Pi.single_eq_of_ne (Ne.symm hji)] at hi
  linarith [hc i]

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
