import Mathlib
import Foliation.CodimOne.Local.DerivationExponentialFlow

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries CodimOne.Local

section Lim

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K]

noncomputable def mvPowerSeriesAdicLimit (g : ℕ → MvPowerSeries σ K) : MvPowerSeries σ K := fun μ => coeff μ (g (μ.degree + 1))

theorem coeff_mvPowerSeriesAdicLimit (g : ℕ → MvPowerSeries σ K) (μ : σ →₀ ℕ) : coeff μ (mvPowerSeriesAdicLimit g) = coeff μ (g (μ.degree + 1)) := rfl

theorem sub_mem_pow_of_le_of_succ_sub_mem {g : ℕ → MvPowerSeries σ K} (hg : ∀ n, g (n + 1) - g n ∈ varsIdeal σ K ^ n) :
    ∀ n m, n ≤ m → g m - g n ∈ varsIdeal σ K ^ n := by
  intro n m hnm
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    have : g (m + 1) - g n = (g (m + 1) - g m) + (g m - g n) := by ring
    rw [this]
    exact add_mem (varsIdeal_pow_antitone hnm (hg m)) ih

theorem mvPowerSeriesAdicLimit_sub_mem {g : ℕ → MvPowerSeries σ K} (hg : ∀ n, g (n + 1) - g n ∈ varsIdeal σ K ^ n) (n : ℕ) :
    mvPowerSeriesAdicLimit g - g n ∈ varsIdeal σ K ^ n := by
  rw [mem_varsIdeal_pow_iff]
  intro μ hμ
  rw [map_sub, coeff_mvPowerSeriesAdicLimit, sub_eq_zero]
  have h := sub_mem_pow_of_le_of_succ_sub_mem hg n (max n (μ.degree + 1)) (le_max_left _ _)
  have h' := sub_mem_pow_of_le_of_succ_sub_mem hg (μ.degree + 1) (max n (μ.degree + 1)) (le_max_right _ _)
  have e1 := (mem_varsIdeal_pow_iff _ _).1 h μ hμ
  have e2 := (mem_varsIdeal_pow_iff _ _).1 h' μ (by omega)
  rw [map_sub, sub_eq_zero] at e1 e2
  rw [← e2, e1]

end Lim

section Flat

variable {A : Type*} [CommRing A] [IsLocalRing A] {σ : Type*} [Fintype σ] {K : Type*} [Field K]

theorem mem_pow_smul_top_iff {I : Ideal A} {n : ℕ} {z : A} : z ∈ (I ^ n • ⊤ : Submodule A A) ↔ z ∈ I ^ n := by
  rw [smul_eq_mul, Ideal.mul_top]

noncomputable def adicCompletionRep (x : AdicCompletion (maximalIdeal A) A) (n : ℕ) : A :=
  (Submodule.Quotient.mk_surjective _ (x.val n)).choose

theorem adicCompletionRep_spec (x : AdicCompletion (maximalIdeal A) A) (n : ℕ) :
    Submodule.Quotient.mk (adicCompletionRep x n) = x.val n :=
  (Submodule.Quotient.mk_surjective _ (x.val n)).choose_spec

theorem adicCompletionRep_sub_mem (x : AdicCompletion (maximalIdeal A) A) {m n : ℕ} (h : m ≤ n) :
    adicCompletionRep x n - adicCompletionRep x m ∈ maximalIdeal A ^ m := by
  have hx := x.property h
  rw [← adicCompletionRep_spec x n, ← adicCompletionRep_spec x m] at hx
  have : (Submodule.Quotient.mk (adicCompletionRep x n) : A ⧸ (maximalIdeal A ^ m • ⊤ : Submodule A A)) =
      Submodule.Quotient.mk (adicCompletionRep x m) := hx
  rw [Submodule.Quotient.eq] at this
  exact mem_pow_smul_top_iff.1 this

variable (φ : A →+* MvPowerSeries σ K)
  (h1 : ∀ z n, φ z ∈ varsIdeal σ K ^ n ↔ z ∈ maximalIdeal A ^ n)
  (h2 : ∀ f n, ∃ z, f - φ z ∈ varsIdeal σ K ^ n)

include h1 in
theorem map_adicCompletionRep_succ_sub_mem (x : AdicCompletion (maximalIdeal A) A) (n : ℕ) :
    φ (adicCompletionRep x (n + 1)) - φ (adicCompletionRep x n) ∈ varsIdeal σ K ^ n := by
  rw [← map_sub, h1]; exact adicCompletionRep_sub_mem x (by omega)

noncomputable def adicCompletionToPowerSeries (x : AdicCompletion (maximalIdeal A) A) : MvPowerSeries σ K := mvPowerSeriesAdicLimit fun n => φ (adicCompletionRep x n)

include h1 in
theorem adicCompletionToPowerSeries_sub_mem (x : AdicCompletion (maximalIdeal A) A) (n : ℕ) : adicCompletionToPowerSeries φ x - φ (adicCompletionRep x n) ∈ varsIdeal σ K ^ n :=
  mvPowerSeriesAdicLimit_sub_mem (map_adicCompletionRep_succ_sub_mem φ h1 x) n

include h1 in
theorem adicCompletionToPowerSeries_eq_of_sub_mem {x : AdicCompletion (maximalIdeal A) A} {f : MvPowerSeries σ K}
    (hf : ∀ n, f - φ (adicCompletionRep x n) ∈ varsIdeal σ K ^ n) : adicCompletionToPowerSeries φ x = f := by
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro n
  have : adicCompletionToPowerSeries φ x - f = (adicCompletionToPowerSeries φ x - φ (adicCompletionRep x n)) - (f - φ (adicCompletionRep x n)) := by ring
  rw [this]; exact sub_mem (adicCompletionToPowerSeries_sub_mem φ h1 x n) (hf n)

theorem adicCompletionRep_add (x y : AdicCompletion (maximalIdeal A) A) (n : ℕ) :
    adicCompletionRep (x + y) n - (adicCompletionRep x n + adicCompletionRep y n) ∈ maximalIdeal A ^ n := by
  have : (Submodule.Quotient.mk (adicCompletionRep (x + y) n) : A ⧸ (maximalIdeal A ^ n • ⊤ : Submodule A A)) =
      Submodule.Quotient.mk (adicCompletionRep x n + adicCompletionRep y n) := by
    rw [adicCompletionRep_spec, Submodule.Quotient.mk_add, adicCompletionRep_spec, adicCompletionRep_spec]; rfl
  rw [Submodule.Quotient.eq] at this
  exact mem_pow_smul_top_iff.1 this

theorem adicCompletionRep_smul (a : A) (x : AdicCompletion (maximalIdeal A) A) (n : ℕ) :
    adicCompletionRep (a • x) n - a * adicCompletionRep x n ∈ maximalIdeal A ^ n := by
  have : (Submodule.Quotient.mk (adicCompletionRep (a • x) n) : A ⧸ (maximalIdeal A ^ n • ⊤ : Submodule A A)) =
      Submodule.Quotient.mk (a * adicCompletionRep x n) := by
    rw [adicCompletionRep_spec, ← smul_eq_mul, Submodule.Quotient.mk_smul, adicCompletionRep_spec]; rfl
  rw [Submodule.Quotient.eq] at this
  exact mem_pow_smul_top_iff.1 this

noncomputable def adicCompletionToPowerSeriesLinear (h1 : ∀ z n, φ z ∈ varsIdeal σ K ^ n ↔ z ∈ maximalIdeal A ^ n) :
    letI := φ.toAlgebra; AdicCompletion (maximalIdeal A) A →ₗ[A] MvPowerSeries σ K :=
  letI := φ.toAlgebra
  { toFun := adicCompletionToPowerSeries φ
    map_add' := fun x y => by
      refine adicCompletionToPowerSeries_eq_of_sub_mem φ h1 fun n => ?_
      have e : adicCompletionToPowerSeries φ x + adicCompletionToPowerSeries φ y - φ (adicCompletionRep (x + y) n) = (adicCompletionToPowerSeries φ x - φ (adicCompletionRep x n)) + (adicCompletionToPowerSeries φ y - φ (adicCompletionRep y n))
          - φ (adicCompletionRep (x + y) n - (adicCompletionRep x n + adicCompletionRep y n)) := by rw [map_sub, map_add]; ring
      rw [e]
      exact sub_mem (add_mem (adicCompletionToPowerSeries_sub_mem φ h1 x n) (adicCompletionToPowerSeries_sub_mem φ h1 y n)) ((h1 _ _).2 (adicCompletionRep_add x y n))
    map_smul' := fun a x => by
      show adicCompletionToPowerSeries φ (a • x) = φ a * adicCompletionToPowerSeries φ x
      refine adicCompletionToPowerSeries_eq_of_sub_mem φ h1 fun n => ?_
      have e : φ a * adicCompletionToPowerSeries φ x - φ (adicCompletionRep (a • x) n) = φ a * (adicCompletionToPowerSeries φ x - φ (adicCompletionRep x n))
          - φ (adicCompletionRep (a • x) n - a * adicCompletionRep x n) := by rw [map_sub, map_mul]; ring
      rw [e]
      exact sub_mem (Ideal.mul_mem_left _ _ (adicCompletionToPowerSeries_sub_mem φ h1 x n)) ((h1 _ _).2 (adicCompletionRep_smul a x n)) }

theorem adicCompletionToPowerSeriesLinear_apply (x) : adicCompletionToPowerSeriesLinear φ h1 x = adicCompletionToPowerSeries φ x := rfl

include h1 in
theorem adicCompletionToPowerSeries_injective : Function.Injective (adicCompletionToPowerSeries φ (A := A) (σ := σ) (K := K)) := by
  intro x y hxy
  apply AdicCompletion.ext
  intro n
  rw [← adicCompletionRep_spec x n, ← adicCompletionRep_spec y n, Submodule.Quotient.eq, mem_pow_smul_top_iff, ← h1]
  have e : φ (adicCompletionRep x n - adicCompletionRep y n) = (adicCompletionToPowerSeries φ y - φ (adicCompletionRep y n)) - (adicCompletionToPowerSeries φ x - φ (adicCompletionRep x n)) := by
    rw [map_sub, hxy]; ring
  rw [e]; exact sub_mem (adicCompletionToPowerSeries_sub_mem φ h1 y n) (adicCompletionToPowerSeries_sub_mem φ h1 x n)

include h1 h2 in
theorem adicCompletionToPowerSeries_surjective : Function.Surjective (adicCompletionToPowerSeries φ (A := A) (σ := σ) (K := K)) := by
  intro f
  choose z hz using h2 f
  have hc : ∀ {m n : ℕ}, m ≤ n → z n - z m ∈ maximalIdeal A ^ m := by
    intro m n hmn
    rw [← h1]
    have e : φ (z n - z m) = (f - φ (z m)) - (f - φ (z n)) := by rw [map_sub]; ring
    rw [e]; exact sub_mem (hz m) (varsIdeal_pow_antitone hmn (hz n))
  let x : AdicCompletion (maximalIdeal A) A :=
    ⟨fun n => Submodule.Quotient.mk (z n), fun {m n} hmn => by
      show Submodule.Quotient.mk (z n) = Submodule.Quotient.mk (z m)
      rw [Submodule.Quotient.eq, mem_pow_smul_top_iff]; exact hc hmn⟩
  refine ⟨x, adicCompletionToPowerSeries_eq_of_sub_mem φ h1 fun n => ?_⟩
  have hr : adicCompletionRep x n - z n ∈ maximalIdeal A ^ n := by
    have := adicCompletionRep_spec x n
    change _ = Submodule.Quotient.mk (z n) at this
    rw [Submodule.Quotient.eq, mem_pow_smul_top_iff] at this; exact this
  have e : f - φ (adicCompletionRep x n) = (f - φ (z n)) - φ (adicCompletionRep x n - z n) := by rw [map_sub]; ring
  rw [e]; exact sub_mem (hz n) ((h1 _ _).2 hr)

include h1 h2 in

theorem powerSeries_flat_of_dense [IsNoetherianRing A] : letI := φ.toAlgebra; Module.Flat A (MvPowerSeries σ K) := by
  letI := φ.toAlgebra
  let e : AdicCompletion (maximalIdeal A) A ≃ₗ[A] MvPowerSeries σ K :=
    LinearEquiv.ofBijective (adicCompletionToPowerSeriesLinear φ h1) ⟨adicCompletionToPowerSeries_injective φ h1, adicCompletionToPowerSeries_surjective φ h1 h2⟩
  exact Module.Flat.of_linearEquiv e.symm

end Flat

end Foliation.AllRanks.Local.Slicing
