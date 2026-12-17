import Desingularization.SemistableReduction.LogChartAlgebra.SaturatedMonomialNormal
open scoped BigOperators TensorProduct
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.HomogeneousComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem laurentMonomial_mem_monomialSubalgebra (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)} (y : Fin c → K) (W : Fin d → K)
    {a : Fin r → ℤ} (ha : a ∈ Q) : laurentMonomial e a ∈ monomialSubalgebra (k := k) e Q y W :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))

theorem monomialSubalgebra_mono (e : Fin r → Kˣ) {Q Q' : AddSubmonoid (Fin r → ℤ)} (y : Fin c → K) (W : Fin d → K)
    (h : Q ≤ Q') : monomialSubalgebra (k := k) e Q y W ≤ monomialSubalgebra e Q' y W := by
  refine Algebra.adjoin_mono ?_
  rintro _ ((⟨a, ha, rfl⟩ | hy) | hW)
  · exact Or.inl (Or.inl ⟨a, h ha, rfl⟩)
  · exact Or.inl (Or.inr hy)
  · exact Or.inr hW

theorem laurentMonomial_neg_mul (e : Fin r → Kˣ) (b : Fin r → ℤ) : laurentMonomial e (-b) * laurentMonomial e b = 1 := by
  rw [← laurentMonomial_add, neg_add_cancel, laurentMonomial_zero]

theorem exists_laurentMonomial_mul_mem_of_mem_adjoin (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)} (T : Subalgebra k K)
    (hT : ∀ b ∈ Q, laurentMonomial e b ∈ T) {U : Set K} (hU : ∀ u ∈ U, ∃ b ∈ Q, laurentMonomial e b * u ∈ T) {x : K}
    (hx : x ∈ Algebra.adjoin k U) : ∃ b ∈ Q, laurentMonomial e b * x ∈ T := by
  induction hx using Algebra.adjoin_induction with
  | mem x h => exact hU x h
  | algebraMap a => exact ⟨0, Q.zero_mem, by rw [laurentMonomial_zero, one_mul]; exact T.algebraMap_mem a⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, hbx⟩ := hx
    obtain ⟨b', hb', hby⟩ := hy
    refine ⟨b + b', Q.add_mem hb hb', ?_⟩
    have : laurentMonomial e (b + b') * (x + y) = laurentMonomial e b' * (laurentMonomial e b * x) + laurentMonomial e b * (laurentMonomial e b' * y) := by
      rw [laurentMonomial_add]; ring
    rw [this]; exact T.add_mem (T.mul_mem (hT b' hb') hbx) (T.mul_mem (hT b hb) hby)
  | mul x y _ _ hx hy =>
    obtain ⟨b, hb, hbx⟩ := hx
    obtain ⟨b', hb', hby⟩ := hy
    refine ⟨b + b', Q.add_mem hb hb', ?_⟩
    have : laurentMonomial e (b + b') * (x * y) = (laurentMonomial e b * x) * (laurentMonomial e b' * y) := by rw [laurentMonomial_add]; ring
    rw [this]; exact T.mul_mem hbx hby

theorem exists_laurentMonomial_mul_mem_monomialSubalgebra (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)} (y : Fin c → K) (W : Fin d → K)
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) {x : K} (hx : x ∈ monomialSubalgebra (k := k) e ⊤ y W) :
    ∃ b ∈ Q, laurentMonomial e b * x ∈ monomialSubalgebra (k := k) e Q y W := by
  refine exists_laurentMonomial_mul_mem_of_mem_adjoin e _ (fun b hb => laurentMonomial_mem_monomialSubalgebra e y W hb) ?_ hx
  rintro _ ((⟨a, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · obtain ⟨b, hb, hab⟩ := exists_mem_add_mem_of_closure_eq_top hQ a
    exact ⟨b, hb, by rw [← laurentMonomial_add, add_comm]; exact laurentMonomial_mem_monomialSubalgebra e y W hab⟩
  · exact ⟨0, Q.zero_mem, by rw [laurentMonomial_zero, one_mul]; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))⟩
  · exact ⟨0, Q.zero_mem, by rw [laurentMonomial_zero, one_mul]; exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩

noncomputable def laurentMonomial (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (a : Fin r → ℤ) : monomialSubalgebra (k := k) e ⊤ y W :=
  ⟨Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a, laurentMonomial_mem_monomialSubalgebra e y W (AddSubmonoid.mem_top a)⟩

theorem monomialLocalization_injective_of_le_of_le (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)} (y : Fin c → K) (W : Fin d → K)
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (R : Subalgebra k K)
    (hPR : monomialSubalgebra (k := k) e Q y W ≤ R) (hRL : R ≤ monomialSubalgebra e ⊤ y W) {X : Type*} [AddCommGroup X] [Module R X] :
    letI := (Subalgebra.inclusion hRL).toRingHom.toAlgebra
    ∀ t : monomialSubalgebra (k := k) e ⊤ y W ⊗[R] X, ∃ b ∈ Q, ∃ x : X, t = laurentMonomial (k := k) e y W (-b) ⊗ₜ[R] x := by
  let _ := (Subalgebra.inclusion hRL).toRingHom.toAlgebra
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, Q.zero_mem, 0, by rw [TensorProduct.tmul_zero]⟩
  | tmul l x =>
    obtain ⟨b, hb, hbl⟩ := exists_laurentMonomial_mul_mem_monomialSubalgebra e y W hQ l.2
    let p : R := ⟨Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b * l, hPR hbl⟩
    have hl : l = p • laurentMonomial (k := k) e y W (-b) := by
      apply Subtype.ext
      rw [Algebra.smul_def, MulMemClass.coe_mul, algebraMap_of_le_apply]
      change (l : K) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b * l * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (-b)
      rw [mul_comm (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b), mul_assoc, mul_comm (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b), laurentMonomial_neg_mul, mul_one]
    refine ⟨b, hb, p • x, ?_⟩
    rw [hl, TensorProduct.smul_tmul]
  | add t1 t2 h1 h2 =>
    obtain ⟨b1, hb1, x1, rfl⟩ := h1
    obtain ⟨b2, hb2, x2, rfl⟩ := h2
    let m1 : R := ⟨Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b1, hPR (laurentMonomial_mem_monomialSubalgebra e y W hb1)⟩
    let m2 : R := ⟨Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b2, hPR (laurentMonomial_mem_monomialSubalgebra e y W hb2)⟩
    have e1 : laurentMonomial (k := k) e y W (-b1) = m2 • laurentMonomial (k := k) e y W (-(b1 + b2)) := by
      apply Subtype.ext
      rw [Algebra.smul_def, MulMemClass.coe_mul, algebraMap_of_le_apply]
      change Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (-b1) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b2 * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (-(b1 + b2))
      rw [← laurentMonomial_add]; congr 1; abel
    have e2 : laurentMonomial (k := k) e y W (-b2) = m1 • laurentMonomial (k := k) e y W (-(b1 + b2)) := by
      apply Subtype.ext
      rw [Algebra.smul_def, MulMemClass.coe_mul, algebraMap_of_le_apply]
      change Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (-b2) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b1 * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (-(b1 + b2))
      rw [← laurentMonomial_add]; congr 1; abel
    refine ⟨b1 + b2, Q.add_mem hb1 hb2, m2 • x1 + m1 • x2, ?_⟩
    rw [e1, e2, TensorProduct.smul_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_add]

theorem monomialLocalization_surjective_of_le_of_le (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)} (y : Fin c → K) (W : Fin d → K)
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (R : Subalgebra k K)
    (hPR : monomialSubalgebra (k := k) e Q y W ≤ R) (hRL : R ≤ monomialSubalgebra e ⊤ y W) {X : Type*} [AddCommGroup X] [Module R X] :
    letI := (Subalgebra.inclusion hRL).toRingHom.toAlgebra
    ∀ t : X ⊗[R] monomialSubalgebra (k := k) e ⊤ y W, ∃ b ∈ Q, ∃ x : X, t = x ⊗ₜ[R] laurentMonomial (k := k) e y W (-b) := by
  let _ := (Subalgebra.inclusion hRL).toRingHom.toAlgebra
  intro t
  obtain ⟨b, hb, x, hx⟩ := monomialLocalization_injective_of_le_of_le e y W hQ R hPR hRL (X := X) (TensorProduct.comm R X _ t)
  refine ⟨b, hb, x, ?_⟩
  have := congrArg (TensorProduct.comm R X (monomialSubalgebra (k := k) e ⊤ y W)).symm hx
  rw [LinearEquiv.symm_apply_apply] at this
  rw [this, TensorProduct.comm_symm_tmul]
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.HomogeneousComponents
