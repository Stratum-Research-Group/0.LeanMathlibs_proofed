import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ModelRingEquiv
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators TensorProduct
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r c d : ℕ}

theorem monomialTerm_mem_monoidTermAlgebra (e : Fin r → Kˣ) {Q : Set (k × (Fin r → ℤ))} (y : Fin c → K) (W : Fin d → K)
    {q : k × (Fin r → ℤ)} (hq : q ∈ Q) : monomialTerm e q ∈ monoidTermAlgebra (vk := vk) e Q y W :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))

theorem monoidTermAlgebra_mono (e : Fin r → Kˣ) {Q Q' : Set (k × (Fin r → ℤ))} (y : Fin c → K) (W : Fin d → K)
    (h : Q ⊆ Q') : monoidTermAlgebra (vk := vk) e Q y W ≤ monoidTermAlgebra e Q' y W := by
  refine Algebra.adjoin_mono ?_
  rintro _ ((⟨a, ha, rfl⟩ | hy) | hW)
  · exact Or.inl (Or.inl ⟨a, h ha, rfl⟩)
  · exact Or.inl (Or.inr hy)
  · exact Or.inr hW

theorem algebraMap_uniformizer_mul_inv : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) * algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)), map_one]

theorem algebraMap_uniformizer_mem (T : Subalgebra vk.integer K) : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ T :=
  T.algebraMap_mem (⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le⟩ : vk.integer)

theorem exists_pow_mul_mem_of_mem_adjoin (s : K) (T : Subalgebra vk.integer K)
    (hT : s ∈ T) {U : Set K} (hU : ∀ u ∈ U, ∃ n : ℕ, s ^ n * u ∈ T) {x : K}
    (hx : x ∈ Algebra.adjoin vk.integer U) : ∃ n : ℕ, s ^ n * x ∈ T := by
  induction hx using Algebra.adjoin_induction with
  | mem x h => exact hU x h
  | algebraMap a => exact ⟨0, by rw [pow_zero, one_mul]; exact T.algebraMap_mem a⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hbx⟩ := hx
    obtain ⟨b', hby⟩ := hy
    refine ⟨b + b', ?_⟩
    have : s ^ (b + b') * (x + y) = s ^ b' * (s ^ b * x) + s ^ b * (s ^ b' * y) := by
      rw [pow_add]; ring
    rw [this]; exact T.add_mem (T.mul_mem (T.pow_mem hT b') hbx) (T.mul_mem (T.pow_mem hT b) hby)
  | mul x y _ _ hx hy =>
    obtain ⟨b, hbx⟩ := hx
    obtain ⟨b', hby⟩ := hy
    refine ⟨b + b', ?_⟩
    have : s ^ (b + b') * (x * y) = (s ^ b * x) * (s ^ b' * y) := by rw [pow_add]; ring
    rw [this]; exact T.mul_mem hbx hby

theorem exists_uniformizer_pow_mul_mem_monoidTermAlgebra (e : Fin r → Kˣ) {Q : Set (k × (Fin r → ℤ))} (y : Fin c → K) (W : Fin d → K)
    (hQ : IsPolytopeMonoid vk Q) {x : K} (hx : x ∈ monoidTermAlgebra (vk := vk) e Set.univ y W) :
    ∃ n : ℕ, algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n * x ∈ monoidTermAlgebra (vk := vk) e Q y W := by
  refine exists_pow_mul_mem_of_mem_adjoin _ _ (algebraMap_uniformizer_mem _) ?_ hx
  rintro _ ((⟨q, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · obtain ⟨m, t, -, rfl⟩ := hQ
    obtain ⟨n, hn⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_uniformizer_pow_mul_mem_polytopeMonoid (vk := vk) t q
    have h : monomialTerm e (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n * q.1, q.2) = algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n * monomialTerm e q := by
      show algebraMap k K (_ * q.1) * _ = _ * (algebraMap k K q.1 * _)
      rw [map_mul, map_pow, mul_assoc]
    exact ⟨n, by rw [← h]; exact monomialTerm_mem_monoidTermAlgebra e y W hn⟩
  · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))⟩
  · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩

theorem algebraMap_mem_monoidTermAlgebra_univ (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (a : k) :
    algebraMap k K a ∈ monoidTermAlgebra (vk := vk) e Set.univ y W := by
  have h := monomialTerm_mem_monoidTermAlgebra (vk := vk) e (Q := Set.univ) y W (q := (a, 0)) (Set.mem_univ _)
  have h2 : monomialTerm e ((a, 0) : k × (Fin r → ℤ)) = algebraMap k K a := by simp [monomialTerm]
  rwa [h2] at h

noncomputable def uniformizerInvPow (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (n : ℕ) : monoidTermAlgebra (vk := vk) e Set.univ y W :=
  ⟨algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ ^ n, Subalgebra.pow_mem _ (algebraMap_mem_monoidTermAlgebra_univ e y W _) n⟩

theorem uniformizerInvPow_ne_zero (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (n : ℕ) : (uniformizerInvPow (vk := vk) e y W n : K) ≠ 0 :=
  pow_ne_zero _ ((map_ne_zero _).2 (inv_ne_zero (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk))))

set_option synthInstance.maxHeartbeats 80000 in
theorem exists_eq_tmul_left (e : Fin r → Kˣ) {Q : Set (k × (Fin r → ℤ))} (y : Fin c → K) (W : Fin d → K)
    (hQ : IsPolytopeMonoid vk Q) (R : Subalgebra vk.integer K)
    (hPR : monoidTermAlgebra (vk := vk) e Q y W ≤ R) (hRL : R ≤ monoidTermAlgebra e Set.univ y W) {X : Type*} [AddCommGroup X] [Module R X] :
    letI := (Subalgebra.inclusion hRL).toRingHom.toAlgebra
    ∀ t : monoidTermAlgebra (vk := vk) e Set.univ y W ⊗[R] X, ∃ (n : ℕ) (x : X), t = uniformizerInvPow (vk := vk) e y W n ⊗ₜ[R] x := by
  let _ := (Subalgebra.inclusion hRL).toRingHom.toAlgebra
  have hsi := algebraMap_uniformizer_mul_inv (vk := vk) (K := K)
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by rw [TensorProduct.tmul_zero]⟩
  | tmul l x =>
    obtain ⟨n, hnl⟩ := exists_uniformizer_pow_mul_mem_monoidTermAlgebra e y W hQ l.2
    let p : R := ⟨algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n * l, hPR hnl⟩
    have hl : l = p • uniformizerInvPow (vk := vk) e y W n := by
      apply Subtype.ext
      rw [Algebra.smul_def, MulMemClass.coe_mul, algebraMap_inclusion_apply]
      change (l : K) = algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n * l * algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ ^ n
      rw [mul_right_comm, ← mul_pow, hsi, one_pow, one_mul]
    refine ⟨n, p • x, ?_⟩
    rw [hl, TensorProduct.smul_tmul]
  | add t1 t2 h1 h2 =>
    obtain ⟨n1, x1, rfl⟩ := h1
    obtain ⟨n2, x2, rfl⟩ := h2
    let m1 : R := ⟨algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n1, R.pow_mem (algebraMap_uniformizer_mem R) n1⟩
    let m2 : R := ⟨algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n2, R.pow_mem (algebraMap_uniformizer_mem R) n2⟩
    have e1 : uniformizerInvPow (vk := vk) e y W n1 = m2 • uniformizerInvPow (vk := vk) e y W (n1 + n2) := by
      apply Subtype.ext
      rw [Algebra.smul_def, MulMemClass.coe_mul, algebraMap_inclusion_apply]
      change algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ ^ n1 = algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n2 * algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ ^ (n1 + n2)
      rw [pow_add, mul_left_comm, ← mul_pow, hsi, one_pow, mul_one]
    have e2 : uniformizerInvPow (vk := vk) e y W n2 = m1 • uniformizerInvPow (vk := vk) e y W (n1 + n2) := by
      apply Subtype.ext
      rw [Algebra.smul_def, MulMemClass.coe_mul, algebraMap_inclusion_apply]
      change algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ ^ n2 = algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n1 * algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ ^ (n1 + n2)
      rw [pow_add, ← mul_assoc, ← mul_pow, hsi, one_pow, one_mul]
    refine ⟨n1 + n2, m2 • x1 + m1 • x2, ?_⟩
    rw [e1, e2, TensorProduct.smul_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_add]

theorem exists_eq_tmul_right (e : Fin r → Kˣ) {Q : Set (k × (Fin r → ℤ))} (y : Fin c → K) (W : Fin d → K)
    (hQ : IsPolytopeMonoid vk Q) (R : Subalgebra vk.integer K)
    (hPR : monoidTermAlgebra (vk := vk) e Q y W ≤ R) (hRL : R ≤ monoidTermAlgebra e Set.univ y W) {X : Type*} [AddCommGroup X] [Module R X] :
    letI := (Subalgebra.inclusion hRL).toRingHom.toAlgebra
    ∀ t : X ⊗[R] monoidTermAlgebra (vk := vk) e Set.univ y W, ∃ (n : ℕ) (x : X), t = x ⊗ₜ[R] uniformizerInvPow (vk := vk) e y W n := by
  let _ := (Subalgebra.inclusion hRL).toRingHom.toAlgebra
  intro t
  obtain ⟨n, x, hx⟩ := exists_eq_tmul_left e y W hQ R hPR hRL (X := X) (TensorProduct.comm R X _ t)
  refine ⟨n, x, ?_⟩
  have := congrArg (TensorProduct.comm R X (monoidTermAlgebra (vk := vk) e Set.univ y W)).symm hx
  rw [LinearEquiv.symm_apply_apply] at this
  rw [this, TensorProduct.comm_symm_tmul]
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents
