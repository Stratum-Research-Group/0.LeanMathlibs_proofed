import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution
namespace AppendColumnDeterminant

open Matrix

def appendColumn {R : Type*} {n j : ℕ} (V : Matrix (Fin n) (Fin j) R) (z : Fin n → R) :
    Matrix (Fin n) (Fin (j + 1)) R :=
  Matrix.of fun i k => Fin.lastCases (z i) (fun k' => V i k') k

theorem det_submatrix_appendColumn {R : Type*} [CommRing R] {n j : ℕ} (V : Matrix (Fin n) (Fin j) R)
    (z : Fin n → R) (s : Fin (j + 1) → Fin n) :
    ((appendColumn V z).submatrix s id).det = ∑ i : Fin (j + 1),
      (-1) ^ ((i : ℕ) + (Fin.last j : ℕ)) * z (s i) *
        (V.submatrix (s ∘ i.succAbove) id).det := by
  rw [Matrix.det_succ_column _ (Fin.last j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (appendColumn V z).submatrix s id i (Fin.last j) = z (s i) := by simp [appendColumn]
  have h2 : ((appendColumn V z).submatrix s id).submatrix i.succAbove (Fin.last j).succAbove =
      V.submatrix (s ∘ i.succAbove) id := by
    ext a b
    simp [appendColumn, Fin.succAbove_last]
  rw [h1, h2]

theorem det_submatrix_eq_zero_of_mul_eq_zero {R : Type*} [CommRing R] [IsDomain R] {n m j : ℕ} (hmj : m + j = n)
    (φ : Matrix (Fin m) (Fin n) R) (ψ : Matrix (Fin n) (Fin m) R) (c : R) (hc : c ≠ 0)
    (hφψ : φ * ψ = c • (1 : Matrix (Fin m) (Fin m) R))
    (X : Matrix (Fin n) (Fin (j + 1)) R) (hX : φ * X = 0) (s : Fin (j + 1) → Fin n) :
    (X.submatrix s id).det = 0 := by
  classical
  let K := FractionRing R
  let f := algebraMap R K
  have hf : Function.Injective f := IsFractionRing.injective R K
  let φK := φ.map f
  let ψK := ψ.map f
  let XK := X.map f
  have hφψK : φK * ψK = f c • (1 : Matrix (Fin m) (Fin m) K) := by
    have := congrArg (fun M => M.map f) hφψ
    simp only [Matrix.map_mul] at this
    rw [this]; ext a b; simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hXK : φK * XK = 0 := by
    have := congrArg (fun M => M.map f) hX
    simpa [Matrix.map_mul] using this
  let L := Matrix.mulVecLin φK
  have hsurj : Function.Surjective L := by
    intro y
    refine ⟨ψK *ᵥ ((f c)⁻¹ • y), ?_⟩
    change φK *ᵥ (ψK *ᵥ _) = y
    rw [Matrix.mulVec_mulVec, hφψK, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul, mul_inv_cancel₀ ((map_ne_zero_iff f hf).mpr hc), one_smul]
  have hrk : Module.finrank K (LinearMap.ker L) = j := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h1
    omega
  let vv : Fin (j + 1) → LinearMap.ker L := fun k =>
    ⟨fun i => XK i k, by
      show φK *ᵥ (fun i => XK i k) = 0
      ext a
      have := congrFun (congrFun hXK a) k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this⟩
  have hdep : ¬ LinearIndependent K vv := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [hrk, Fintype.card_fin] at this
    omega
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hmv : (XK.submatrix s id) *ᵥ g = 0 := by
    ext a
    have := congrArg (fun x : LinearMap.ker L => (x : Fin n → K) (s a)) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, vv] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hdet : (XK.submatrix s id).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨g, fun h => hi0 (by rw [h]; rfl), hmv⟩
  apply hf
  rw [map_zero, RingHom.map_det]
  exact hdet

theorem mul_det_submatrix_appendColumn_mem_span {R : Type*} [CommRing R] [IsDomain R] {n m j : ℕ} (hmj : m + j = n)
    (φ : Matrix (Fin m) (Fin n) R) (ψ : Matrix (Fin n) (Fin m) R) (c : R) (hc : c ≠ 0)
    (hφψ : φ * ψ = c • (1 : Matrix (Fin m) (Fin m) R))
    (V : Matrix (Fin n) (Fin j) R) (hφV : φ * V = 0) (w : Fin n → R)
    (s : Fin (j + 1) → Fin n) :
    c * ((appendColumn V w).submatrix s id).det ∈
      Ideal.span {x | ∃ (k : Fin m) (t : Fin j → Fin n), x = (φ *ᵥ w) k * (V.submatrix t id).det} := by
  classical
  set u : Fin n → R := c • w - ψ *ᵥ (φ *ᵥ w) with hu
  have hφu : φ *ᵥ u = 0 := by
    rw [hu, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hφψ, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_self]
  have hX : φ * appendColumn V u = 0 := by
    ext a k
    induction k using Fin.lastCases with
    | last =>
      have := congrFun hφu a
      simpa [appendColumn, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    | cast k' =>
      have := congrFun (congrFun hφV a) k'
      simpa [appendColumn, Matrix.mul_apply] using this
  have h0 := det_submatrix_eq_zero_of_mul_eq_zero hmj φ ψ c hc hφψ (appendColumn V u) hX s
  have key : c * ((appendColumn V w).submatrix s id).det = ((appendColumn V u).submatrix s id).det +
      ∑ i : Fin (j + 1), ∑ k : Fin m, ((-1) ^ ((i : ℕ) + (Fin.last j : ℕ)) * ψ (s i) k) *
        ((φ *ᵥ w) k * (V.submatrix (s ∘ i.succAbove) id).det) := by
    rw [det_submatrix_appendColumn, det_submatrix_appendColumn, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hui : u (s i) = c * w (s i) - ∑ k, ψ (s i) k * (φ *ᵥ w) k := by
      simp only [hu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    have hs : ∑ k : Fin m, ((-1) ^ ((i : ℕ) + (Fin.last j : ℕ)) * ψ (s i) k) *
        ((φ *ᵥ w) k * (V.submatrix (s ∘ i.succAbove) id).det) =
        (-1) ^ ((i : ℕ) + (Fin.last j : ℕ)) * (∑ k, ψ (s i) k * (φ *ᵥ w) k) *
          (V.submatrix (s ∘ i.succAbove) id).det := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hs, hui]
    ring
  rw [key, h0, zero_add]
  refine Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ ?_
  exact Ideal.subset_span ⟨k, s ∘ i.succAbove, rfl⟩

theorem valuation_mul_det_submatrix_appendColumn_le {R Γ : Type*} [CommRing R] [IsDomain R]
    [LinearOrderedCommMonoidWithZero Γ] (v : Valuation R Γ) (hv1 : ∀ a, v a ≤ 1)
    {n m j : ℕ} (hmj : m + j = n)
    (φ : Matrix (Fin m) (Fin n) R) (ψ : Matrix (Fin n) (Fin m) R) (c : R) (hc : c ≠ 0)
    (hφψ : φ * ψ = c • (1 : Matrix (Fin m) (Fin m) R))
    (V : Matrix (Fin n) (Fin j) R) (hφV : φ * V = 0) (w : Fin n → R)
    (Bw BΔ : Γ) (hBw : ∀ k, v ((φ *ᵥ w) k) ≤ Bw)
    (hBΔ : ∀ t : Fin j → Fin n, v (V.submatrix t id).det ≤ BΔ)
    (s : Fin (j + 1) → Fin n) :
    v c * v ((appendColumn V w).submatrix s id).det ≤ Bw * BΔ := by
  rw [← map_mul]
  have hmem := mul_det_submatrix_appendColumn_mem_span hmj φ ψ c hc hφψ V hφV w s
  suffices H : ∀ x ∈ Ideal.span {x | ∃ (k : Fin m) (t : Fin j → Fin n),
      x = (φ *ᵥ w) k * (V.submatrix t id).det}, v x ≤ Bw * BΔ from H _ hmem
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, t, rfl⟩ := hx
    rw [map_mul]
    exact mul_le_mul' (hBw k) (hBΔ t)
  | zero => simp
  | add x y _ _ hx hy => exact (v.map_add x y).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (hv1 a)).trans hx

end AppendColumnDeterminant
end Desingularization.LogResolution.ExistenceOfResolution
