import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.MinorExpansions
section

open Matrix

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.det_mul_eq_sum_submatrix {R : Type*} [CommRing R] {c n : ℕ} (M : Matrix (Fin c) (Fin n) R)
    (Q : Matrix (Fin n) (Fin c) R) :
    (M * Q).det = ∑ s : Fin c → Fin n, (∏ b, Q (s b) b) * (M.submatrix id s).det := by
  rw [← Matrix.det_transpose, Matrix.transpose_mul]
  have h1 : (Qᵀ * Mᵀ : Matrix (Fin c) (Fin c) R) = fun b => ∑ l, Q l b • Mᵀ l := by
    ext b a
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [h1]
  show Matrix.detRowAlternating (fun b => ∑ l, Q l b • Mᵀ l) = _
  have key := (Matrix.detRowAlternating : (Fin c → R) [⋀^Fin c]→ₗ[R] R).toMultilinearMap.map_sum
    (fun (b : Fin c) (l : Fin n) => Q l b • Mᵀ l)
  rw [AlternatingMap.coe_multilinearMap] at key
  rw [key]
  refine Finset.sum_congr rfl fun s _ => ?_
  have k2 := (Matrix.detRowAlternating : (Fin c → R) [⋀^Fin c]→ₗ[R] R).toMultilinearMap.map_smul_univ
    (fun b => Q (s b) b) (fun b => Mᵀ (s b))
  rw [AlternatingMap.coe_multilinearMap] at k2
  rw [k2, smul_eq_mul]
  congr 1
  rw [← Matrix.det_transpose (M.submatrix id s)]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.det_of_sum_rows {R : Type*} [CommRing R] {c : ℕ} (K : Fin c → ℕ) (b : ∀ a, Fin (K a) → R)
    (w : ∀ a, Fin (K a) → Fin c → R) :
    (Matrix.of fun a i => ∑ k, b a k * w a k i).det =
      ∑ r : (∀ a, Fin (K a)), (∏ a, b a (r a)) * (Matrix.of fun a i => w a (r a) i).det := by
  have h1 : (Matrix.of fun a i => ∑ k, b a k * w a k i : Matrix (Fin c) (Fin c) R) =
      fun a => ∑ k, b a k • w a k := by
    ext a i
    simp [Finset.sum_apply]
  rw [h1]
  show Matrix.detRowAlternating (fun a => ∑ k, b a k • w a k) = _
  have key := (Matrix.detRowAlternating : (Fin c → R) [⋀^Fin c]→ₗ[R] R).toMultilinearMap.map_sum
    (fun (a : Fin c) (k : Fin (K a)) => b a k • w a k)
  rw [AlternatingMap.coe_multilinearMap] at key
  rw [key]
  refine Finset.sum_congr rfl fun r _ => ?_
  have k2 := (Matrix.detRowAlternating : (Fin c → R) [⋀^Fin c]→ₗ[R] R).toMultilinearMap.map_smul_univ
    (fun a => b a (r a)) (fun a => w a (r a))
  rw [AlternatingMap.coe_multilinearMap] at k2
  rw [k2, smul_eq_mul]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.exists_strictMono_perm {c n : ℕ} (s : Fin c → Fin n) (hs : Function.Injective s) :
    ∃ (f : Fin c → Fin n) (σ : Equiv.Perm (Fin c)), StrictMono f ∧ s = f ∘ σ := by
  classical
  set t := Finset.univ.image s with ht_def
  have ht : t.card = c := by rw [Finset.card_image_of_injective _ hs]; simp
  let e := t.orderIsoOfFin ht
  let σf : Fin c → Fin c := fun b => e.symm ⟨s b, Finset.mem_image_of_mem s (Finset.mem_univ b)⟩
  have hσ : Function.Injective σf := by
    intro a b h
    apply hs
    have := congrArg (fun x => ((e x : t) : Fin n)) h
    simpa [σf] using this
  refine ⟨fun b => ((e b : t) : Fin n), Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσ), ?_, ?_⟩
  · intro a b hab
    exact Subtype.coe_lt_coe.mpr (e.strictMono hab)
  · funext b
    simp [σf]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.det_submatrix_eq_zero_or_sorted {R : Type*} [CommRing R] {c n : ℕ} (M : Matrix (Fin c) (Fin n) R)
    (s : Fin c → Fin n) :
    (M.submatrix id s).det = 0 ∨ ∃ f : Fin c → Fin n, StrictMono f ∧
      ((M.submatrix id s).det = (M.submatrix id f).det ∨ (M.submatrix id s).det = -(M.submatrix id f).det) := by
  by_cases hs : Function.Injective s
  · right
    obtain ⟨f, σ, hf, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.exists_strictMono_perm s hs
    refine ⟨f, hf, ?_⟩
    have h1 : M.submatrix id (f ∘ σ) = (M.submatrix id f).submatrix id σ := rfl
    rw [h1, Matrix.det_permute']
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · left; rw [h]; simp
    · right; rw [h]; simp
  · left
    obtain ⟨a, b, hab, hne⟩ : ∃ a b, s a = s b ∧ a ≠ b := by
      by_contra hcon
      push Not at hcon
      exact hs fun a b h => hcon a b h
    exact Matrix.det_zero_of_column_eq hne (fun k => by simp [hab])

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.MinorExpansions
