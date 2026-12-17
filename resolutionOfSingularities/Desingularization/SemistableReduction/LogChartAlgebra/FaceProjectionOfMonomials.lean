import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem laurentMonomial_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  unfold laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by simp [zpow_add]

theorem laurentMonomial_zero (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_ne_zero (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := Units.ne_zero _

variable (k) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)

noncomputable def monomialFamily (t : Q × ((Fin c ⊕ Fin d) →₀ ℕ)) : K :=
  laurentMonomial e (t.1 : Fin r → ℤ) * t.2.prod fun i n => Sum.elim y W i ^ n

theorem monomialFamily_add (s t : Q × ((Fin c ⊕ Fin d) →₀ ℕ)) :
    monomialFamily e Q y W (s + t) = monomialFamily e Q y W s * monomialFamily e Q y W t := by
  unfold monomialFamily
  rw [Prod.fst_add, Prod.snd_add, AddSubmonoid.coe_add, laurentMonomial_add,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  ring

theorem monomialFamily_zero : monomialFamily e Q y W 0 = 1 := by
  simp [monomialFamily, laurentMonomial_zero]

theorem laurentMonomial_mem_monomialSubalgebra {a : Fin r → ℤ} (ha : a ∈ Q) : laurentMonomial e a ∈ monomialSubalgebra (k := k) e Q y W :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))

theorem prod_pow_coord_mem_monomialSubalgebra (α : (Fin c ⊕ Fin d) →₀ ℕ) :
    (α.prod fun i n => Sum.elim y W i ^ n) ∈ monomialSubalgebra (k := k) e Q y W :=
  Subalgebra.prod_mem _ fun i _ => pow_mem (by
    cases i with
    | inl j => exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
    | inr j => exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)) _

theorem monomialFamily_mem_monomialSubalgebra (t : Q × ((Fin c ⊕ Fin d) →₀ ℕ)) : monomialFamily e Q y W t ∈ monomialSubalgebra (k := k) e Q y W :=
  mul_mem (laurentMonomial_mem_monomialSubalgebra k e Q y W t.1.2) (prod_pow_coord_mem_monomialSubalgebra k e Q y W t.2)

theorem mul_mem_span_monomialFamily {x z : K} (hx : x ∈ Submodule.span k (Set.range (monomialFamily e Q y W)))
    (hz : z ∈ Submodule.span k (Set.range (monomialFamily e Q y W))) :
    x * z ∈ Submodule.span k (Set.range (monomialFamily e Q y W)) := by
  have h := Submodule.mul_mem_mul hx hz
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
  exact ⟨s + t, monomialFamily_add e Q y W s t⟩

theorem span_monomialFamily_eq_toSubmodule : Submodule.span k (Set.range (monomialFamily e Q y W)) =
    Subalgebra.toSubmodule (monomialSubalgebra (k := k) e Q y W) := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩; exact monomialFamily_mem_monomialSubalgebra k e Q y W t
  · intro x hx
    have hx' : x ∈ Algebra.adjoin k ({f | ∃ a ∈ Q, f = laurentMonomial e a} ∪ Set.range y ∪ Set.range W) := hx
    clear hx
    induction hx' using Algebra.adjoin_induction with
    | mem x hm =>
      rcases hm with (⟨a, ha, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
      · exact Submodule.subset_span ⟨(⟨a, ha⟩, 0), by simp [monomialFamily]⟩
      · exact Submodule.subset_span ⟨(0, Finsupp.single (Sum.inl j) 1), by
          simp [monomialFamily, laurentMonomial_zero, Finsupp.prod_single_index]⟩
      · exact Submodule.subset_span ⟨(0, Finsupp.single (Sum.inr j) 1), by
          simp [monomialFamily, laurentMonomial_zero, Finsupp.prod_single_index]⟩
    | algebraMap s0 =>
      rw [Algebra.algebraMap_eq_smul_one, ← monomialFamily_zero e Q y W]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | add x z _ _ h1 h2 => exact add_mem h1 h2
    | mul x z _ _ h1 h2 => exact mul_mem_span_monomialFamily k e Q y W h1 h2

theorem mem_span_monomialFamily_of_mem {x : K} (hx : x ∈ monomialSubalgebra (k := k) e Q y W) :
    x ∈ Submodule.span k (Set.range (monomialFamily e Q y W)) := by
  rw [span_monomialFamily_eq_toSubmodule]; exact hx
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}
variable {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
variable (hL : LinearIndependent k (monomialFamily e Q y W)) (F : AddSubmonoid (Fin r → ℤ))

open Classical in
noncomputable def faceProjectionLinear : Submodule.span k (Set.range (monomialFamily e Q y W)) →ₗ[k] K :=
  (Module.Basis.span hL).constr k fun t => if (t.1 : Fin r → ℤ) ∈ F then monomialFamily e Q y W t else 0

open Classical in
noncomputable def faceProjection (x : K) : K :=
  if h : x ∈ Submodule.span k (Set.range (monomialFamily e Q y W)) then faceProjectionLinear hL F ⟨x, h⟩ else 0

theorem faceProjection_monomialFamily_eq_or (t : Q × ((Fin c ⊕ Fin d) →₀ ℕ)) :
    (t.1 : Fin r → ℤ) ∈ F ∧ faceProjection hL F (monomialFamily e Q y W t) = monomialFamily e Q y W t ∨
    (t.1 : Fin r → ℤ) ∉ F ∧ faceProjection hL F (monomialFamily e Q y W t) = 0 := by
  classical
  have h : monomialFamily e Q y W t ∈ Submodule.span k (Set.range (monomialFamily e Q y W)) := Submodule.subset_span ⟨t, rfl⟩
  have h2 : (⟨monomialFamily e Q y W t, h⟩ : Submodule.span k (Set.range (monomialFamily e Q y W))) = Module.Basis.span hL t := by
    ext; rw [Module.Basis.span_apply]
  rw [faceProjection, dif_pos h, h2, faceProjectionLinear, Module.Basis.constr_basis]
  by_cases ht : (t.1 : Fin r → ℤ) ∈ F
  · left; exact ⟨ht, by simp [ht]⟩
  · right; exact ⟨ht, by simp [ht]⟩

theorem faceProjection_monomialFamily_of_mem (t : Q × ((Fin c ⊕ Fin d) →₀ ℕ)) (ht : (t.1 : Fin r → ℤ) ∈ F) :
    faceProjection hL F (monomialFamily e Q y W t) = monomialFamily e Q y W t := by
  rcases faceProjection_monomialFamily_eq_or hL F t with h | h
  · exact h.2
  · exact absurd ht h.1

theorem faceProjection_monomialFamily_of_not_mem (t : Q × ((Fin c ⊕ Fin d) →₀ ℕ)) (ht : (t.1 : Fin r → ℤ) ∉ F) :
    faceProjection hL F (monomialFamily e Q y W t) = 0 := by
  rcases faceProjection_monomialFamily_eq_or hL F t with h | h
  · exact absurd h.1 ht
  · exact h.2

theorem faceProjection_add {x z : K} (hx : x ∈ Submodule.span k (Set.range (monomialFamily e Q y W)))
    (hz : z ∈ Submodule.span k (Set.range (monomialFamily e Q y W))) :
    faceProjection hL F (x + z) = faceProjection hL F x + faceProjection hL F z := by
  rw [faceProjection, faceProjection, faceProjection, dif_pos hx, dif_pos hz, dif_pos (add_mem hx hz), ← map_add]; rfl

theorem faceProjection_smul (a : k) {x : K} (hx : x ∈ Submodule.span k (Set.range (monomialFamily e Q y W))) :
    faceProjection hL F (a • x) = a • faceProjection hL F x := by
  rw [faceProjection, faceProjection, dif_pos hx, dif_pos (Submodule.smul_mem _ a hx), ← map_smul]; rfl

theorem faceProjection_zero : faceProjection hL F (0 : K) = 0 := by
  rw [faceProjection, dif_pos (zero_mem _)]
  convert map_zero (faceProjectionLinear hL F)

variable {F}
variable (hFQ : F ≤ Q) (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F)
include hFQ hface

theorem add_mem_face_iff (s t : Q × ((Fin c ⊕ Fin d) →₀ ℕ)) :
    ((s + t).1 : Fin r → ℤ) ∈ F ↔ (s.1 : Fin r → ℤ) ∈ F ∧ (t.1 : Fin r → ℤ) ∈ F := by
  rw [Prod.fst_add, AddSubmonoid.coe_add]
  refine ⟨fun h => ⟨hface _ s.1.2 _ t.1.2 h, hface _ t.1.2 _ s.1.2 (by rwa [add_comm])⟩,
    fun h => add_mem h.1 h.2⟩

theorem faceProjection_monomialFamily_mul (t : Q × ((Fin c ⊕ Fin d) →₀ ℕ)) {z : K}
    (hz : z ∈ Submodule.span k (Set.range (monomialFamily e Q y W))) :
    FaceProjection.faceProjection hL F (monomialFamily e Q y W t * z) = FaceProjection.faceProjection hL F (monomialFamily e Q y W t) * FaceProjection.faceProjection hL F z := by
  have ht : monomialFamily e Q y W t ∈ Submodule.span k (Set.range (monomialFamily e Q y W)) := Submodule.subset_span ⟨t, rfl⟩
  induction hz using Submodule.span_induction with
  | mem z hm =>
    obtain ⟨s, rfl⟩ := hm
    rw [← monomialFamily_add]
    by_cases h1 : (t.1 : Fin r → ℤ) ∈ F
    · by_cases h2 : (s.1 : Fin r → ℤ) ∈ F
      · rw [faceProjection_monomialFamily_of_mem hL F _ ((add_mem_face_iff hFQ hface t s).2 ⟨h1, h2⟩), faceProjection_monomialFamily_of_mem hL F _ h1,
          faceProjection_monomialFamily_of_mem hL F _ h2, monomialFamily_add]
      · rw [faceProjection_monomialFamily_of_not_mem hL F _ (fun h => h2 ((add_mem_face_iff hFQ hface t s).1 h).2), faceProjection_monomialFamily_of_not_mem hL F _ h2,
          mul_zero]
    · rw [faceProjection_monomialFamily_of_not_mem hL F _ (fun h => h1 ((add_mem_face_iff hFQ hface t s).1 h).1), faceProjection_monomialFamily_of_not_mem hL F _ h1,
        zero_mul]
  | zero => rw [mul_zero, faceProjection_zero, mul_zero]
  | add z w hz hw ihz ihw =>
    rw [mul_add, faceProjection_add hL F (mul_mem_span_monomialFamily k e Q y W ht hz) (mul_mem_span_monomialFamily k e Q y W ht hw), ihz, ihw,
      faceProjection_add hL F hz hw, mul_add]
  | smul a z hz ih =>
    rw [mul_smul_comm, faceProjection_smul hL F a (mul_mem_span_monomialFamily k e Q y W ht hz), ih, faceProjection_smul hL F a hz,
      mul_smul_comm]

theorem faceProjection_mul {x z : K} (hx : x ∈ Submodule.span k (Set.range (monomialFamily e Q y W)))
    (hz : z ∈ Submodule.span k (Set.range (monomialFamily e Q y W))) :
    FaceProjection.faceProjection hL F (x * z) = FaceProjection.faceProjection hL F x * FaceProjection.faceProjection hL F z := by
  induction hx using Submodule.span_induction with
  | mem x hm =>
    obtain ⟨t, rfl⟩ := hm
    exact faceProjection_monomialFamily_mul hL hFQ hface t hz
  | zero => rw [zero_mul, faceProjection_zero, zero_mul]
  | add x w hx hw ihx ihw =>
    rw [add_mul, faceProjection_add hL F (mul_mem_span_monomialFamily k e Q y W hx hz) (mul_mem_span_monomialFamily k e Q y W hw hz), ihx, ihw,
      faceProjection_add hL F hx hw, add_mul]
  | smul a x hx ih =>
    rw [smul_mul_assoc, faceProjection_smul hL F a (mul_mem_span_monomialFamily k e Q y W hx hz), ih, faceProjection_smul hL F a hx,
      smul_mul_assoc]
end
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection
