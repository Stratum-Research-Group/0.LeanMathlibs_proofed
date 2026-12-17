import Foliation.AllRanks.Local.Splitting.RiccatiStableSpan

universe u

namespace Foliation.AllRanks.Local.Splitting

open Splitting

open Matrix Polynomial

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem isIntegralVector_vecMul_isIntegralMatrix {m n : Type} [Fintype m] {r : m → Ω} {V : Matrix m n Ω} (hr : IsIntegralVector r) (hV : Statement.IsIntegralMatrix V) :
    IsIntegralVector (r ᵥ* V) := fun j => by
  simp only [Matrix.vecMul, dotProduct]
  refine norm_sum_le_one_of_forall_le_one _ _ fun x _ => ?_
  rw [norm_mul]; exact mul_le_one₀ (hr x) (norm_nonneg _) (hV x j)

theorem norm_sub_le_max' (a b : Ω) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (by rw [norm_neg])

theorem memRowLattice_one {q : ℕ} (w : Fin q → Ω) : MemRowLattice (1 : Matrix (Fin q) (Fin q) Ω) w ↔ IsIntegralVector w := by
  simp [MemRowLattice]

theorem exists_latticeBasis_adapted_idempotent (h6 : LatticeInterSubspaceSummand Ω) {q : ℕ} (Pi : Matrix (Fin q) (Fin q) Ω) (hPi : Statement.IsIntegralMatrix Pi)
    (hPP : Pi * Pi = Pi) :
    ∃ (d₁ d₂ : ℕ) (E₁ : Matrix (Fin d₁) (Fin q) Ω) (E₂ : Matrix (Fin d₂) (Fin q) Ω)
      (Rinv : Matrix (Fin q) (Fin d₁ ⊕ Fin d₂) Ω),
      (∀ a, E₁ a ᵥ* Pi = E₁ a) ∧ (∀ b, E₂ b ᵥ* Pi = 0) ∧ Statement.IsIntegralMatrix (Matrix.fromRows E₁ E₂) ∧ Statement.IsIntegralMatrix Rinv ∧
      Rinv * Matrix.fromRows E₁ E₂ = 1 ∧ Matrix.fromRows E₁ E₂ * Rinv = 1 := by
  classical
  set V₁ := LinearMap.range (Matrix.vecMulLinear Pi) with hV₁
  set V₂ := LinearMap.range (Matrix.vecMulLinear (1 - Pi)) with hV₂
  have mem1 : ∀ w, w ∈ V₁ ↔ w ᵥ* Pi = w := by
    intro w; constructor
    · rintro ⟨v, rfl⟩
      simp only [Matrix.coe_vecMulLinear]
      rw [Matrix.vecMul_vecMul, hPP]
    · intro h; exact ⟨w, h⟩
  have mem2 : ∀ w, w ∈ V₂ ↔ w ᵥ* Pi = 0 := by
    intro w; constructor
    · rintro ⟨v, rfl⟩
      simp only [Matrix.coe_vecMulLinear]
      rw [Matrix.vecMul_vecMul, Matrix.sub_mul, hPP, Matrix.one_mul, sub_self, Matrix.vecMul_zero]
    · intro h; refine ⟨w, ?_⟩
      simp only [Matrix.coe_vecMulLinear]
      rw [Matrix.vecMul_sub, Matrix.vecMul_one, h, sub_zero]
  have hdisj : Disjoint V₁ V₂ := by
    rw [Submodule.disjoint_def]
    intro w h1 h2
    rw [← (mem1 w).1 h1, (mem2 w).1 h2]
  have hcompl : IsCompl V₁ V₂ := by
    refine ⟨hdisj, ?_⟩
    rw [codisjoint_iff, eq_top_iff]
    intro w _
    have e : w = w ᵥ* Pi + w ᵥ* (1 - Pi) := by rw [Matrix.vecMul_sub, Matrix.vecMul_one]; abel
    rw [e]
    exact Submodule.add_mem_sup ⟨w, rfl⟩ ⟨w, rfl⟩
  have hd : Module.finrank Ω V₁ + Module.finrank Ω V₂ = q := by
    rw [Submodule.finrank_add_eq_of_isCompl hcompl, Module.finrank_fin_fun]
  have h1u : IsUnit (1 : Matrix (Fin q) (Fin q) Ω).det := by simp
  obtain ⟨E₁, hLB1, -, -⟩ := h6 inferInstance q 1 h1u V₁
  obtain ⟨E₂, hLB2, -, -⟩ := h6 inferInstance q 1 h1u V₂
  obtain ⟨Rinv, hRR, hRR'⟩ := exists_inv_adapted_rows hdisj E₁ E₂ hLB1.1 hLB2.1 hLB1.2.1 hLB2.2.1 hd
  refine ⟨_, _, E₁, E₂, Rinv, fun a => (mem1 _).1 (hLB1.1 a), fun b => (mem2 _).1 (hLB2.1 b), ?_, ?_, hRR, hRR'⟩
  · rintro (a | b) j
    · rw [Matrix.fromRows_apply_inl]; exact (memRowLattice_one _).1 (hLB1.2.2.1 a) j
    · rw [Matrix.fromRows_apply_inr]; exact (memRowLattice_one _).1 (hLB2.2.2.1 b) j
  · intro kk i
    set w : Fin q → Ω := (1 : Matrix (Fin q) (Fin q) Ω) kk with hw
    have hwi : IsIntegralVector w := fun j => by rw [hw, Matrix.one_apply]; split_ifs <;> simp
    have hw1 : w ᵥ* Pi ∈ V₁ := ⟨w, rfl⟩
    have hw2 : w ᵥ* (1 - Pi) ∈ V₂ := ⟨w, rfl⟩
    have hi1 : IsIntegralVector (w ᵥ* Pi) := isIntegralVector_vecMul_isIntegralMatrix hwi hPi
    have hi2 : IsIntegralVector (w ᵥ* (1 - Pi)) := isIntegralVector_vecMul_isIntegralMatrix hwi (fun a b => by
      rw [Matrix.sub_apply]
      refine le_trans (norm_sub_le_max' _ _) (max_le ?_ (hPi a b))
      rw [Matrix.one_apply]; split_ifs <;> simp)
    obtain ⟨c₁, hc₁, e₁⟩ := hLB1.2.2.2 _ hw1 ((memRowLattice_one _).2 hi1)
    obtain ⟨c₂, hc₂, e₂⟩ := hLB2.2.2.2 _ hw2 ((memRowLattice_one _).2 hi2)
    have ew : w = Sum.elim c₁ c₂ ᵥ* Matrix.fromRows E₁ E₂ := by
      rw [vecMul_fromRows]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← e₁, ← e₂, Matrix.vecMul_sub, Matrix.vecMul_one]; abel
    have : Rinv kk = w ᵥ* Rinv := by ext; simp [hw, Matrix.vecMul, dotProduct, Matrix.one_apply]
    rw [this, ew, Matrix.vecMul_vecMul, hRR', Matrix.vecMul_one]
    rcases i with a | b
    · exact hc₁ a
    · exact hc₂ b

section Blocks
variable {k : Type u} [Field k] [Algebra k Ω]

theorem coords_eq_zero_of_adapted {q d₁ d₂ : ℕ} (Pi : Matrix (Fin q) (Fin q) Ω) (E₁ : Matrix (Fin d₁) (Fin q) Ω)
    (E₂ : Matrix (Fin d₂) (Fin q) Ω) (Rinv : Matrix (Fin q) (Fin d₁ ⊕ Fin d₂) Ω)
    (hE1 : ∀ a, E₁ a ᵥ* Pi = E₁ a) (hE2 : ∀ b, E₂ b ᵥ* Pi = 0)
    (hRR : Rinv * Matrix.fromRows E₁ E₂ = 1) (hRR' : Matrix.fromRows E₁ E₂ * Rinv = 1) (v : Fin q → Ω) :
    (v ᵥ* Pi = v → ∀ b, (v ᵥ* Rinv) (Sum.inr b) = 0) ∧ (v ᵥ* Pi = 0 → ∀ a, (v ᵥ* Rinv) (Sum.inl a) = 0) := by
  have hM1 : E₁ * Pi = E₁ := by ext a j; exact congrFun (hE1 a) j
  have hM2 : E₂ * Pi = 0 := by ext b j; exact congrFun (hE2 b) j
  set c := v ᵥ* Rinv with hc
  have hv : v = (fun a => c (Sum.inl a)) ᵥ* E₁ + (fun b => c (Sum.inr b)) ᵥ* E₂ := by
    rw [← vecMul_fromRows, hc, Matrix.vecMul_vecMul, hRR, Matrix.vecMul_one]
  have hvPi : v ᵥ* Pi = (fun a => c (Sum.inl a)) ᵥ* E₁ := by
    rw [hv, Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hM1, hM2, Matrix.vecMul_zero, add_zero]
  have key : ∀ (c₁ : Fin d₁ → Ω) (c₂ : Fin d₂ → Ω), c₁ ᵥ* E₁ + c₂ ᵥ* E₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ h
    have h' : Sum.elim c₁ c₂ ᵥ* Matrix.fromRows E₁ E₂ = 0 := by rw [vecMul_fromRows]; exact h
    have := congrArg (· ᵥ* Rinv) h'
    simp only [Matrix.vecMul_vecMul, hRR', Matrix.vecMul_one, Matrix.zero_vecMul] at this
    exact ⟨_root_.funext fun a => congrFun this (Sum.inl a), _root_.funext fun b => congrFun this (Sum.inr b)⟩
  constructor
  · intro h b
    have h2 : (0 : Fin d₁ → Ω) ᵥ* E₁ + (fun b => c (Sum.inr b)) ᵥ* E₂ = 0 := by
      rw [Matrix.zero_vecMul, zero_add]
      have := hv; rw [← h, hvPi] at this
      have h3 := congrArg (fun x => x - (fun a => c (Sum.inl a)) ᵥ* E₁) this
      simp only [sub_self, add_sub_cancel_left] at h3
      exact h3.symm
    exact congrFun (key _ _ h2).2 b
  · intro h a
    have h2 : (fun a => c (Sum.inl a)) ᵥ* E₁ + (0 : Fin d₂ → Ω) ᵥ* E₂ = 0 := by
      rw [Matrix.zero_vecMul, add_zero, ← hvPi, h]
    exact congrFun (key _ _ h2).1 a

end Blocks

end Foliation.AllRanks.Local.Splitting
