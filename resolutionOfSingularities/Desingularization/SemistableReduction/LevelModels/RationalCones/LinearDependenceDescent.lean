import Mathlib

namespace Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata

def LinearDependenceDescends {kk Ω K : Type*} [Field kk] [Field Ω] [Algebra kk Ω] [Field K] [Algebra Ω K] (E : IntermediateField kk Ω)
    (F : Set K) : Prop :=
  ∀ (n : ℕ) (f : Fin n → K) (c : Fin n → Ω), (∀ i, f i ∈ F) → ∑ i, algebraMap Ω K (c i) * f i = 0 → (∃ i, c i ≠ 0) →
    ∃ e : Fin n → Ω, (∀ i, e i ∈ E) ∧ (∃ i, e i ≠ 0) ∧ ∑ i, algebraMap Ω K (e i) * f i = 0

theorem LinearDependenceDescends.linearIndependent {kk Ω K : Type*} [Field kk] [Field Ω] [Algebra kk Ω] [Field K] [Algebra Ω K]
    {E : IntermediateField kk Ω} {F : Set K} (h : LinearDependenceDescends E F) {m : ℕ} (b : Fin m → K) (hb : ∀ k, b k ∈ F)
    (hli : LinearIndependent E b) : LinearIndependent Ω b := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hcon
  push Not at hcon
  obtain ⟨e, he, ⟨i, hi⟩, hsum⟩ := h m b c hb (by simpa [Algebra.smul_def] using hc) hcon
  have := Fintype.linearIndependent_iff.1 hli (fun k => (⟨e k, he k⟩ : E)) (by
    rw [← hsum]
    exact Finset.sum_congr rfl fun k _ => by rw [Algebra.smul_def]; rfl) i
  exact hi (by simpa using congrArg Subtype.val this)

theorem LinearDependenceDescends.of_eq_sum_mul_pow {kk Ω K : Type*} [Field kk] [Field Ω] [Algebra kk Ω] [Field K] [Algebra Ω K]
    {E₂ E : IntermediateField kk Ω} (F₂ : Subfield K) {F : Set K} (ϖ : Ω) (c : ℕ) (hE : E₂ ≤ E) (hϖ : ϖ ∈ E)
    (hbase : ∀ x ∈ E₂, algebraMap Ω K x ∈ F₂)
    (hrep : ∀ x ∈ F, ∃ a : ℕ → K, (∀ j, a j ∈ F₂) ∧ x = ∑ j ∈ Finset.range c, a j * algebraMap Ω K ϖ ^ j)
    (h : LinearDependenceDescends E₂ (F₂ : Set K)) : LinearDependenceDescends E F := by
  classical
  intro n f cc hf hrel hne
  choose! a ha hfa using hrep
  let U : Submodule E₂ K := Submodule.span E₂ (Set.range fun p : Fin n × Fin c => a (f p.1) p.2)
  have hUfin : Module.Finite E₂ U := Module.Finite.span_of_finite E₂ (Set.finite_range _)
  have hUF : ∀ u ∈ U, u ∈ F₂ := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      exact ha _ (hf p.1) _
    | zero => exact F₂.zero_mem
    | add x y _ _ hx hy => exact F₂.add_mem hx hy
    | smul t x _ hx =>
      rw [Algebra.smul_def]
      exact F₂.mul_mem (hbase t t.2) hx
  have hUfree : Module.Free E₂ U := Module.Free.of_divisionRing E₂ U
  let B := Module.finBasis E₂ U
  let b : Fin (Module.finrank E₂ U) → K := fun k => (B k : K)
  have hbli : LinearIndependent E₂ b := B.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hbΩ : LinearIndependent Ω b := h.linearIndependent b (fun k => hUF _ (B k).2) hbli
  let α : Fin n → Fin c → Fin (Module.finrank E₂ U) → E₂ := fun i j k =>
    B.repr ⟨a (f i) j, Submodule.subset_span ⟨(i, j), rfl⟩⟩ k
  have hα : ∀ i j, a (f i) (j : Fin c) = ∑ k, algebraMap Ω K (α i j k : Ω) * b k := by
    intro i j
    refine (congrArg Subtype.val
      (B.sum_repr ⟨a (f i) j, Submodule.subset_span ⟨(i, j), rfl⟩⟩)).symm.trans ?_
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [Algebra.smul_def]; rfl
  let β : Fin n → Fin (Module.finrank E₂ U) → E := fun i k =>
    ∑ j : Fin c, (⟨(α i j k : Ω), hE (α i j k).2⟩ : E) * (⟨ϖ, hϖ⟩ : E) ^ (j : ℕ)
  have hβ : ∀ i, f i = ∑ k, algebraMap Ω K ((β i k : E) : Ω) * b k := by
    intro i
    rw [hfa (f i) (hf i), Finset.sum_range fun j => a (f i) j * algebraMap Ω K ϖ ^ j]
    simp only [hα, β, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
      SubmonoidClass.coe_pow, map_sum, map_mul, map_pow]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hsys : ∀ (x : Fin n → Ω), ∑ i, algebraMap Ω K (x i) * f i =
      ∑ k, algebraMap Ω K (∑ i, x i * ((β i k : E) : Ω)) * b k := by
    intro x
    simp only [map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [hβ i]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hnot : ¬ LinearIndependent E β := by
    intro hli
    have hli' : LinearIndependent Ω (fun i => algebraMap E Ω ∘ β i) :=
      linearIndependent_algebraMap_comp_iff.2 hli
    obtain ⟨i, hi⟩ := hne
    refine hi (Fintype.linearIndependent_iff.1 hli' cc ?_ i)
    funext k
    have e := hrel
    rw [hsys cc] at e
    have e' := Fintype.linearIndependent_iff.1 hbΩ (fun k => ∑ i, cc i * ((β i k : E) : Ω))
      (by simpa [Algebra.smul_def] using e) k
    simpa [Finset.sum_apply] using e'
  obtain ⟨e, he, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hnot
  refine ⟨fun i => (e i : Ω), fun i => (e i).2, ⟨i, fun h0 => hi (Subtype.ext h0)⟩, ?_⟩
  rw [hsys]
  refine Finset.sum_eq_zero fun k _ => ?_
  have ek := congrArg (fun z : E => (z : Ω)) (congrFun he k)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AddSubmonoidClass.coe_finsetSum,
    MulMemClass.coe_mul, Pi.zero_apply, ZeroMemClass.coe_zero] at ek
  rw [ek, map_zero, zero_mul]

end Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
