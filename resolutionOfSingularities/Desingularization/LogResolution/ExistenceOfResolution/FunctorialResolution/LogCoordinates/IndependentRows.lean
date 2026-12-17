import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.IndependentRows
universe u

section

variable {K : Type*} [Field K] {n n' : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.exists_linearIndependent_rows (N : Matrix (Fin n') (Fin n) K) (Cm : Matrix (Fin n) (Fin n') K) (h : Cm * N = 1) :
    ∃ e : Fin n → Fin n', Function.Injective e ∧ LinearIndependent K (fun a => N (e a)) := by
  classical
  set v : Fin n' → (Fin n → K) := fun l => N l
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun K (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : (Pi.basisFun K (Fin n)) i = ∑ l, Cm i l • v l := by
      ext a
      have := congrFun (congrFun h i) a
      simp only [Matrix.mul_apply, Matrix.one_apply] at this
      simp [v, Finset.sum_apply, this, Pi.single_apply, eq_comm]
    rw [this]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  obtain ⟨b, hb, hbs, hli⟩ := exists_linearIndependent K (Set.range v)
  have hfin : b.Finite := (Set.finite_range v).subset hb
  haveI := hfin.fintype
  have hcard : Fintype.card b = n := by
    have h1 := finrank_span_eq_card hli
    rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hbs, hspan, finrank_top, Module.finrank_fin_fun] at h1
    exact h1.symm
  let eqv : Fin n ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ a, ∃ l, v l = (eqv a : Fin n → K) := fun a => hb (eqv a).2
  refine ⟨fun a => (hpre a).choose, fun a a' haa => ?_, ?_⟩
  · have h1 := (hpre a).choose_spec
    have h2 := (hpre a').choose_spec
    simp only at haa
    rw [haa, h2] at h1
    exact eqv.injective (Subtype.ext h1.symm)
  · have : (fun a => N ((hpre a).choose)) = (Subtype.val : b → (Fin n → K)) ∘ eqv := by
      funext a; exact (hpre a).choose_spec
    rw [this]
    exact hli.comp eqv eqv.injective

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.det_completed_ne_zero (N : Matrix (Fin n') (Fin n) K) (e : Fin n → Fin n') (he : Function.Injective e)
    (hli : LinearIndependent K (fun a => N (e a))) (Mb : Matrix (Fin n') (Fin n') K)
    (hoff : ∀ k, k ∉ Set.range e → ∀ l, Mb k l = if k = l then 1 else 0)
    (hon : ∀ a l, Mb (e a) l = N l a) : Mb.det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hxoff : ∀ k, k ∉ Set.range e → x k = 0 := by
    intro k hk
    have := congrFun hx k
    simpa [Matrix.mulVec, dotProduct, hoff k hk] using this
  have hsum : ∑ b, x (e b) • N (e b) = 0 := by
    ext a
    have h1 := congrFun hx (e a)
    simp only [Matrix.mulVec, dotProduct, hon, Pi.zero_apply] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← h1]
    refine Fintype.sum_of_injective e he _ _ (fun k hk => ?_) (fun b => ?_)
    · rw [hxoff k hk, mul_zero]
    · ring
  have hz := Fintype.linearIndependent_iff.1 hli _ hsum
  apply hx0
  funext k
  by_cases hk : k ∈ Set.range e
  · obtain ⟨b, rfl⟩ := hk
    exact hz b
  · exact hxoff k hk

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.IndependentRows
