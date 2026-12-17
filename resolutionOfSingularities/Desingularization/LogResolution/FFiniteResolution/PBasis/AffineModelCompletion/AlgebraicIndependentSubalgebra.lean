import Mathlib

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

set_option maxHeartbeats 600000 in
theorem exists_algebraicIndependent_subalgebra {k K : Type u} [Field k] [Field K] [Algebra k K] (B : Subalgebra k K)
    {n : ℕ} (z : Fin n → K) (hz : AlgebraicIndependent k z) (halg : ∀ i, IsAlgebraic B (z i)) :
    ∃ b : Fin n → B, AlgebraicIndependent k (fun i => (b i : K)) := by
  classical
  set A : Subalgebra k K := Algebra.adjoin k ((B : Set K) ∪ Set.range z) with hAdef
  set t : Set A := {a | (a : K) ∈ B} with htdef
  set D : Subalgebra k A := Algebra.adjoin k t with hDdef
  have hBA : ∀ x ∈ B, x ∈ A := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hzA : ∀ i, z i ∈ A := fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hBD : ∀ a : A, (a : K) ∈ B → a ∈ D := fun a ha => Algebra.subset_adjoin ha
  let f : B →+* D :=
    { toFun := fun b => ⟨⟨b, hBA _ b.2⟩, hBD _ b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro a b h
    have := congrArg (fun d : D => ((d : A) : K)) h
    exact Subtype.ext this
  have hcomp : ((A.val : A →+* K).comp ((algebraMap D A).comp f)) = algebraMap B K := by
    ext b; rfl
  have hzD : ∀ i, IsAlgebraic D (⟨z i, hzA i⟩ : A) := by
    intro i
    obtain ⟨q, hq0, hq⟩ := halg i
    refine ⟨q.map f, (Polynomial.map_ne_zero_iff hf).2 hq0, ?_⟩
    apply Subtype.val_injective
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have := Polynomial.hom_eval₂ q ((algebraMap D A).comp f) A.val.toRingHom (⟨z i, hzA i⟩ : A)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at this
    rw [this, hcomp]
    simpa [Polynomial.aeval_def] using hq
  have hAalg : Algebra.IsAlgebraic D A := by
    constructor
    intro a
    obtain ⟨x, hx⟩ := a
    change IsAlgebraic D (⟨x, hx⟩ : A)
    have key : ∀ x (hx : x ∈ A), (⟨x, hx⟩ : A) ∈ Subalgebra.algebraicClosure D A := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with hx | ⟨i, rfl⟩
        · rw [Subalgebra.mem_algebraicClosure]
          have : (⟨x, hBA x hx⟩ : A) = algebraMap D A ⟨⟨x, hBA x hx⟩, hBD _ hx⟩ := rfl
          rw [this]
          exact isAlgebraic_algebraMap _
        · rw [Subalgebra.mem_algebraicClosure]; exact hzD i
      | algebraMap r =>
        rw [Subalgebra.mem_algebraicClosure]
        have : (⟨algebraMap k K r, A.algebraMap_mem r⟩ : A) = algebraMap D A (algebraMap k D r) := rfl
        rw [this]
        exact isAlgebraic_algebraMap _
      | add x y hx hy ihx ihy =>
        change (⟨x, hx⟩ : A) + ⟨y, hy⟩ ∈ Subalgebra.algebraicClosure D A
        exact (Subalgebra.algebraicClosure D A).add_mem ihx ihy
      | mul x y hx hy ihx ihy =>
        change (⟨x, hx⟩ : A) * ⟨y, hy⟩ ∈ Subalgebra.algebraicClosure D A
        exact (Subalgebra.algebraicClosure D A).mul_mem ihx ihy
    exact (Subalgebra.mem_algebraicClosure D A).1 (key x hx)
  obtain ⟨u, hut, hu⟩ := exists_isTranscendenceBasis_subset (R := k) (A := A) t
  have hz' : AlgebraicIndependent k (fun i => (⟨z i, hzA i⟩ : A)) :=
    AlgebraicIndependent.of_comp A.val hz
  have hle : Cardinal.lift.{u} (Cardinal.mk (Fin n)) ≤ Cardinal.lift.{0} (Cardinal.mk u) := by
    have h1 := hz'.lift_cardinalMk_le_trdeg
    rw [← hu.cardinalMk_eq_trdeg] at h1
    exact h1
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.1 hle
  refine ⟨fun i => ⟨(((e i : u) : A) : K), hut (e i).2⟩, ?_⟩
  have h3 : AlgebraicIndependent k (fun i => ((e i : u) : A)) := hu.1.comp e e.injective
  exact h3.map' (f := A.val) Subtype.val_injective

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
