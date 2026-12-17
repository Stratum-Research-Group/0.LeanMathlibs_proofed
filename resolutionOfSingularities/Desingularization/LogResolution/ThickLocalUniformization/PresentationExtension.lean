import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.PolynomialPresentations
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

noncomputable section

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}

def emptyPresentation : ImplicitPresentation κ I where
  m := 0
  r := 0
  n := fun l => l.elim0
  arg := fun l => l.elim0
  φ := fun l => l.elim0
  G := fun j => j.elim0
  y₀ := fun j => j.elim0
  harg := fun l => l.elim0
  hG := fun j => j.elim0
  hJ := ⟨1, by simp⟩

structure PresentationExtension (P : ImplicitPresentation κ I) where
  m₂ : ℕ
  r₂ : ℕ
  n₂ : Fin r₂ → ℕ
  arg₂ : ∀ l, Fin (n₂ l) → Fin P.m ⊕ Fin m₂
  φ₂ : ∀ l, MvPowerSeries (Fin (n₂ l)) κ
  H : Fin m₂ → MvPolynomial ((Fin P.m ⊕ Fin m₂) ⊕ (Fin P.r ⊕ Fin r₂)) A
  w₀ : Fin m₂ → A

namespace PresentationExtension
variable {P : ImplicitPresentation κ I} (E : PresentationExtension P)

def seriesArity : Fin P.r ⊕ Fin E.r₂ → ℕ := Sum.elim P.n E.n₂

def seriesArgument : ∀ s, Fin (E.seriesArity s) → Fin P.m ⊕ Fin E.m₂ := fun s =>
  Sum.rec (motive := fun s => Fin (E.seriesArity s) → Fin P.m ⊕ Fin E.m₂) (fun l i => Sum.inl (P.arg l i)) E.arg₂ s

def series : ∀ s, MvPowerSeries (Fin (E.seriesArity s)) κ := fun s =>
  Sum.rec (motive := fun s => MvPowerSeries (Fin (E.seriesArity s)) κ) P.φ E.φ₂ s

def initialPoint : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂) → A :=
  Sum.elim (Sum.elim P.y₀ E.w₀) fun s => algebraMap κ A (E.series s 0)

def innerDerivative (s : Fin P.r ⊕ Fin E.r₂) (b : Fin P.m ⊕ Fin E.m₂) : A :=
  ∑ i : Fin (E.seriesArity s), if E.seriesArgument s i = b then algebraMap κ A (E.series s (Finsupp.single i 1)) else 0

def jacobianEntry (p : MvPolynomial ((Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) A) (b : Fin P.m ⊕ Fin E.m₂) : A :=
  aeval E.initialPoint (pderiv (Sum.inl b) p) + ∑ s, aeval E.initialPoint (pderiv (Sum.inr s) p) * E.innerDerivative s b

def equations : Fin P.m ⊕ Fin E.m₂ → MvPolynomial ((Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) A :=
  Sum.elim (fun j => rename (Sum.map Sum.inl Sum.inl) (P.G j)) E.H

abbrev unknownsEquiv : Fin P.m ⊕ Fin E.m₂ ≃ Fin (P.m + E.m₂) := finSumFinEquiv
abbrev seriesEquiv : Fin P.r ⊕ Fin E.r₂ ≃ Fin (P.r + E.r₂) := finSumFinEquiv

def variableReindex : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂) → Fin (P.m + E.m₂) ⊕ Fin (P.r + E.r₂) :=
  Sum.map E.unknownsEquiv E.seriesEquiv

theorem variableReindex_injective : Function.Injective E.variableReindex := Sum.map_injective.mpr ⟨E.unknownsEquiv.injective, E.seriesEquiv.injective⟩

def seriesArityReindexed (l : Fin (P.r + E.r₂)) : ℕ := E.seriesArity (E.seriesEquiv.symm l)
def seriesArgumentReindexed (l : Fin (P.r + E.r₂)) (i : Fin (E.seriesArityReindexed l)) : Fin (P.m + E.m₂) := E.unknownsEquiv (E.seriesArgument (E.seriesEquiv.symm l) i)
def seriesReindexed (l : Fin (P.r + E.r₂)) : MvPowerSeries (Fin (E.seriesArityReindexed l)) κ := E.series (E.seriesEquiv.symm l)
def equationsReindexed (j : Fin (P.m + E.m₂)) : MvPolynomial (Fin (P.m + E.m₂) ⊕ Fin (P.r + E.r₂)) A :=
  rename E.variableReindex (E.equations (E.unknownsEquiv.symm j))
def initialValueReindexed (j : Fin (P.m + E.m₂)) : A := Sum.elim P.y₀ E.w₀ (E.unknownsEquiv.symm j)

theorem initialValueReindexed_comp_variableReindex : (Sum.elim E.initialValueReindexed fun l => algebraMap κ A (E.seriesReindexed l 0)) ∘ E.variableReindex = E.initialPoint := by
  funext x
  rcases x with x | s
  · simp [variableReindex, initialValueReindexed, initialPoint]
  · show algebraMap κ A (E.series (E.seriesEquiv.symm (E.seriesEquiv s)) 0) = _
    rw [Equiv.symm_apply_apply]; rfl

theorem initialPoint_comp_inl : E.initialPoint ∘ Sum.map Sum.inl Sum.inl = Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0) := by
  funext x; rcases x with x | s <;> rfl

theorem pderiv_rename_of_notMem_range {σ τ : Type*} [DecidableEq σ] [DecidableEq τ] (f : σ → τ) (v : τ) (hv : ∀ x, f x ≠ v) (p : MvPolynomial σ A) :
    pderiv v (rename f p) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (vars_rename f p h)
  exact hv x hx

theorem innerDerivative_inl_inl (l : Fin P.r) (a : Fin P.m) : E.innerDerivative (Sum.inl l) (Sum.inl a) =
    ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1)) else 0 := by
  unfold innerDerivative
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if (Sum.inl (P.arg l i) : Fin P.m ⊕ Fin E.m₂) = Sum.inl a then _ else _) = _
  simp only [Sum.inl.injEq]; rfl

theorem innerDerivative_inl_inr (l : Fin P.r) (a : Fin E.m₂) : E.innerDerivative (Sum.inl l) (Sum.inr a) = 0 := by
  simp only [innerDerivative]
  exact Finset.sum_eq_zero fun i _ => if_neg (by simp [seriesArgument])

theorem jacobianEntry_rename_inl (p : MvPolynomial (Fin P.m ⊕ Fin P.r) A) (a : Fin P.m) :
    E.jacobianEntry (rename (Sum.map Sum.inl Sum.inl) p) (Sum.inl a) =
      aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inl a) p) +
        ∑ l : Fin P.r, aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inr l) p) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1)) else 0 := by
  have hinj : Function.Injective
      (Sum.map Sum.inl Sum.inl : Fin P.m ⊕ Fin P.r → (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) :=
    Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inl_injective⟩
  simp only [jacobianEntry, Fintype.sum_sum_type]
  rw [show (Sum.inl (Sum.inl a) : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) =
    Sum.map Sum.inl Sum.inl (Sum.inl a) from rfl, pderiv_rename hinj, aeval_rename, initialPoint_comp_inl]
  have h2 : ∀ l : Fin E.r₂, pderiv (Sum.inr (Sum.inr l) : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) (rename (Sum.map Sum.inl Sum.inl) p) = 0 :=
    fun l => pderiv_rename_of_notMem_range _ _ (by rintro (x | x) <;> simp) p
  simp only [h2, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (Sum.inr (Sum.inl l) : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) =
    Sum.map Sum.inl Sum.inl (Sum.inr l) from rfl, pderiv_rename hinj, aeval_rename, initialPoint_comp_inl, innerDerivative_inl_inl]

theorem jacobianEntry_rename_inl_inr (p : MvPolynomial (Fin P.m ⊕ Fin P.r) A) (a : Fin E.m₂) :
    E.jacobianEntry (rename (Sum.map Sum.inl Sum.inl) p) (Sum.inr a) = 0 := by
  simp only [jacobianEntry, Fintype.sum_sum_type]
  rw [pderiv_rename_of_notMem_range _ _ (by rintro (x | x) <;> simp) p]
  have h2 : ∀ l : Fin E.r₂, pderiv (Sum.inr (Sum.inr l) : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) (rename (Sum.map Sum.inl Sum.inl) p) = 0 :=
    fun l => pderiv_rename_of_notMem_range _ _ (by rintro (x | x) <;> simp) p
  simp [h2, innerDerivative_inl_inr]

end PresentationExtension

namespace PresentationExtension
variable {P : ImplicitPresentation κ I} (E : PresentationExtension P)

theorem innerSumReindexed_eq_innerDerivative (l : Fin (P.r + E.r₂)) (b : Fin P.m ⊕ Fin E.m₂) :
    (∑ i : Fin (E.seriesArityReindexed l), if E.seriesArgumentReindexed l i = E.unknownsEquiv b then algebraMap κ A (E.seriesReindexed l (Finsupp.single i 1)) else 0) =
      E.innerDerivative (E.seriesEquiv.symm l) b := by
  unfold innerDerivative
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [seriesArgumentReindexed, EmbeddingLike.apply_eq_iff_eq]; rfl

theorem jacobianReindexed_apply_eq_jacobianEntry (x b : Fin P.m ⊕ Fin E.m₂) :
    aeval (Sum.elim E.initialValueReindexed fun l => algebraMap κ A (E.seriesReindexed l 0)) (pderiv (Sum.inl (E.unknownsEquiv b)) (E.equationsReindexed (E.unknownsEquiv x))) +
      ∑ l : Fin (P.r + E.r₂), aeval (Sum.elim E.initialValueReindexed fun l => algebraMap κ A (E.seriesReindexed l 0))
        (pderiv (Sum.inr l) (E.equationsReindexed (E.unknownsEquiv x))) *
        ∑ i : Fin (E.seriesArityReindexed l), (if E.seriesArgumentReindexed l i = E.unknownsEquiv b then algebraMap κ A (E.seriesReindexed l (Finsupp.single i 1)) else 0) =
    E.jacobianEntry (E.equations x) b := by
  simp only [equationsReindexed, Equiv.symm_apply_apply]
  rw [show (Sum.inl (E.unknownsEquiv b) : Fin (P.m + E.m₂) ⊕ Fin (P.r + E.r₂)) = E.variableReindex (Sum.inl b) from rfl,
    pderiv_rename E.variableReindex_injective, aeval_rename, initialValueReindexed_comp_variableReindex]
  unfold jacobianEntry
  congr 1
  refine (Fintype.sum_equiv E.seriesEquiv _ _ (fun s => ?_)).symm
  rw [show (Sum.inr (E.seriesEquiv s) : Fin (P.m + E.m₂) ⊕ Fin (P.r + E.r₂)) = E.variableReindex (Sum.inr s) from rfl,
    pderiv_rename E.variableReindex_injective, aeval_rename, initialValueReindexed_comp_variableReindex, innerSumReindexed_eq_innerDerivative, Equiv.symm_apply_apply]

theorem det_jacobian_eq_mul : (Matrix.of fun (j a : Fin (P.m + E.m₂)) =>
    aeval (Sum.elim E.initialValueReindexed fun l => algebraMap κ A (E.seriesReindexed l 0)) (pderiv (Sum.inl a) (E.equationsReindexed j)) +
      ∑ l : Fin (P.r + E.r₂), aeval (Sum.elim E.initialValueReindexed fun l => algebraMap κ A (E.seriesReindexed l 0))
        (pderiv (Sum.inr l) (E.equationsReindexed j)) *
        ∑ i : Fin (E.seriesArityReindexed l), if E.seriesArgumentReindexed l i = a then algebraMap κ A (E.seriesReindexed l (Finsupp.single i 1)) else 0).det =
    (Matrix.of fun (j a : Fin P.m) =>
      aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inl a) (P.G j)) +
        ∑ l : Fin P.r, aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inr l) (P.G j)) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1)) else 0).det *
    (Matrix.of fun (j a : Fin E.m₂) => E.jacobianEntry (E.H j) (Sum.inr a)).det := by
  trans (Matrix.of fun x b => E.jacobianEntry (E.equations x) b).det
  · rw [← Matrix.det_reindex_self E.unknownsEquiv.symm]
    congr 1
    ext x b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.of_apply]
    exact E.jacobianReindexed_apply_eq_jacobianEntry x b
  · set N := Matrix.of fun x b => E.jacobianEntry (E.equations x) b with hN
    have h12 : N.toBlocks₁₂ = 0 := by ext j a; exact E.jacobianEntry_rename_inl_inr (P.G j) a
    rw [← Matrix.fromBlocks_toBlocks N, h12, Matrix.det_fromBlocks_zero₁₂]
    congr 1
    congr 1
    ext j a; exact E.jacobianEntry_rename_inl (P.G j) a

theorem initialValue_seriesArgument_mem (harg₂ : ∀ l i, Sum.elim P.y₀ E.w₀ (E.arg₂ l i) ∈ I) :
    ∀ s i, Sum.elim P.y₀ E.w₀ (E.seriesArgument s i) ∈ I := by
  rintro (l | l) i
  · exact P.harg l i
  · exact harg₂ l i

@[reducible] def toPresentation (harg₂ : ∀ l i, Sum.elim P.y₀ E.w₀ (E.arg₂ l i) ∈ I) (hG₂ : ∀ j, aeval E.initialPoint (E.H j) ∈ I)
    (hJ₂ : ∃ u, u * (Matrix.of fun j a : Fin E.m₂ => E.jacobianEntry (E.H j) (Sum.inr a)).det - 1 ∈ I) : ImplicitPresentation κ I where
  m := P.m + E.m₂
  r := P.r + E.r₂
  n := E.seriesArityReindexed
  arg := E.seriesArgumentReindexed
  φ := E.seriesReindexed
  G := E.equationsReindexed
  y₀ := E.initialValueReindexed
  harg l i := by
    show Sum.elim P.y₀ E.w₀ (E.unknownsEquiv.symm (E.unknownsEquiv (E.seriesArgument (E.seriesEquiv.symm l) i))) ∈ I
    rw [Equiv.symm_apply_apply]
    exact E.initialValue_seriesArgument_mem harg₂ _ i
  hG j := by
    show aeval (Sum.elim E.initialValueReindexed fun l => algebraMap κ A (E.seriesReindexed l 0)) (rename E.variableReindex (E.equations (E.unknownsEquiv.symm j))) ∈ I
    rw [aeval_rename, initialValueReindexed_comp_variableReindex]
    generalize E.unknownsEquiv.symm j = x
    rcases x with j | j
    · show aeval E.initialPoint (rename (Sum.map Sum.inl Sum.inl) (P.G j)) ∈ I
      rw [aeval_rename, initialPoint_comp_inl]; exact P.hG j
    · exact hG₂ j
  hJ := by
    obtain ⟨u, hu⟩ := P.hJ
    obtain ⟨u₂, hu₂⟩ := hJ₂
    refine ⟨u * u₂, ?_⟩
    rw [E.det_jacobian_eq_mul]
    have h := add_mem (I.mul_mem_right (u₂ * (Matrix.of fun j a : Fin E.m₂ => E.jacobianEntry (E.H j) (Sum.inr a)).det) hu) hu₂
    convert h using 1
    ring
end PresentationExtension

end
end Desingularization.LogResolution.ThickLocalUniformization.PolynomialPresentations
