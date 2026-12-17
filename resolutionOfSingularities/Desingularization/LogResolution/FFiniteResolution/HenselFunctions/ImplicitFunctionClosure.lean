import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
open MvPolynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.ImplicitFunctions

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}

noncomputable def seriesValueOfSystem {F : Type u} [NormedField F] {α ρ : Type*} (n : ρ → ℕ) (arg : ∀ l, Fin (n l) → α)
    (φ : ∀ l, MvPowerSeries (Fin (n l)) κ) (π : A →+* F) (y : α → F) (l : ρ) : F :=
  ∑' d : Fin (n l) →₀ ℕ, π (algebraMap κ A (φ l d)) * ∏ i, y (arg l i) ^ d i

noncomputable def jacobianOfSystem {α ρ : Type*} [Fintype ρ] [DecidableEq α] (n : ρ → ℕ) (arg : ∀ l, Fin (n l) → α)
    (φ : ∀ l, MvPowerSeries (Fin (n l)) κ) (G : α → MvPolynomial (α ⊕ ρ) A) (y₀ : α → A) : Matrix α α A :=
  Matrix.of fun j a =>
      aeval (Sum.elim y₀ fun l => algebraMap κ A (φ l 0)) (pderiv (Sum.inl a) (G j)) +
        ∑ l : ρ, aeval (Sum.elim y₀ fun l => algebraMap κ A (φ l 0)) (pderiv (Sum.inr l) (G j)) *
          ∑ i : Fin (n l), if arg l i = a then algebraMap κ A (φ l (Finsupp.single i 1)) else 0

theorem exists_implicitPresentation_of_system {F : Type u} [NormedField F] {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ]
    [DecidableEq ρ]
    (n : ρ → ℕ) (arg : ∀ l, Fin (n l) → α) (φ : ∀ l, MvPowerSeries (Fin (n l)) κ)
    (G : α → MvPolynomial (α ⊕ ρ) A) (y₀ : α → A) (harg : ∀ l i, y₀ (arg l i) ∈ I)
    (hG : ∀ j, aeval (Sum.elim y₀ fun l => algebraMap κ A (φ l 0)) (G j) ∈ I)
    (hJ : ∃ u : A, u * (jacobianOfSystem n arg φ G y₀).det - 1 ∈ I) :
    ∃ (P : ImplicitPresentation κ I) (e : α ≃ Fin P.m) (f : ρ ≃ Fin P.r), (∀ a, P.y₀ (e a) = y₀ a) ∧
      (∀ l, algebraMap κ A (P.φ (f l) 0) = algebraMap κ A (φ l 0)) ∧
      (∀ (π : A →+* F) (y : Fin P.m → F) l, P.seriesValue π y (f l) = seriesValueOfSystem n arg φ π (y ∘ e) l) ∧
      ∀ (π : A →+* F) (y : Fin P.m → F), P.IsSolutionAt π y ↔
        (∀ j, eval₂ π (Sum.elim (y ∘ e) (seriesValueOfSystem n arg φ π (y ∘ e))) (G j) = 0) ∧
          ∀ a, ‖y (e a) - π (y₀ a)‖ < 1 := by
  classical
  let e := Fintype.equivFin α
  let f := Fintype.equivFin ρ
  let σ : α ⊕ ρ → Fin (Fintype.card α) ⊕ Fin (Fintype.card ρ) := Sum.map e f
  have hσ : Function.Injective σ := Sum.map_injective.2 ⟨e.injective, f.injective⟩
  have hcomp : (Sum.elim (fun j => y₀ (e.symm j)) fun l => algebraMap κ A (φ (f.symm l) 0)) ∘ σ =
      Sum.elim y₀ fun l => algebraMap κ A (φ l 0) := by
    have key : ∀ x y : ρ, x = y → algebraMap κ A (φ x 0) = algebraMap κ A (φ y 0) := by
      rintro x _ rfl; rfl
    funext x
    rcases x with a | l
    · simp [σ]
    · simp only [σ, Function.comp, Sum.map_inr, Sum.elim_inr]
      exact key _ _ (by simp)
  let P : ImplicitPresentation κ I :=
    { m := Fintype.card α
      r := Fintype.card ρ
      n := fun l => n (f.symm l)
      arg := fun l i => e (arg (f.symm l) i)
      φ := fun l => φ (f.symm l)
      G := fun j => rename σ (G (e.symm j))
      y₀ := fun j => y₀ (e.symm j)
      harg := fun l i => by simpa using harg (f.symm l) i
      hG := fun j => by
        rw [aeval_rename, hcomp]
        exact hG _
      hJ := by
        obtain ⟨u, hu⟩ := hJ
        refine ⟨u, ?_⟩
        convert hu using 3
        rw [← Matrix.det_submatrix_equiv_self e.symm (jacobianOfSystem n arg φ G y₀)]
        congr 1
        ext j a
        simp only [Matrix.of_apply, Matrix.submatrix_apply, jacobianOfSystem]
        refine congrArg₂ (· + ·) ?_ ?_
        · have h1 : (Sum.inl a : Fin (Fintype.card α) ⊕ Fin (Fintype.card ρ)) = σ (Sum.inl (e.symm a)) := by
            simp [σ]
          rw [h1, pderiv_rename hσ, aeval_rename, hcomp]
        · conv_rhs => rw [← f.symm.sum_comp]
          refine Finset.sum_congr rfl fun l _ => ?_
          have h2 : (Sum.inr l : Fin (Fintype.card α) ⊕ Fin (Fintype.card ρ)) =
              σ (Sum.inr (f.symm l)) := by simp [σ]
          rw [h2, pderiv_rename hσ, aeval_rename, hcomp]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [← Equiv.eq_symm_apply] }
  have key : ∀ x y : ρ, x = y → algebraMap κ A (φ x 0) = algebraMap κ A (φ y 0) := by
    rintro x _ rfl; rfl
  refine ⟨P, e, f, fun a => by simp [P], fun l => key _ _ (by simp), fun π y l => ?_, fun π y => ?_⟩
  · show seriesValueOfSystem n arg φ π (y ∘ e) (f.symm (f l)) = _
    rw [Equiv.symm_apply_apply]
  have hphi : ∀ l, P.seriesValue π y l = seriesValueOfSystem n arg φ π (y ∘ e) (f.symm l) := fun l => rfl
  have hcomp2 : (Sum.elim y (P.seriesValue π y)) ∘ σ = Sum.elim (y ∘ e) (seriesValueOfSystem n arg φ π (y ∘ e)) := by
    funext x
    rcases x with a | l
    · rfl
    · simp only [Function.comp, σ, Sum.map_inr, Sum.elim_inr, hphi, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun a => ?_⟩
    · have := h1 (e j)
      simp only [P] at this
      rwa [eval₂_rename, hcomp2, Equiv.symm_apply_apply] at this
    · have := h2 (e a)
      simpa [P] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    · show eval₂ π (Sum.elim y (P.seriesValue π y)) (rename σ (G (e.symm j))) = 0
      rw [eval₂_rename, hcomp2]
      exact h1 _
    · have := h2 (e.symm j)
      simpa [P] using this

theorem pderiv_rename_eq_zero_of_forall_ne {α β : Type*} (f : α → β) (x : β) (hx : ∀ a, f a ≠ x) (p : MvPolynomial α A) :
    pderiv x (rename f p) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (vars_rename f p h)
  exact hx a ha

section
variable (P : ImplicitPresentation κ I) {β ρ' : Type*} (n' : ρ' → ℕ) (arg' : ∀ l, Fin (n' l) → Fin P.m ⊕ β)
  (φ' : ∀ l, MvPowerSeries (Fin (n' l)) κ)

def extendArity : Fin P.r ⊕ ρ' → ℕ := Sum.elim P.n n'

def extendArg : ∀ l, Fin (extendArity P n' l) → Fin P.m ⊕ β
  | Sum.inl l => fun i => Sum.inl (P.arg l i)
  | Sum.inr l => arg' l

def extendSeries : ∀ l, MvPowerSeries (Fin (extendArity P n' l)) κ
  | Sum.inl l => P.φ l
  | Sum.inr l => φ' l

theorem seriesValueOfSystem_extend_inl {F : Type u} [NormedField F] (π : A →+* F) (Y : Fin P.m ⊕ β → F) (l : Fin P.r) :
    seriesValueOfSystem (extendArity P n') (extendArg P n' arg') (extendSeries P n' φ') π Y (Sum.inl l) = P.seriesValue π (Y ∘ Sum.inl) l := rfl

theorem exists_extendedPresentation {F : Type u} [NormedField F] [Fintype β] [DecidableEq β] [Fintype ρ'] [DecidableEq ρ']
    (H : β → MvPolynomial ((Fin P.m ⊕ β) ⊕ (Fin P.r ⊕ ρ')) A) (w₀ : β → A)
    (harg : ∀ l i, Sum.elim P.y₀ w₀ (arg' l i) ∈ I)
    (hH : ∀ j, aeval (Sum.elim (Sum.elim P.y₀ w₀) fun l => algebraMap κ A (extendSeries P n' φ' l 0)) (H j) ∈ I)
    (hJ : ∃ u : A, u * (Matrix.of fun (j b : β) =>
      aeval (Sum.elim (Sum.elim P.y₀ w₀) fun l => algebraMap κ A (extendSeries P n' φ' l 0))
          (pderiv (Sum.inl (Sum.inr b)) (H j)) +
        ∑ l : Fin P.r ⊕ ρ', aeval (Sum.elim (Sum.elim P.y₀ w₀) fun l => algebraMap κ A (extendSeries P n' φ' l 0))
          (pderiv (Sum.inr l) (H j)) *
          ∑ i : Fin (extendArity P n' l), if extendArg P n' arg' l i = Sum.inr b then
            algebraMap κ A (extendSeries P n' φ' l (Finsupp.single i 1)) else 0).det - 1 ∈ I) :
    ∃ (Q : ImplicitPresentation κ I) (e : Fin P.m ⊕ β ≃ Fin Q.m) (g : Fin P.r ⊕ ρ' ≃ Fin Q.r),
      (∀ i, Q.y₀ (e (Sum.inl i)) = P.y₀ i) ∧ (∀ b, Q.y₀ (e (Sum.inr b)) = w₀ b) ∧
      (∀ l, algebraMap κ A (Q.φ (g l) 0) = algebraMap κ A (extendSeries P n' φ' l 0)) ∧
      (∀ (π : A →+* F) (y : Fin Q.m → F) l, Q.seriesValue π y (g l) =
        seriesValueOfSystem (extendArity P n') (extendArg P n' arg') (extendSeries P n' φ') π (y ∘ e) l) ∧
      ∀ (π : A →+* F) (y : Fin Q.m → F), Q.IsSolutionAt π y ↔ P.IsSolutionAt π (y ∘ e ∘ Sum.inl) ∧
        (∀ j, eval₂ π (Sum.elim (y ∘ e) (seriesValueOfSystem (extendArity P n') (extendArg P n' arg') (extendSeries P n' φ') π (y ∘ e)))
          (H j) = 0) ∧ ∀ b, ‖y (e (Sum.inr b)) - π (w₀ b)‖ < 1 := by
  classical
  let σ0 : Fin P.m ⊕ Fin P.r → (Fin P.m ⊕ β) ⊕ (Fin P.r ⊕ ρ') := Sum.map Sum.inl Sum.inl
  have hσ0 : Function.Injective σ0 := Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩
  let G : Fin P.m ⊕ β → MvPolynomial ((Fin P.m ⊕ β) ⊕ (Fin P.r ⊕ ρ')) A :=
    Sum.elim (fun j => rename σ0 (P.G j)) H
  let v := Sum.elim (Sum.elim P.y₀ w₀) fun l => algebraMap κ A (extendSeries P n' φ' l 0)
  have hv : v ∘ σ0 = Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0) := by
    funext x; rcases x with a | l <;> rfl
  have harg2 : ∀ l i, Sum.elim P.y₀ w₀ (extendArg P n' arg' l i) ∈ I := by
    rintro (l | l) i
    · exact P.harg l i
    · exact harg l i
  have hG : ∀ j, aeval v (G j) ∈ I := by
    rintro (j | j)
    · simp only [G, Sum.elim_inl]
      rw [aeval_rename, hv]
      exact P.hG j
    · exact hH j
  have hJ2 : ∃ u : A, u * (jacobianOfSystem (extendArity P n') (extendArg P n' arg') (extendSeries P n' φ') G (Sum.elim P.y₀ w₀)).det - 1 ∈ I := by
    obtain ⟨u₁, h₁⟩ := P.hJ
    obtain ⟨u₂, h₂⟩ := hJ
    set M := jacobianOfSystem (extendArity P n') (extendArg P n' arg') (extendSeries P n' φ') G (Sum.elim P.y₀ w₀) with hMdef
    set MP : Matrix (Fin P.m) (Fin P.m) A := Matrix.of fun (j a : Fin P.m) =>
      aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inl a) (P.G j)) +
        ∑ l : Fin P.r, aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inr l) (P.G j)) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1)) else 0 with hMP
    set D : Matrix β β A := Matrix.of fun (j b : β) =>
      aeval v (pderiv (Sum.inl (Sum.inr b)) (H j)) +
        ∑ l : Fin P.r ⊕ ρ', aeval v (pderiv (Sum.inr l) (H j)) *
          ∑ i : Fin (extendArity P n' l), if extendArg P n' arg' l i = Sum.inr b then
            algebraMap κ A (extendSeries P n' φ' l (Finsupp.single i 1)) else 0 with hD
    have hM : M = Matrix.fromBlocks MP 0 M.toBlocks₂₁ D := by
      ext (j | j) (a | a)
      · simp only [hMdef, jacobianOfSystem, Matrix.of_apply, G, Sum.elim_inl, Matrix.fromBlocks_apply₁₁, hMP,
          Fintype.sum_sum_type]
        have h1 : (Sum.inl (Sum.inl a) : (Fin P.m ⊕ β) ⊕ (Fin P.r ⊕ ρ')) = σ0 (Sum.inl a) := rfl
        have hv' : (Sum.elim (Sum.elim P.y₀ w₀) fun l => algebraMap κ A (extendSeries P n' φ' l 0)) ∘ σ0 =
            Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0) := hv
        rw [h1, pderiv_rename hσ0, aeval_rename, hv']
        have h3 : ∀ l : ρ', pderiv (Sum.inr (Sum.inr l)) (rename σ0 (P.G j)) = 0 := fun l =>
          pderiv_rename_eq_zero_of_forall_ne σ0 _ (by rintro (x | x) <;> simp [σ0]) _
        simp only [h3, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        have h2 : (Sum.inr (Sum.inl l) : (Fin P.m ⊕ β) ⊕ (Fin P.r ⊕ ρ')) = σ0 (Sum.inr l) := rfl
        rw [h2, pderiv_rename hσ0, aeval_rename, hv']
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [extendArg, extendSeries, Sum.inl.injEq]
        congr
      · simp only [hMdef, jacobianOfSystem, Matrix.of_apply, G, Sum.elim_inl, Matrix.fromBlocks_apply₁₂,
          Fintype.sum_sum_type, Matrix.zero_apply]
        have h3 : ∀ l : ρ', pderiv (Sum.inr (Sum.inr l)) (rename σ0 (P.G j)) = 0 := fun l =>
          pderiv_rename_eq_zero_of_forall_ne σ0 _ (by rintro (x | x) <;> simp [σ0]) _
        have h4 : pderiv (Sum.inl (Sum.inr a)) (rename σ0 (P.G j)) = 0 :=
          pderiv_rename_eq_zero_of_forall_ne σ0 _ (by rintro (x | x) <;> simp [σ0]) _
        simp [h3, h4, extendArg]
      · simp [Matrix.toBlocks₂₁]
      · simp [hMdef, hD, G, jacobianOfSystem, v]
    rw [hM, Matrix.det_fromBlocks_zero₁₂]
    refine ⟨u₁ * u₂, ?_⟩
    have := add_mem (I.mul_mem_right (u₂ * D.det) h₁) h₂
    convert this using 1
    ring
  obtain ⟨Q, e, g, h0, hg0, hgv, hs⟩ := exists_implicitPresentation_of_system (κ := κ) (F := F) (extendArity P n') (extendArg P n' arg') (extendSeries P n' φ') G
    (Sum.elim P.y₀ w₀) harg2 hG hJ2
  refine ⟨Q, e, g, fun i => by simpa using h0 (Sum.inl i), fun b => by simpa using h0 (Sum.inr b), hg0, hgv,
    fun π y => ?_⟩
  have hc : (Sum.elim (y ∘ e) (seriesValueOfSystem (extendArity P n') (extendArg P n' arg') (extendSeries P n' φ') π (y ∘ e))) ∘ σ0 =
      Sum.elim (y ∘ e ∘ Sum.inl) (P.seriesValue π (y ∘ e ∘ Sum.inl)) := by
    funext x; rcases x with a | l <;> rfl
  rw [hs]
  simp only [Sum.forall, G, Sum.elim_inl, Sum.elim_inr, eval₂_rename, hc, ImplicitPresentation.IsSolutionAt, Function.comp_apply]
  tauto
end

def IsRefinement (F : Type u) [NormedField F] (P Q : ImplicitPresentation κ I) : Prop :=
  ∃ (ρ : Fin P.m → Fin Q.m) (ρr : Fin P.r → Fin Q.r), (∀ i, Q.y₀ (ρ i) = P.y₀ i) ∧
    (∀ l, algebraMap κ A (Q.φ (ρr l) 0) = algebraMap κ A (P.φ l 0)) ∧
    ∀ (π : A →+* F) (y : Fin Q.m → F), Q.IsSolutionAt π y →
      P.IsSolutionAt π (y ∘ ρ) ∧ ∀ l, Q.seriesValue π y (ρr l) = P.seriesValue π (y ∘ ρ) l

theorem exists_common_refinement {F : Type u} [NormedField F] (P P' : ImplicitPresentation κ I) :
    ∃ Q : ImplicitPresentation κ I, IsRefinement F P Q ∧ IsRefinement F P' Q := by
  classical
  let σ1 : Fin P'.m ⊕ Fin P'.r → (Fin P.m ⊕ Fin P'.m) ⊕ (Fin P.r ⊕ Fin P'.r) := Sum.map Sum.inr Sum.inr
  have hσ1 : Function.Injective σ1 := Sum.map_injective.2 ⟨Sum.inr_injective, Sum.inr_injective⟩
  have hv : (Sum.elim (Sum.elim P.y₀ P'.y₀) fun l => algebraMap κ A (extendSeries P P'.n P'.φ l 0)) ∘ σ1 =
      Sum.elim P'.y₀ fun l => algebraMap κ A (P'.φ l 0) := by
    funext x; rcases x with a | l <;> rfl
  obtain ⟨Q, e, g, h1, h2, hg0, hgv, hs⟩ := exists_extendedPresentation (F := F) P P'.n (fun l i => Sum.inr (P'.arg l i)) P'.φ
    (fun j => rename σ1 (P'.G j)) P'.y₀ (fun l i => P'.harg l i)
    (fun j => by rw [aeval_rename, hv]; exact P'.hG j)
    (by
      obtain ⟨u, hu⟩ := P'.hJ
      refine ⟨u, ?_⟩
      convert hu using 4
      ext j b
      simp only [Matrix.of_apply, Fintype.sum_sum_type]
      have h3 : ∀ l : Fin P.r, pderiv (Sum.inr (Sum.inl l)) (rename σ1 (P'.G j)) = 0 := fun l =>
        pderiv_rename_eq_zero_of_forall_ne σ1 _ (by rintro (x | x) <;> simp [σ1]) _
      simp only [h3, map_zero, zero_mul, Finset.sum_const_zero, zero_add]
      have h1 : (Sum.inl (Sum.inr b) : (Fin P.m ⊕ Fin P'.m) ⊕ (Fin P.r ⊕ Fin P'.r)) = σ1 (Sum.inl b) := rfl
      rw [h1, pderiv_rename hσ1, aeval_rename, hv]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      have h2 : (Sum.inr (Sum.inr l) : (Fin P.m ⊕ Fin P'.m) ⊕ (Fin P.r ⊕ Fin P'.r)) = σ1 (Sum.inr l) := rfl
      rw [h2, pderiv_rename hσ1, aeval_rename, hv]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [extendArg, extendSeries, Sum.inr.injEq]
      congr)
  refine ⟨Q, ⟨e ∘ Sum.inl, g ∘ Sum.inl, h1, fun l => hg0 (Sum.inl l), fun π y hy => ?_⟩,
    ⟨e ∘ Sum.inr, g ∘ Sum.inr, h2, fun l => hg0 (Sum.inr l), fun π y hy => ?_⟩⟩
  · refine ⟨((hs π y).1 hy).1, fun l => ?_⟩
    rw [Function.comp_apply, hgv]
    rfl
  · obtain ⟨-, h3, h4⟩ := (hs π y).1 hy
    have hc : (Sum.elim (y ∘ e) (seriesValueOfSystem (extendArity P P'.n) (extendArg P P'.n fun l i => Sum.inr (P'.arg l i))
        (extendSeries P P'.n P'.φ) π (y ∘ e))) ∘ σ1 = Sum.elim (y ∘ e ∘ Sum.inr) (P'.seriesValue π (y ∘ e ∘ Sum.inr)) := by
      funext x; rcases x with a | l <;> rfl
    refine ⟨⟨fun j => ?_, h4⟩, fun l => ?_⟩
    · have := h3 j
      rwa [eval₂_rename, hc] at this
    · rw [Function.comp_apply, hgv]
      rfl

def Presentation.empty (I : Ideal A) : ImplicitPresentation κ I where
  m := 0
  r := 0
  n := Fin.elim0
  arg := fun l => l.elim0
  φ := fun l => l.elim0
  G := Fin.elim0
  y₀ := Fin.elim0
  harg := fun l => l.elim0
  hG := fun j => j.elim0
  hJ := ⟨1, by simp⟩

def RepresentsAt (F : Type u) [NormedField F] (P : ImplicitPresentation κ I) (z : MvPolynomial (Fin P.m ⊕ Fin P.r) A)
    (f : (A →+* F) → F) (a : A) : Prop :=
  aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z - a ∈ I ∧
    ∀ π, IsAdmissible I π → ∀ y, P.IsSolutionAt π y → f π = eval₂ π (Sum.elim y (P.seriesValue π y)) z

theorem RepresentsAt.exists_of_isRefinement {F : Type u} [NormedField F] {P Q : ImplicitPresentation κ I} (h : IsRefinement F P Q)
    {z : MvPolynomial (Fin P.m ⊕ Fin P.r) A} {f : (A →+* F) → F} {a : A}
    (hf : RepresentsAt F P z f a) : ∃ z', RepresentsAt F Q z' f a := by
  obtain ⟨ρ, ρr, h1, h2, h3⟩ := h
  refine ⟨rename (Sum.map ρ ρr) z, ?_, fun π hπ y hy => ?_⟩
  · rw [aeval_rename]
    have : (Sum.elim Q.y₀ fun l => algebraMap κ A (Q.φ l 0)) ∘ Sum.map ρ ρr =
        Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0) := by
      funext x; rcases x with x | x
      · exact h1 x
      · exact h2 x
    rw [this]
    exact hf.1
  · obtain ⟨hs, hv⟩ := h3 π y hy
    rw [eval₂_rename]
    have : (Sum.elim y (Q.seriesValue π y)) ∘ Sum.map ρ ρr = Sum.elim (y ∘ ρ) (P.seriesValue π (y ∘ ρ)) := by
      funext x; rcases x with x | x
      · rfl
      · exact hv x
    rw [this]
    exact hf.2 π hπ _ hs

theorem exists_common_representsAt {F : Type u} [NormedField F] {ι : Type*} (s : Finset ι) (f : ι → (A →+* F) → F)
    (a : ι → A) (h : ∀ i ∈ s, IsPresentedFunctionWithResidue κ I (f i) (a i)) :
    ∃ (q : ImplicitPresentation κ I) (z : ι → MvPolynomial (Fin q.m ⊕ Fin q.r) A), ∀ i ∈ s, RepresentsAt F q (z i) (f i) (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Presentation.empty I, fun _ => 0, by simp⟩
  | insert i s _ ih =>
    obtain ⟨q, z, hz⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨p, w, hw⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨r, h1, h2⟩ := exists_common_refinement (F := F) q p
    obtain ⟨w', hw'⟩ := RepresentsAt.exists_of_isRefinement h2 (show RepresentsAt F p w (f i) (a i) from hw)
    have hz' : ∀ j, ∃ z' : MvPolynomial (Fin r.m ⊕ Fin r.r) A, j ∈ s → RepresentsAt F r z' (f j) (a j) := fun j => by
      by_cases hj : j ∈ s
      · obtain ⟨z', h3⟩ := RepresentsAt.exists_of_isRefinement h1 (hz j hj)
        exact ⟨z', fun _ => h3⟩
      · exact ⟨0, fun h3 => absurd h3 hj⟩
    choose z' hz'' using hz'
    refine ⟨r, fun j => if j = i then w' else z' j, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji
      simpa using hw'
    · simp only [hji, if_false]
      exact hz'' j ((Finset.mem_insert.1 hj).resolve_left hji)

noncomputable def evalFirstVarsQuotient (I : Ideal A) {α β : Type*} (y₀ : α → A) :
    MvPolynomial (α ⊕ β) A →+* MvPolynomial β (A ⧸ I) :=
  eval₂Hom (C.comp (Ideal.Quotient.mk I)) (Sum.elim (fun i => C (Ideal.Quotient.mk I (y₀ i))) X)

section
variable {α β : Type*} (y₀ : α → A)

theorem evalFirstVarsQuotient_C (a : A) : evalFirstVarsQuotient (β := β) I y₀ (C a) = C (Ideal.Quotient.mk I a) := by simp [evalFirstVarsQuotient]

theorem evalFirstVarsQuotient_X_inl (i : α) : evalFirstVarsQuotient (β := β) I y₀ (X (Sum.inl i)) = C (Ideal.Quotient.mk I (y₀ i)) := by
  simp [evalFirstVarsQuotient]

theorem evalFirstVarsQuotient_X_inr (j : β) : evalFirstVarsQuotient (β := β) I y₀ (X (Sum.inr j)) = X j := by simp [evalFirstVarsQuotient]

theorem pderiv_evalFirstVarsQuotient (j : β) (P : MvPolynomial (α ⊕ β) A) :
    pderiv j (evalFirstVarsQuotient I y₀ P) = evalFirstVarsQuotient I y₀ (pderiv (Sum.inr j) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalFirstVarsQuotient_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul]
    congr 2
    cases v with
    | inl i =>
      rw [evalFirstVarsQuotient_X_inl, pderiv_C, pderiv_X_of_ne (by simp), map_zero]
    | inr l =>
      by_cases h : l = j
      · subst h
        rw [evalFirstVarsQuotient_X_inr, pderiv_X_self, pderiv_X_self, map_one]
      · rw [evalFirstVarsQuotient_X_inr, pderiv_X_of_ne h, pderiv_X_of_ne (by simpa using h), map_zero]

theorem mk_aeval_eq_eval₂_evalFirstVarsQuotient (w₀ : β → A) (Q : MvPolynomial (α ⊕ β) A) :
    Ideal.Quotient.mk I (aeval (Sum.elim y₀ w₀) Q) =
      eval₂ (RingHom.id _) (fun j => Ideal.Quotient.mk I (w₀ j)) (evalFirstVarsQuotient I y₀ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [evalFirstVarsQuotient_C]
  | add p q hp hq => simp only [map_add, hp, hq, eval₂_add]
  | mul_X p v hp =>
    simp only [map_mul, hp, eval₂_mul, aeval_X]
    cases v with
    | inl i => simp [evalFirstVarsQuotient_X_inl]
    | inr l => simp [evalFirstVarsQuotient_X_inr]

theorem evalFirstVarsQuotient_rename_inl (z : MvPolynomial α A) :
    evalFirstVarsQuotient (β := β) I y₀ (rename Sum.inl z) = C (Ideal.Quotient.mk I (aeval y₀ z)) := by
  induction z using MvPolynomial.induction_on with
  | C a => simp [evalFirstVarsQuotient_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, rename_X, evalFirstVarsQuotient_X_inl, aeval_X]

variable {B : Type u} [CommRing B] [Fintype β]

noncomputable def liftCoeffs (ζ : B → MvPolynomial α A) (P : MvPolynomial β B) : MvPolynomial (α ⊕ β) A :=
  ∑ d ∈ P.support, rename Sum.inl (ζ (P.coeff d)) * ∏ j, X (Sum.inr j) ^ d j

theorem map_eq_eval₂_C_comp (τ : B →+* A ⧸ I) (P : MvPolynomial β B) : map τ P = eval₂ (C.comp τ) X P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, eval₂_add]
  | mul_X p n hp => simp [hp]

theorem evalFirstVarsQuotient_liftCoeffs (ζ : B → MvPolynomial α A) (τ : B →+* A ⧸ I) (P : MvPolynomial β B)
    (h : ∀ d ∈ P.support, Ideal.Quotient.mk I (aeval y₀ (ζ (P.coeff d))) = τ (P.coeff d)) :
    evalFirstVarsQuotient I y₀ (liftCoeffs ζ P) = map τ P := by
  rw [liftCoeffs, map_sum, map_eq_eval₂_C_comp, eval₂_eq']
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_mul, map_prod, evalFirstVarsQuotient_rename_inl, h d hd]
  simp [evalFirstVarsQuotient_X_inr]

theorem eval₂_liftCoeffs {F : Type u} [CommRing F] (π : A →+* F) (t : B →+* F) (y : α → F) (w : β → F)
    (ζ : B → MvPolynomial α A) (P : MvPolynomial β B)
    (h : ∀ d ∈ P.support, eval₂ π y (ζ (P.coeff d)) = t (P.coeff d)) :
    eval₂ π (Sum.elim y w) (liftCoeffs ζ P) = eval₂ t w P := by
  rw [liftCoeffs, eval₂_sum, eval₂_eq']
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [eval₂_mul, eval₂_rename, Sum.elim_comp_inl, h d hd, eval₂_prod]
  simp [eval₂_pow]
end

theorem closedUnderImplicitFunctions_of_existsUniqueSolution {F : Type u} [NormedField F] (hsol : ExistsUniqueSolution κ I (F := F)) : ClosedUnderImplicitFunctions κ I (F := F) := by
  classical
  intro B _ T τ hT m G y₀ hG hU
  have hlift : ∀ b, ∃ a, Ideal.Quotient.mk I a = τ b := fun b => Ideal.Quotient.mk_surjective _
  choose a ha using hlift
  let s : Finset B := Finset.univ.biUnion fun i => (G i).support.image fun d => (G i).coeff d
  have hs : ∀ i d, d ∈ (G i).support → (G i).coeff d ∈ s := fun i d hd =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩
  obtain ⟨q, ζ, hζ⟩ := exists_common_representsAt (κ := κ) (F := F) (I := I) s (fun b π => T π b) a
    (fun b _ => hT b _ (ha b))
  let Y0 : Fin q.m ⊕ Fin q.r → A := Sum.elim q.y₀ fun l => algebraMap κ A (q.φ l 0)
  let L : Fin m → MvPolynomial ((Fin q.m ⊕ Fin q.r) ⊕ Fin m) A := fun i => liftCoeffs ζ (G i)
  let κ0 : (Fin q.m ⊕ Fin q.r) ⊕ Fin m → (Fin q.m ⊕ Fin m) ⊕ (Fin q.r ⊕ Empty) :=
    Sum.elim (Sum.elim (fun x => Sum.inl (Sum.inl x)) fun l => Sum.inr (Sum.inl l)) fun j => Sum.inl (Sum.inr j)
  have hκ0 : Function.Injective κ0 := by
    rintro ((x | x) | x) ((y | y) | y) h <;> simp_all [κ0]
  let n' : Empty → ℕ := fun e => e.elim
  let arg' : ∀ l, Fin (n' l) → Fin q.m ⊕ Fin m := fun e => e.elim
  let φ' : ∀ l, MvPowerSeries (Fin (n' l)) κ := fun e => e.elim
  let v := Sum.elim (Sum.elim q.y₀ y₀) fun l => algebraMap κ A (extendSeries q n' φ' l 0)
  have hv : v ∘ κ0 = Sum.elim Y0 y₀ := by
    funext x; rcases x with (x | x) | x <;> rfl
  have hP : ∀ i, evalFirstVarsQuotient I Y0 (L i) = map τ (G i) := fun i => evalFirstVarsQuotient_liftCoeffs _ _ _ _ fun d hd => by
    rw [← ha]
    exact Ideal.Quotient.eq.2 (hζ _ (hs i d hd)).1
  obtain ⟨Q, e, g, h1, h2, hg0, hgv, hsQ⟩ := exists_extendedPresentation (F := F) q n' arg' φ'
    (fun i => rename κ0 (L i)) y₀ (fun l => l.elim)
    (fun i => by
      rw [aeval_rename, hv, ← Ideal.Quotient.eq_zero_iff_mem, mk_aeval_eq_eval₂_evalFirstVarsQuotient, hP, eval₂_map]
      simpa using hG i)
    (by
      obtain ⟨c, hc⟩ := hU.exists_left_inv
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective c
      refine ⟨u, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, RingHom.map_det]
      have : (Ideal.Quotient.mk I).mapMatrix (Matrix.of fun (j b : Fin m) =>
          aeval v (pderiv (Sum.inl (Sum.inr b)) (rename κ0 (L j))) +
            ∑ l : Fin q.r ⊕ Empty, aeval v (pderiv (Sum.inr l) (rename κ0 (L j))) *
              ∑ i : Fin (extendArity q n' l), if extendArg q n' arg' l i = Sum.inr b then
                algebraMap κ A (extendSeries q n' φ' l (Finsupp.single i 1)) else 0) =
          Matrix.of fun i j => eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) (pderiv j (G i)) := by
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Fintype.sum_sum_type]
        have hz : ∀ l : Fin q.r, (∑ i' : Fin (extendArity q n' (Sum.inl l)),
            if extendArg q n' arg' (Sum.inl l) i' = Sum.inr j then
              algebraMap κ A (extendSeries q n' φ' (Sum.inl l) (Finsupp.single i' 1)) else 0) = 0 := fun l => by
          simp [extendArg]
        simp only [hz, mul_zero, Finset.sum_const_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        have h5 : (Sum.inl (Sum.inr j) : (Fin q.m ⊕ Fin m) ⊕ (Fin q.r ⊕ Empty)) = κ0 (Sum.inr j) := rfl
        rw [h5, pderiv_rename hκ0, aeval_rename, hv, mk_aeval_eq_eval₂_evalFirstVarsQuotient, ← pderiv_evalFirstVarsQuotient, hP, pderiv_map, eval₂_map]
        simp
      rw [this, hc, sub_self])
  have hsolQ := hsol Q
  let Ysol : (A →+* F) → Fin Q.m → F := fun π => if h : ∃ Y, Q.IsSolutionAt π Y then h.choose else 0
  have hY : ∀ π, IsAdmissible I π → Q.IsSolutionAt π (Ysol π) ∧ ∀ Y, Q.IsSolutionAt π Y → Y = Ysol π := fun π hπ => by
    obtain ⟨Y, hY1, hY2⟩ := hsolQ π hπ
    have hex : ∃ Y, Q.IsSolutionAt π Y := ⟨Y, hY1⟩
    have : Ysol π = hex.choose := dif_pos hex
    refine ⟨this ▸ hex.choose_spec, fun Y' hY' => ?_⟩
    rw [this, hY2 Y' hY', hY2 _ hex.choose_spec]
  refine ⟨fun π j => Ysol π (e (Sum.inr j)), fun j => ⟨Q, X (Sum.inl (e (Sum.inr j))), ?_, ?_⟩, ?_⟩
  · simp [h2]
  · intro π hπ Y hYs
    simp [(hY π hπ).2 Y hYs]
  · intro π hπ i
    obtain ⟨hq, hH, -⟩ := (hsQ π (Ysol π)).1 (hY π hπ).1
    have := hH i
    rw [eval₂_rename] at this
    have hc : (Sum.elim (Ysol π ∘ e) (seriesValueOfSystem (extendArity q n') (extendArg q n' arg') (extendSeries q n' φ') π (Ysol π ∘ e))) ∘ κ0 =
        Sum.elim (Sum.elim (Ysol π ∘ e ∘ Sum.inl) (q.seriesValue π (Ysol π ∘ e ∘ Sum.inl))) (Ysol π ∘ e ∘ Sum.inr) := by
      funext x; rcases x with (x | x) | x <;> rfl
    rw [hc, eval₂_liftCoeffs π (T π) _ _ ζ (G i) fun d hd => ((hζ _ (hs i d hd)).2 π hπ _ hq).symm] at this
    exact this

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.ImplicitFunctions
