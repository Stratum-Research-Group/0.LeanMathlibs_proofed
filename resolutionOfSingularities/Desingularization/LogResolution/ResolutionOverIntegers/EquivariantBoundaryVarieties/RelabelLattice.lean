import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogSettingStrata
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.OrderLattice
open Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u v

def precompEquivAddHom {C : Type u} {D : Type v} (e : C ≃ D) : (D → ℤ) →+ (C → ℤ) where
  toFun μ := μ ∘ e
  map_zero' := rfl
  map_add' _ _ := rfl

theorem precompEquivAddHom_surjective {C : Type u} {D : Type v} (e : C ≃ D) : Function.Surjective (precompEquivAddHom e) :=
  fun f => ⟨f ∘ e.symm, by ext c; simp [precompEquivAddHom]⟩

def relabelLattice {C : Type u} {D : Type v} (e : C ≃ D) (Λ : AddSubgroup (C → ℤ)) : AddSubgroup (D → ℤ) :=
  Λ.comap (precompEquivAddHom e)

theorem mem_relabelLattice {C : Type u} {D : Type v} (e : C ≃ D) (Λ : AddSubgroup (C → ℤ)) (μ : D → ℤ) :
    μ ∈ relabelLattice e Λ ↔ μ ∘ e ∈ Λ := Iff.rfl

theorem index_relabelLattice {C : Type u} {D : Type v} (e : C ≃ D) (Λ : AddSubgroup (C → ℤ)) :
    (relabelLattice e Λ).index = Λ.index :=
  AddSubgroup.index_comap_of_surjective Λ (precompEquivAddHom_surjective e)

theorem finiteIndex_relabelLattice_iff {C : Type u} {D : Type v} (e : C ≃ D) (Λ : AddSubgroup (C → ℤ)) :
    (relabelLattice e Λ).FiniteIndex ↔ Λ.FiniteIndex := by
  rw [AddSubgroup.finiteIndex_iff, AddSubgroup.finiteIndex_iff, index_relabelLattice]

theorem exists_int_weightedSum_eq_of_mem_closure {C : Type u} [Fintype C] (w : C → ℚ) (S : Set (C → ℤ))
    (h : ∀ s ∈ S, ∃ z : ℤ, ∑ j, w j * (s j : ℚ) = z) : ∀ l ∈ AddSubgroup.closure S, ∃ z : ℤ, ∑ j, w j * (l j : ℚ) = z := by
  intro l hl
  induction hl using AddSubgroup.closure_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, ha, hb]⟩
  | neg x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨-a, by simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, ha]⟩

theorem exists_nonneg_mem_zero_set_eq {C : Type u} (Λ : AddSubgroup (C → ℤ)) (hΛ : Λ.FiniteIndex) (T : Set C) :
    ∃ l ∈ Λ, (∀ j, 0 ≤ l j) ∧ ∀ j, (l j = 0 ↔ j ∈ T) := by
  classical
  have h0 : Λ.index ≠ 0 := AddSubgroup.finiteIndex_iff.1 hΛ
  refine ⟨Λ.index • (fun j => if j ∈ T then (0 : ℤ) else 1), AddSubgroup.nsmul_index_mem Λ _, ?_, ?_⟩
  · intro j; by_cases hj : j ∈ T <;> simp [hj]
  · intro j; by_cases hj : j ∈ T <;> simp [hj, h0]

theorem exists_nonzero_weight_of_finiteIndex_ne_top (hE : Desingularization.CommutativeAlgebraAndCones.RationalCones.ExistsNonzeroBoxPoint) {C : Type u} [Fintype C] (Λ : AddSubgroup (C → ℤ)) (h1 : Λ.FiniteIndex)
    (h2 : Λ ≠ ⊤) : ∃ w : C → ℚ, (∀ l ∈ Λ, ∃ z : ℤ, ∑ j, w j * (l j : ℚ) = z) ∧ w ≠ 0 ∧ ∀ j, 0 ≤ w j ∧ w j < 1 := by
  classical
  let e := Fintype.equivFin C
  have h1' : (relabelLattice e Λ).FiniteIndex := (finiteIndex_relabelLattice_iff _ _).2 h1
  have h2' : relabelLattice e Λ ≠ ⊤ := by
    intro ht; apply h2
    rw [eq_top_iff]; intro l _
    have : (l ∘ e.symm) ∈ relabelLattice e Λ := by rw [ht]; trivial
    rw [mem_relabelLattice] at this
    have e2 : (l ∘ e.symm) ∘ e = l := by ext c; simp
    rwa [e2] at this
  obtain ⟨w, hw, hw0, hwb⟩ := hE (Fin (Fintype.card C)) (relabelLattice e Λ) h1' h2'
  refine ⟨w ∘ e, ?_, ?_, fun j => hwb (e j)⟩
  · intro l hl
    have : l ∘ e.symm ∈ relabelLattice e Λ := by
      rw [mem_relabelLattice]
      have e2 : (l ∘ e.symm) ∘ e = l := by ext c; simp
      rwa [e2]
    obtain ⟨z, hz⟩ := hw _ this
    refine ⟨z, ?_⟩
    rw [← hz]
    exact Fintype.sum_equiv e _ _ (fun c => by simp)
  · intro h; apply hw0
    ext i
    have := congrFun h (e.symm i)
    simpa using this

theorem finiteIndex_and_index_lt_of_starSubdivision (hS : Desingularization.CommutativeAlgebraAndCones.RationalCones.StarSubdivisionIndexLt) {C C' : Type u} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
    (Λ : AddSubgroup (C → ℤ)) (Λ' : AddSubgroup (C' → ℤ)) (Φ : C' → C → ℚ) (o : C') (g : C' → C) (v : C → ℚ) (i : C)
    (hΛ : Λ.FiniteIndex)
    (himg : ∀ μ : C' → ℤ, μ ∈ Λ' ↔ ∃ l ∈ Λ, ∀ ξ, (μ ξ : ℚ) = ∑ j, Φ ξ j * (l j : ℚ))
    (hΦo : Φ o = v) (hΦ : ∀ ξ, ξ ≠ o → Φ ξ = Pi.single (g ξ) 1)
    (hg : ∀ ξ ξ', ξ ≠ o → ξ' ≠ o → g ξ = g ξ' → ξ = ξ') (hv0 : ∀ j, 0 ≤ v j)
    (hvd : ∀ l ∈ Λ, ∃ z : ℤ, ∑ j, v j * (l j : ℚ) = z) (hv1 : ∀ j, v j < 1) (hvi : 0 < v i)
    (hgi : ∀ ξ, ξ ≠ o → g ξ ≠ i) : Λ'.FiniteIndex ∧ Λ'.index < Λ.index := by
  let eC := Fintype.equivFin C
  let eD := Fintype.equivFin C'
  have sumC : ∀ f : C → ℚ, ∑ j, f j = ∑ y, f (eC.symm y) := fun f =>
    Fintype.sum_equiv eC _ _ (fun c => by simp)
  have key := hS (Fin (Fintype.card C)) (Fin (Fintype.card C')) (relabelLattice eC Λ) (relabelLattice eD Λ')
    (fun x y => Φ (eD.symm x) (eC.symm y)) (eD o) (fun x => eC (g (eD.symm x))) (v ∘ eC.symm) (eC i)
    ((finiteIndex_relabelLattice_iff _ _).2 hΛ) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [finiteIndex_relabelLattice_iff, index_relabelLattice, index_relabelLattice] at key; exact key
  · intro μ
    rw [mem_relabelLattice, himg]
    constructor
    · rintro ⟨l, hl, h⟩
      refine ⟨l ∘ eC.symm, by rw [mem_relabelLattice]; convert hl; ext c; simp, fun x => ?_⟩
      have := h (eD.symm x)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      rw [this, sumC]; simp
    · rintro ⟨l₁, hl₁, h⟩
      refine ⟨l₁ ∘ eC, hl₁, fun ξ => ?_⟩
      have := h (eD ξ)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this ⊢
      rw [this, sumC]; simp
  · refine ⟨?_, fun x hx => ?_, fun x x' hx hx' he => ?_, fun j => hv0 _⟩
    · ext y; simp [hΦo]
    · have hx2 : eD.symm x ≠ o := fun h => hx (by rw [← h]; simp)
      ext y
      simp only [hΦ _ hx2, Pi.single_apply, Equiv.symm_apply_eq]
    · have := hg _ _ (fun h => hx (by rw [← h]; simp)) (fun h => hx' (by rw [← h]; simp)) (eC.injective he)
      simpa using congrArg eD this
  · intro l₁ hl₁
    obtain ⟨z, hz⟩ := hvd _ hl₁
    refine ⟨z, ?_⟩
    rw [← hz, sumC]; simp [precompEquivAddHom]
  · intro j; exact hv1 _
  · simpa using hvi
  · intro x hx h
    have hx2 : eD.symm x ≠ o := fun h' => hx (by rw [← h']; simp)
    exact hgi _ hx2 (eC.injective h)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.OrderLattice
