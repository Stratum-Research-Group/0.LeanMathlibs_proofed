import Desingularization.CompleteValuedFields.AdditiveCurveInClosure

namespace Desingularization.NonarchimedeanAnalysis.AdditiveCurves
open Polynomial

variable {κ : Type*} [Field κ]

lemma comp_insertNth {m : ℕ} {α β : Type*} (i : Fin (m + 1)) (G : α → β) (z : α) (v : Fin m → α) :
    (fun k => G (Fin.insertNth (α := fun _ => α) i z v k)) =
      Fin.insertNth (α := fun _ => β) i (G z) (fun l => G (v l)) := by
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l, rfl⟩ <;> simp

def deleteCoordinate {m : ℕ} (i : Fin (m + 1)) : (Fin (m + 1) → κ) →+ (Fin m → κ) where
  toFun x := fun k => x (i.succAbove k)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma insertNth_deleteCoordinate {m : ℕ} (i : Fin (m + 1)) (x : Fin (m + 1) → κ) (hx : x i = 0) :
    Fin.insertNth (α := fun _ => κ) i 0 (deleteCoordinate i x) = x := by
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l, rfl⟩
  · simp [hx]
  · simp [deleteCoordinate]

theorem exists_isAdditiveCurveInClosure_of_eval_coord_eq_zero [Infinite κ] {m : ℕ} (A : AddSubgroup (Fin (m + 1) → κ))
    (hA : (A : Set (Fin (m + 1) → κ)).Infinite) (i : Fin (m + 1)) (P : κ[X]) (hP0 : P ≠ 0)
    (hPA : ∀ x ∈ A, P.eval (x i) = 0)
    (ih : ∀ B : AddSubgroup (Fin m → κ), (B : Set (Fin m → κ)).Infinite → ∃ c, IsAdditiveCurveInClosure B c) :
    ∃ c, IsAdditiveCurveInClosure A c := by
  classical
  set B0 : AddSubgroup (Fin (m + 1) → κ) := A ⊓ (Pi.evalAddMonoidHom (fun _ => κ) i).ker
  have hB0 : ∀ x, x ∈ B0 ↔ x ∈ A ∧ x i = 0 := by
    intro x; simp [B0, AddMonoidHom.mem_ker]
  have hB0inf : (B0 : Set (Fin (m + 1) → κ)).Infinite := by
    intro hfin
    apply hA
    have hS : {r : κ | P.eval r = 0}.Finite :=
      (P.roots.toFinset.finite_toSet).subset (fun r hr => by
        simp only [Set.mem_ofPred_eq] at hr
        simp [Polynomial.mem_roots hP0, hr])
    refine (hS.biUnion (t := fun r => {x : Fin (m + 1) → κ | x ∈ A ∧ x i = r}) ?_).subset ?_
    · intro r _
      by_cases hne : ∃ x0, x0 ∈ A ∧ x0 i = r
      · obtain ⟨x0, hx0A, hx0r⟩ := hne
        refine (hfin.image (fun b => x0 + b)).subset ?_
        intro x hx
        refine ⟨x - x0, ?_, by simp⟩
        rw [SetLike.mem_coe, hB0]
        exact ⟨A.sub_mem hx.1 hx0A, by simp [hx.2, hx0r]⟩
      · push Not at hne
        convert Set.finite_empty using 1
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hne x h.1 h.2
    · intro x hx
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨x i, hPA x hx, hx, rfl⟩
  set B := B0.map (deleteCoordinate i)
  have hBinf : (B : Set (Fin m → κ)).Infinite := by
    rw [AddSubgroup.coe_map]
    refine hB0inf.image ?_
    intro x hx y hy hxy
    rw [← insertNth_deleteCoordinate i x ((hB0 x).mp hx).2, ← insertNth_deleteCoordinate i y ((hB0 y).mp hy).2, hxy]
  obtain ⟨c'', hc0, hcadd, hcf⟩ := ih B hBinf
  refine ⟨Fin.insertNth (α := fun _ => κ[X]) i 0 c'', ?_, ?_, ?_⟩
  · intro h
    apply hc0
    ext1 l
    have := congrFun h (i.succAbove l)
    simpa using this
  · intro k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l, rfl⟩
    · simpa using (isAdditive_zero : IsAdditive (0 : κ[X]))
    · simpa using hcadd l
  · intro f hf a
    have hX : ∀ y : Fin m → κ, (fun k => MvPolynomial.eval y
        (Fin.insertNth (α := fun _ => MvPolynomial (Fin m) κ) i 0 MvPolynomial.X k)) =
          Fin.insertNth (α := fun _ => κ) i 0 y := by
      intro y
      rw [comp_insertNth i (MvPolynomial.eval y)]
      simp
    have h3 := hcf (MvPolynomial.aeval
      (Fin.insertNth (α := fun _ => MvPolynomial (Fin m) κ) i 0 MvPolynomial.X) f) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.mp hy
      rw [eval_aeval_mvPolynomial, hX, insertNth_deleteCoordinate i x ((hB0 x).mp hx).2]
      exact hf x ((hB0 x).mp hx).1) a
    rw [eval_aeval_mvPolynomial, hX] at h3
    rw [comp_insertNth i (Polynomial.eval a)]
    simpa using h3

end Desingularization.NonarchimedeanAnalysis.AdditiveCurves
