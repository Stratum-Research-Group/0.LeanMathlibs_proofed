import Desingularization.HenselianFunctions.UnitBallHenselSolution
open MvPolynomial
universe u
namespace Desingularization.HenselianFunctions
namespace IsHenselianFunction

variable {A : Type u} [CommRing A] {F : Type u} [NormedField F] {I : Ideal A}

theorem exists_of_fintype_of_jacobian_unit {κ : Type*} [Fintype κ] [DecidableEq κ] (G : κ → MvPolynomial κ A) (y₀ : κ → A)
    (hG : ∀ k, aeval y₀ (G k) ∈ I)
    (hJ : ∃ u : A, u * (Matrix.of fun i j => aeval y₀ (pderiv j (G i))).det - 1 ∈ I) :
    ∃ (q : SquareSystemWithApproxRoot A I) (e : κ ≃ Fin q.m), (∀ k, q.y₀ (e k) = y₀ k) ∧
      ∀ (π : A →+* F) (y : Fin q.m → F), q.IsHenselSolution π y ↔
        (∀ k, eval₂ π (y ∘ e) (G k) = 0) ∧ ∀ k, ‖y (e k) - π (y₀ k)‖ < 1 := by
  let e := Fintype.equivFin κ
  have hy₀ : (fun i => y₀ (e.symm i)) ∘ e = y₀ := by funext k; simp
  let q : SquareSystemWithApproxRoot A I :=
    { m := Fintype.card κ
      G := fun i => rename e (G (e.symm i))
      y₀ := fun i => y₀ (e.symm i)
      hG := fun i => by
        rw [aeval_rename, hy₀]
        exact hG _
      hJ := by
        obtain ⟨u, hu⟩ := hJ
        refine ⟨u, ?_⟩
        have : jacobian (fun i => rename e (G (e.symm i))) (fun i => y₀ (e.symm i)) =
            (Matrix.of fun i j => aeval y₀ (pderiv j (G i))).submatrix e.symm e.symm := by
          ext i j
          simp only [jacobian, Matrix.submatrix_apply, Matrix.of_apply]
          have h1 : pderiv j (rename e (G (e.symm i))) = rename e (pderiv (e.symm j) (G (e.symm i))) := by
            have := pderiv_rename (R := A) e.injective (e.symm j) (G (e.symm i))
            simpa using this
          rw [h1, aeval_rename, hy₀]
        rw [this, Matrix.det_submatrix_equiv_self]
        exact hu }
  refine ⟨q, e, fun k => by simp [q], fun π y => ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := h1 (e k)
      simpa [q, eval₂_rename] using this
    · have := h2 (e k)
      simpa [q] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · show eval₂ π y (rename e (G (e.symm i))) = 0
      rw [eval₂_rename]
      exact h1 _
    · have := h2 (e.symm i)
      simpa [q] using this

theorem pderiv_inr_rename_inl {α β : Type*} (j : β) (P : MvPolynomial α A) :
    pderiv (Sum.inr j) (rename (Sum.inl : α → α ⊕ β) P) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  have := vars_rename (Sum.inl : α → α ⊕ β) P h
  simp at this

theorem exists_extension_of_jacobian_unit (p : SquareSystemWithApproxRoot A I) (k : ℕ) (H : Fin k → MvPolynomial (Fin p.m ⊕ Fin k) A) (w₀ : Fin k → A)
    (hH : ∀ i, aeval (Sum.elim p.y₀ w₀) (H i) ∈ I)
    (hJ : ∃ u : A, u * (Matrix.of fun i j =>
      aeval (Sum.elim p.y₀ w₀) (pderiv (Sum.inr j) (H i))).det - 1 ∈ I) :
    ∃ (q : SquareSystemWithApproxRoot A I) (ρ : Fin p.m → Fin q.m) (σ : Fin k → Fin q.m),
      (∀ i, q.y₀ (ρ i) = p.y₀ i) ∧ (∀ i, q.y₀ (σ i) = w₀ i) ∧
      ∀ (π : A →+* F) (y : Fin q.m → F), q.IsHenselSolution π y ↔ p.IsHenselSolution π (y ∘ ρ) ∧
        (∀ i, eval₂ π (Sum.elim (y ∘ ρ) (y ∘ σ)) (H i) = 0) ∧ ∀ i, ‖y (σ i) - π (w₀ i)‖ < 1 := by
  classical
  let G : Fin p.m ⊕ Fin k → MvPolynomial (Fin p.m ⊕ Fin k) A :=
    Sum.elim (fun i => rename Sum.inl (p.G i)) H
  have hG : ∀ k, aeval (Sum.elim p.y₀ w₀) (G k) ∈ I := by
    rintro (i | i)
    · simp only [G, Sum.elim_inl, aeval_rename, Sum.elim_comp_inl]
      exact p.hG i
    · exact hH i
  have hJ' : ∃ u : A, u * (Matrix.of fun i j => aeval (Sum.elim p.y₀ w₀) (pderiv j (G i))).det - 1 ∈ I := by
    obtain ⟨u₁, h₁⟩ := p.hJ
    obtain ⟨u₂, h₂⟩ := hJ
    set M : Matrix _ _ A := Matrix.of fun i j => aeval (Sum.elim p.y₀ w₀) (pderiv j (G i)) with hMdef
    set D : Matrix (Fin k) (Fin k) A := Matrix.of fun i j =>
      aeval (Sum.elim p.y₀ w₀) (pderiv (Sum.inr j) (H i)) with hD
    have hM : M = Matrix.fromBlocks (jacobian p.G p.y₀) 0 M.toBlocks₂₁ D := by
      ext (i | i) (j | j)
      · simp only [hMdef, Matrix.of_apply, G, Sum.elim_inl, Matrix.fromBlocks_apply₁₁, jacobian]
        rw [pderiv_rename Sum.inl_injective, aeval_rename, Sum.elim_comp_inl]
      · simp [hMdef, G, pderiv_inr_rename_inl]
      · simp [Matrix.toBlocks₂₁]
      · simp [hMdef, hD, G]
    rw [hM, Matrix.det_fromBlocks_zero₁₂]
    refine ⟨u₁ * u₂, ?_⟩
    have := add_mem (I.mul_mem_right (u₂ * D.det) h₁) h₂
    convert this using 1
    ring
  obtain ⟨q, e, h0, hs⟩ := exists_of_fintype_of_jacobian_unit (I := I) (F := F) G (Sum.elim p.y₀ w₀) hG hJ'
  refine ⟨q, e ∘ Sum.inl, e ∘ Sum.inr, fun i => by simpa using h0 (Sum.inl i),
    fun i => by simpa using h0 (Sum.inr i), fun π y => ?_⟩
  have hy : y ∘ e = Sum.elim (y ∘ e ∘ Sum.inl) (y ∘ e ∘ Sum.inr) := by
    funext i
    rcases i with i | i <;> rfl
  rw [hs, hy]
  simp only [Sum.forall, G, Sum.elim_inl, Sum.elim_inr, eval₂_rename, Sum.elim_comp_inl, SquareSystemWithApproxRoot.IsHenselSolution,
    Function.comp]
  tauto

def IsFinerThan (F : Type u) [NormedField F] (p q : SquareSystemWithApproxRoot A I) : Prop :=
  ∃ ρ : Fin p.m → Fin q.m, (∀ i, q.y₀ (ρ i) = p.y₀ i) ∧
    ∀ (π : A →+* F) (y : Fin q.m → F), q.IsHenselSolution π y → p.IsHenselSolution π (y ∘ ρ)

theorem exists_common_isFinerThan (p p' : SquareSystemWithApproxRoot A I) : ∃ q : SquareSystemWithApproxRoot A I, IsFinerThan F p q ∧ IsFinerThan F p' q := by
  obtain ⟨q, ρ, σ, h1, h2, hs⟩ := exists_extension_of_jacobian_unit (F := F) p p'.m (fun i => rename Sum.inr (p'.G i)) p'.y₀
    (fun i => by simpa [aeval_rename] using p'.hG i)
    (by
      obtain ⟨u, hu⟩ := p'.hJ
      refine ⟨u, ?_⟩
      convert hu using 4
      ext i j
      simp only [Matrix.of_apply, jacobian]
      rw [pderiv_rename Sum.inr_injective, aeval_rename, Sum.elim_comp_inr])
  refine ⟨q, ⟨ρ, h1, fun π y hy => ((hs π y).1 hy).1⟩, ⟨σ, h2, fun π y hy => ?_⟩⟩
  obtain ⟨-, h3, h4⟩ := (hs π y).1 hy
  refine ⟨fun i => ?_, h4⟩
  have := h3 i
  simpa [eval₂_rename] using this

def Presentations.empty (I : Ideal A) : SquareSystemWithApproxRoot A I where
  m := 0
  G := Fin.elim0
  y₀ := Fin.elim0
  hG := fun i => i.elim0
  hJ := ⟨1, by simp⟩

def RepresentsHenselianFunction (F : Type u) [NormedField F] (p : SquareSystemWithApproxRoot A I) (z : MvPolynomial (Fin p.m) A) (f : (A →+* F) → F)
    (a : A) : Prop :=
  aeval p.y₀ z - a ∈ I ∧ ∀ π, IsAdmissible I π → ∀ y, p.IsHenselSolution π y → f π = eval₂ π y z

theorem RepresentsHenselianFunction.exists_of_isFinerThan {p q : SquareSystemWithApproxRoot A I} (h : IsFinerThan F p q) {z : MvPolynomial (Fin p.m) A} {f : (A →+* F) → F} {a : A}
    (hf : RepresentsHenselianFunction F p z f a) : ∃ z', RepresentsHenselianFunction F q z' f a := by
  obtain ⟨ρ, h1, h2⟩ := h
  refine ⟨rename ρ z, ?_, fun π hπ y hy => ?_⟩
  · rw [aeval_rename]
    have : q.y₀ ∘ ρ = p.y₀ := funext h1
    rw [this]
    exact hf.1
  · rw [eval₂_rename]
    exact hf.2 π hπ _ (h2 π y hy)

theorem exists_representsHenselianFunction_finset {ι : Type*} (s : Finset ι) (f : ι → (A →+* F) → F) (a : ι → A)
    (h : ∀ i ∈ s, IsHenselianFunctionWithResidue I (f i) (a i)) :
    ∃ (q : SquareSystemWithApproxRoot A I) (z : ι → MvPolynomial (Fin q.m) A), ∀ i ∈ s, RepresentsHenselianFunction F q (z i) (f i) (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Presentations.empty I, fun _ => 0, by simp⟩
  | insert i s _ ih =>
    obtain ⟨q, z, hz⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨p, w, hw⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨r, h1, h2⟩ := exists_common_isFinerThan (F := F) q p
    obtain ⟨w', hw'⟩ := RepresentsHenselianFunction.exists_of_isFinerThan h2 (show RepresentsHenselianFunction F p w (f i) (a i) from hw)
    have hz' : ∀ j, ∃ z' : MvPolynomial (Fin r.m) A, j ∈ s → RepresentsHenselianFunction F r z' (f j) (a j) := fun j => by
      by_cases hj : j ∈ s
      · obtain ⟨z', h3⟩ := RepresentsHenselianFunction.exists_of_isFinerThan h1 (hz j hj)
        exact ⟨z', fun _ => h3⟩
      · exact ⟨0, fun h3 => absurd h3 hj⟩
    choose z' hz'' using hz'
    refine ⟨r, fun j => if j = i then w' else z' j, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji
      simpa using hw'
    · simp only [hji, if_false]
      exact hz'' j ((Finset.mem_insert.1 hj).resolve_left hji)

theorem exists_representsHenselianFunction_pair {f g : (A →+* F) → F} {a b : A} (hf : IsHenselianFunctionWithResidue I f a) (hg : IsHenselianFunctionWithResidue I g b) :
    ∃ (q : SquareSystemWithApproxRoot A I) (z w : MvPolynomial (Fin q.m) A), RepresentsHenselianFunction F q z f a ∧ RepresentsHenselianFunction F q w g b := by
  obtain ⟨p, z, hz⟩ := hf
  obtain ⟨p', w, hw⟩ := hg
  obtain ⟨q, h1, h2⟩ := exists_common_isFinerThan (F := F) p p'
  obtain ⟨z', hz'⟩ := RepresentsHenselianFunction.exists_of_isFinerThan h1 (show RepresentsHenselianFunction F p z f a from hz)
  obtain ⟨w', hw'⟩ := RepresentsHenselianFunction.exists_of_isFinerThan h2 (show RepresentsHenselianFunction F p' w g b from hw)
  exact ⟨q, z', w', hz', hw'⟩

end IsHenselianFunction
end Desingularization.HenselianFunctions
