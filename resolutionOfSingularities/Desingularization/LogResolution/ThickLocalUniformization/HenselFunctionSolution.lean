import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselClosureProperties
open MvPolynomial Matrix

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

noncomputable def differentialAt {A : Type u} [CommRing A] {σ : Type} [Fintype σ] (r : σ → A) (P : MvPolynomial σ A) (v : σ → A) : A :=
  ∑ x, aeval r (pderiv x P) * v x

theorem eval₂_inl_add_inr_eq_differentialAt {A : Type u} [CommRing A] {σ : Type} [Fintype σ] (r v : σ → A) (P : MvPolynomial σ A) :
    eval₂ (algebraMap A (DualNumber A)) (fun x => (TrivSqZeroExt.inl (r x) + TrivSqZeroExt.inr (v x) : DualNumber A)) P =
      TrivSqZeroExt.inl (aeval r P) + TrivSqZeroExt.inr (differentialAt r P v) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [differentialAt, TrivSqZeroExt.algebraMap_eq_inl]
  | add p q hp hq =>
    rw [eval₂_add, hp, hq]
    ext <;> simp [differentialAt, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [eval₂_mul, hp, eval₂_X]
    have : differentialAt r (p * X i) v = aeval r p * v i + differentialAt r p v * r i := by
      simp only [differentialAt, Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul]
      congr 1
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; rw [pderiv_X_of_ne (Ne.symm hj)]; simp
        · simp
      · exact Finset.sum_congr rfl fun x _ => by ring
    rw [this]
    ext <;> simp [mul_comm, add_comm]

theorem differentialAt_rename {A : Type u} [CommRing A] {σ τ : Type} [Fintype σ] [Fintype τ] (f : σ → τ) (r v : τ → A)
    (P : MvPolynomial σ A) : differentialAt r (rename f P) v = differentialAt (r ∘ f) P (v ∘ f) := by
  have h1 := eval₂_inl_add_inr_eq_differentialAt r v (rename f P)
  rw [eval₂_rename] at h1
  have h2 := eval₂_inl_add_inr_eq_differentialAt (r ∘ f) (v ∘ f) P
  have h3 := congrArg TrivSqZeroExt.snd (h1.symm.trans h2)
  simpa using h3

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A]

theorem jacobian_mulVec_eq_differentialAt {m r : ℕ} (n : Fin r → ℕ) (arg : ∀ l, Fin (n l) → Fin m) (c : ∀ l, Fin (n l) → A)
    (R : Fin m ⊕ Fin r → A) (G : Fin m → MvPolynomial (Fin m ⊕ Fin r) A) (v : Fin m → A) (j : Fin m) :
    ((Matrix.of fun (j a : Fin m) => aeval R (pderiv (Sum.inl a) (G j)) +
      ∑ l : Fin r, aeval R (pderiv (Sum.inr l) (G j)) * ∑ i : Fin (n l), if arg l i = a then c l i else 0) *ᵥ v) j =
      differentialAt R (G j) (Sum.elim v fun l => ∑ i, c l i * v (arg l i)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, differentialAt, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem exists_mul_det_sub_one_mem_of_surjective_mod {m : ℕ} (I : Ideal A) (M : Matrix (Fin m) (Fin m) A)
    (h : ∀ t : Fin m → A, ∃ v, ∀ j, (M *ᵥ v) j - t j ∈ I) : ∃ u : A, u * M.det - 1 ∈ I := by
  choose v hv using fun a : Fin m => h (Pi.single a 1)
  let W : Matrix (Fin m) (Fin m) A := Matrix.of fun b a => v a b
  refine ⟨W.det, ?_⟩
  rw [mul_comm, ← Matrix.det_mul, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, RingHom.map_det]
  have : (Ideal.Quotient.mk I).mapMatrix (M * W) = 1 := by
    ext j a
    have h1 := Ideal.Quotient.eq.2 (hv a j)
    have h2 : (M * W) j a = (M *ᵥ v a) j := by simp [W, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, h2, h1, Matrix.one_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [this, Matrix.det_one, sub_self]

theorem exists_mulVec_sub_mem_of_isUnit_det_mod {m : ℕ} (I : Ideal A) (M : Matrix (Fin m) (Fin m) A) (h : ∃ u : A, u * M.det - 1 ∈ I)
    (t : Fin m → A) : ∃ v, ∀ j, (M *ᵥ v) j - t j ∈ I := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u • (M.adjugate *ᵥ t), fun j => ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have : (u • M.det • t) j - t j = (u * M.det - 1) * t j := by simp; ring
  rw [this]
  exact I.mul_mem_right _ hu

variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

noncomputable def valuesWithPlaceholders {σ ρ : Type} (nn : ρ → ℕ) (arg : ∀ l, Fin (nn l) → σ) (φ : ∀ l, MvPowerSeries (Fin (nn l)) κ)
    (π : A →+* F) (y : σ → F) : σ ⊕ ρ → F :=
  Sum.elim y fun l => ∑' d : Fin (nn l) →₀ ℕ, π (algebraMap κ A (φ l d)) * ∏ i, y (arg l i) ^ d i

theorem exists_isHenselFunction_solution (I : Ideal A) {σ ρ : Type} [Fintype σ] [Fintype ρ] (nn : ρ → ℕ) (arg : ∀ l, Fin (nn l) → σ)
    (φ : ∀ l, MvPowerSeries (Fin (nn l)) κ) (G : σ → MvPolynomial (σ ⊕ ρ) A) (y₀ : σ → A)
    (harg : ∀ l i, y₀ (arg l i) ∈ I)
    (hG : ∀ j, aeval (Sum.elim y₀ fun l => algebraMap κ A (φ l 0)) (G j) ∈ I)
    (hT : ∀ t : σ → A, ∃ v : σ → A, ∀ j, differentialAt (Sum.elim y₀ fun l => algebraMap κ A (φ l 0)) (G j)
      (Sum.elim v fun l => ∑ i, algebraMap κ A (φ l (Finsupp.single i 1)) * v (arg l i)) - t j ∈ I) :
    ∃ y : (A →+* F) → σ → F,
      (∀ P : MvPolynomial (σ ⊕ ρ) A, IsHenselFunction κ I fun π => eval₂ π (valuesWithPlaceholders nn arg φ π (y π)) P) ∧
      ∀ π, IsAdmissible I π → (∀ j, eval₂ π (valuesWithPlaceholders nn arg φ π (y π)) (G j) = 0) ∧ ∀ a, ‖y π a - π (y₀ a)‖ < 1 := by
  classical
  let em := Fintype.equivFin σ
  let er := Fintype.equivFin ρ
  let f : σ ⊕ ρ → Fin (Fintype.card σ) ⊕ Fin (Fintype.card ρ) := Sum.map em er
  have hR : (Sum.elim (y₀ ∘ em.symm) fun l => algebraMap κ A (φ (er.symm l) 0)) ∘ f =
      Sum.elim y₀ fun l => algebraMap κ A (φ l 0) := by
    funext x
    rcases x with x | l
    · simp [f]
    · exact congrArg (fun l' => algebraMap κ A (φ l' 0)) (er.symm_apply_apply l)
  let P : ImplicitPresentation κ I :=
    { m := Fintype.card σ
      r := Fintype.card ρ
      n := fun l => nn (er.symm l)
      arg := fun l i => em (arg (er.symm l) i)
      φ := fun l => φ (er.symm l)
      G := fun j => rename f (G (em.symm j))
      y₀ := y₀ ∘ em.symm
      harg := fun l i => by simpa using harg _ i
      hG := fun j => by rw [aeval_rename, hR]; exact hG _
      hJ := by
        refine exists_mul_det_sub_one_mem_of_surjective_mod I _ fun t => ?_
        obtain ⟨v, hv⟩ := hT (t ∘ em)
        refine ⟨v ∘ em.symm, fun j => ?_⟩
        rw [jacobian_mulVec_eq_differentialAt, differentialAt_rename, hR]
        have h2 : (Sum.elim (v ∘ em.symm) fun l => ∑ i, algebraMap κ A (φ (er.symm l) (Finsupp.single i 1)) *
            (v ∘ em.symm) (em (arg (er.symm l) i))) ∘ f =
            Sum.elim v fun l => ∑ i, algebraMap κ A (φ l (Finsupp.single i 1)) * v (arg l i) := by
          funext x
          rcases x with x | l
          · simp [f]
          · simp only [f, Function.comp_apply, Sum.map_inr, Sum.elim_inr, Equiv.symm_apply_apply]
            exact congrArg (fun l' => ∑ i, algebraMap κ A (φ l' (Finsupp.single i 1)) * v (arg l' i))
              (er.symm_apply_apply l)
        rw [h2]
        simpa using hv (em.symm j) }
  have hV : ∀ (π : A →+* F) (y : Fin P.m → F), (Sum.elim y (P.seriesValue π y)) ∘ f = valuesWithPlaceholders nn arg φ π (y ∘ em) := by
    intro π y
    funext x
    rcases x with x | l
    · rfl
    · exact congrArg (fun l' => ∑' d : Fin (nn l') →₀ ℕ, π (algebraMap κ A (φ l' d)) * ∏ i, y (em (arg l' i)) ^ d i)
        (er.symm_apply_apply l)
  have hS : ∀ π : A →+* F, IsAdmissible I π → ∃! y, P.IsSolutionAt π y := existsUniqueSolution_forall κ A F I P
  let sol : (A →+* F) → Fin P.m → F := fun π => if h : IsAdmissible I π then (hS π h).exists.choose else 0
  have hsol : ∀ π, IsAdmissible I π → P.IsSolutionAt π (sol π) := fun π h => by
    simp only [sol, h, dif_pos]
    exact (hS π h).exists.choose_spec
  refine ⟨fun π => sol π ∘ em, fun Q => ⟨_, P, rename f Q, by rw [sub_self]; exact I.zero_mem, fun π hπ y hy => ?_⟩,
    fun π hπ => ⟨fun j => ?_, fun a => ?_⟩⟩
  · rw [eval₂_rename, hV, (hS π hπ).unique hy (hsol π hπ)]
  · have := (hsol π hπ).1 (em j)
    rw [show P.G (em j) = rename f (G (em.symm (em j))) from rfl, eval₂_rename, hV, Equiv.symm_apply_apply] at this
    exact this
  · simpa [P] using (hsol π hπ).2 (em a)

end Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential
