import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ThetaProduct
open Set Polynomial Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace AdditivePolynomialFamily
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u v w

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G} {u : MvPolynomial (Fin N) L}

lemma isRkFinite_empty : (AlgebraicIndependent.matroid L κ).IsRkFinite (∅ : Set κ) :=
  (AlgebraicIndependent.matroid L κ).isRkFinite_of_finite finite_empty

lemma isAlgebraicallyGenericOver_empty_of_isGenericOver {J : Type*} [Fintype J] {S : Set κ}
    (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    {y : J → Fin N → κ} (hy : IsGenericOver L S (fun x : J × Fin N => y x.1 x.2)) (j : J) :
    IsAlgebraicallyGenericOver L ∅ (y j) := by
  have h1 := hy.comp fS (f := fun i : Fin N => (j, i)) fun a b hab => (Prod.ext_iff.1 hab).2
  exact isGenericOver_iff_isAlgebraicallyGenericOver.1 (isGenericOver_mono isRkFinite_empty fS (empty_subset _) h1)

lemma aeval_ne_zero_of_isAlgebraicallyGenericOver (H : IsEquivariantAdditiveFamily h u) {α : Fin N → κ} (hα : IsAlgebraicallyGenericOver L ∅ α) :
    MvPolynomial.aeval α u ≠ 0 := by
  have h1 := (isGenericOver_iff_isAlgebraicallyGenericOver.2 hα).algebraicIndependent isRkFinite_empty
  have h2 := h1.restrictScalars (algebraMap L (matroidClosureField L (∅ : Set κ))).injective
  exact fun h0 => H.u0 (h2 (by rw [h0, map_zero]))

lemma wordEval_eq_one_of_algebraicIndependent (H : IsEquivariantAdditiveFamily h u) {J : Type} [Fintype J] {m : ℕ} (ε : Fin m → ℤ) (a : Fin m → J)
    (y y' : J → Fin N → κ) (s : Fin m → κ)
    (hy : AlgebraicIndependent (matroidClosureField L (range s)) (fun x : J × Fin N => y x.1 x.2))
    (hU : ∀ j, MvPolynomial.aeval (y j) u ≠ 0) (hU' : ∀ j, MvPolynomial.aeval (y' j) u ≠ 0)
    (h1 : wordEval h ε (fun k => y (a k)) s = 1) : wordEval h ε (fun k => y' (a k)) s = 1 := by
  set K := matroidClosureField L (range s)
  let Ψ : MvPolynomial (J × Fin N) K →+* κ :=
    (MvPolynomial.aeval fun x : J × Fin N => y x.1 x.2).toRingHom
  let Ψ' : MvPolynomial (J × Fin N) K →+* κ :=
    (MvPolynomial.aeval fun x : J × Fin N => y' x.1 x.2).toRingHom
  let ι₀ : L →+* MvPolynomial (J × Fin N) K := (algebraMap K _).comp (algebraMap L K)
  have hs : ∀ k, s k ∈ K := fun k => mem_matroidClosureField_iff.2 (subset_closure_of_subset rfl subset_rfl ⟨k, rfl⟩)
  let x : (Fin m × Fin N) ⊕ Fin m → MvPolynomial (J × Fin N) K :=
    Sum.elim (fun q => MvPolynomial.X (a q.1, q.2)) (fun k => MvPolynomial.C ⟨s k, hs k⟩)
  refine H.spec m ε _ _ s s (fun k => hU (a k)) (fun k => hU' (a k)) (fun f hf => ?_) h1
  have e1 : affinePoint (fun k => y (a k)) s = fun i => Ψ (x i) := by
    funext i; rcases i with ⟨k, i⟩ | k <;> simp [affinePoint, x, Ψ]
  have e2 : affinePoint (fun k => y' (a k)) s = fun i => Ψ' (x i) := by
    funext i; rcases i with ⟨k, i⟩ | k <;> simp [affinePoint, x, Ψ']
  rw [e1] at hf
  rw [e2]
  exact aeval_eq_zero_of_injective_specialization Ψ Ψ' ι₀ hy (fun c => (IsScalarTower.algebraMap_apply L K κ c).symm ▸ by simp [Ψ, ι₀])
    (fun c => (IsScalarTower.algebraMap_apply L K κ c).symm ▸ by simp [Ψ', ι₀]) x f hf

lemma isAdditive_of_aeval_ne_zero (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : IsEquivariantAdditiveFamily h u)
    {α : Fin N → κ} (hα : MvPolynomial.aeval α u ≠ 0) : IsAdditive (h α) := by
  intro s t
  let v : Fin 3 → κ := ![s, t, s + t]
  have fS : (AlgebraicIndependent.matroid L κ).IsRkFinite (range v) := isRkFinite_range_of_finite v
  obtain ⟨y, hy⟩ := exists_isGenericOver hinf fS (Fin 1 × Fin N)
  let yy : Fin 1 → Fin N → κ := fun j i => y (j, i)
  have hg : IsAlgebraicallyGenericOver L ∅ (yy 0) := isAlgebraicallyGenericOver_empty_of_isGenericOver fS (y := yy) hy 0
  have h1 : wordEval h ![1, 1, -1] (fun k => yy ((fun _ => (0 : Fin 1)) k)) v = 1 := by
    have := (H.gen _ hg).1 s t
    simp [wordEval, List.ofFn_succ, v, this]
  have := wordEval_eq_one_of_algebraicIndependent H ![1, 1, -1] (fun _ => (0 : Fin 1)) yy (fun _ => α) v (hy.algebraicIndependent fS)
    (fun j => by rw [Subsingleton.elim j 0]; exact aeval_ne_zero_of_isAlgebraicallyGenericOver H hg) (fun _ => hα) h1
  simp [wordEval, List.ofFn_succ, v] at this
  rw [← mul_assoc] at this
  exact (mul_inv_eq_one.1 this).symm

lemma commute_of_aeval_ne_zero (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : IsEquivariantAdditiveFamily h u)
    {α β : Fin N → κ}
    (hα : MvPolynomial.aeval α u ≠ 0) (hβ : MvPolynomial.aeval β u ≠ 0) (s t : κ) :
    Commute (h α s) (h β t) := by
  let v : Fin 4 → κ := ![s, t, s, t]
  have fS : (AlgebraicIndependent.matroid L κ).IsRkFinite (range v) := isRkFinite_range_of_finite v
  obtain ⟨y, hy⟩ := exists_isGenericOver hinf fS (Fin 2 × Fin N)
  let yy : Fin 2 → Fin N → κ := fun j i => y (j, i)
  have hg : ∀ j, IsAlgebraicallyGenericOver L ∅ (yy j) := isAlgebraicallyGenericOver_empty_of_isGenericOver fS (y := yy) hy
  have c := (H.gen _ (hg 0)).2.2 (yy 1) s t (hg 1)
  have key : h (yy 0) s * h (yy 1) t * (h (yy 0) s)⁻¹ * (h (yy 1) t)⁻¹ = 1 := by
    rw [c.eq]; group
  have h1 : wordEval h ![1, 1, -1, -1] (fun k => yy (![0, 1, 0, 1] k)) v = 1 := by
    simpa [wordEval, List.ofFn_succ, v, mul_assoc] using key
  have := wordEval_eq_one_of_algebraicIndependent H ![1, 1, -1, -1] ![0, 1, 0, 1] yy ![α, β] v (hy.algebraicIndependent fS)
    (fun j => aeval_ne_zero_of_isAlgebraicallyGenericOver H (hg j)) (fun j => by fin_cases j <;> simpa) h1
  simp only [wordEval, List.ofFn_succ, v] at this
  simp at this
  rw [← mul_assoc, ← mul_assoc, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
  exact this

end AdditivePolynomialFamily
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
