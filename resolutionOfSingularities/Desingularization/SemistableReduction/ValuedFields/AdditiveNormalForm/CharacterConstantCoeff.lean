import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.CharacterGenerator
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TriangularFiltration

variable {κ : Type u} [Field κ] {m n : ℕ}

theorem C_eq : (Polynomial.C.comp (algebraMap κ (SeparableClosure κ)) : κ →+* Polynomial (SeparableClosure κ)) =
    algebraMap κ (Polynomial (SeparableClosure κ)) := by
  rfl

theorem coeff_zero_map (T : Tower κ m n) (x0 : Fin n → Polynomial (SeparableClosure κ))
    (hx : ∀ i, (x0 i).coeff 0 = 0) : (T.S.map (aeval x0)).map (fun f => f.coeff 0) = 1 := by
  let ev0 : Polynomial (SeparableClosure κ) →ₐ[κ] SeparableClosure κ :=
    (Polynomial.aeval (0 : SeparableClosure κ)).restrictScalars κ
  have hev : ∀ f, ev0 f = f.coeff 0 := fun f => by
    simp only [ev0, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval,
      Polynomial.coeff_zero_eq_eval_zero]
  have e1 : (T.S.map (aeval x0)).map (fun f => f.coeff 0) =
      T.S.map (aeval (fun i => ev0 (x0 i))) := by
    ext a l
    simp only [Matrix.map_apply]
    rw [← hev, comp_aeval_apply]
  have e2 : (fun i => ev0 (x0 i)) = 0 := by
    funext i
    rw [hev, hx]
    rfl
  rw [e1, e2, sequence_zero]

theorem eq_of_isWound {mo : MonomialOrder (Fin m)} {r : ℕ} {G : Fin r → MvPolynomial (Fin m) κ}
    {π : Fin r → Fin m →₀ ℕ} (h : EchelonForm mo G π) {J : Set (MvPolynomial (Fin m) κ)}
    (hs : Submodule.span κ (Set.range G) = Submodule.span κ J) (T : Tower κ m n) (hn : 0 < n)
    (hWd : IsWound J) : ∃ s, weight G π (MvPolynomial (Fin n) κ) T.S s ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  let i0 : Fin n := ⟨0, hn⟩
  let x0 : Fin n → Polynomial (SeparableClosure κ) := fun i => if i = i0 then Polynomial.X else 0
  have hstab : Stabilizer (Polynomial.C.comp (algebraMap κ (SeparableClosure κ))) J
      (T.S.map (aeval x0)) := by
    rw [C_eq]
    refine (mem_stabilizer_iff h hs (sequence_isUnit T x0)).2 fun s => ?_
    rw [apply_natCast, hall s, map_zero]
  have h1 := coeff_zero_map T x0 fun i => by
    simp only [x0]
    split_ifs <;> simp
  have hγ := hWd _ hstab h1
  have hX : aeval (entry (T.S.map (aeval x0))) (T.ξ i0) = Polynomial.X := by
    rw [eval_sequence, T.retr, aeval_X]
    simp [x0]
  rw [hγ, ← sequence_zero T (Polynomial (SeparableClosure κ)), eval_sequence, T.retr, aeval_X] at hX
  exact Polynomial.X_ne_zero hX.symm

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TriangularFiltration
