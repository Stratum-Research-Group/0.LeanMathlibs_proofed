import Desingularization.SemistableReduction.AbhyankarInequality.ValueGroupIndependence
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem algebraicIndependentResidues_finCons [IsAlgClosed Ω] (l : IntermediateField k Ω) {m : ℕ} (u : Ω) (hu : w u = 1)
    (hfar : ∀ ρ, IsIntegral l ρ → ¬ w (u - ρ) < 1) (W : Fin m → Ω) (hWl : ∀ i, W i ∈ l)
    (hW : Desingularization.AlgebraicIndependentResidues k w W) : Desingularization.AlgebraicIndependentResidues k w (Fin.cons u W : Fin (m+1) → Ω) := by
  classical
  intro P hP
  rw [aeval_finCons_eq_eval_finSuccEquiv]
  set Pp := MvPolynomial.finSuccEquiv k m P
  have hPp : Pp ≠ 0 := fun h =>
    hP ((MvPolynomial.finSuccEquiv k m).injective (h.trans (map_zero _).symm))
  let Wl : Fin m → l := fun i => ⟨W i, hWl i⟩
  set Gl : Polynomial l := Pp.map (MvPolynomial.aeval Wl).toRingHom
  have hcoefl : ∀ j, ((Gl.coeff j : l) : Ω) = MvPolynomial.aeval W (Pp.coeff j) := fun j => by
    rw [Polynomial.coeff_map]
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval Wl l.val) (Pp.coeff j)
  set G : Polynomial Ω := Gl.map (algebraMap l Ω)
  have hGeq : Pp.map (MvPolynomial.aeval W).toRingHom = G := by
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_map, IntermediateField.algebraMap_apply, hcoefl]
    rfl
  rw [hGeq]
  have hcoef : ∀ j, G.coeff j = MvPolynomial.aeval W (Pp.coeff j) := fun j => by
    rw [Polynomial.coeff_map, IntermediateField.algebraMap_apply, hcoefl]
  have hcw : ∀ j, G.coeff j ≠ 0 → w (G.coeff j) = 1 := fun j hj => by
    rw [hcoef] at hj ⊢
    exact hW _ (fun h => hj (by rw [h, map_zero]))
  have hcle : ∀ j, w (G.coeff j) ≤ 1 := fun j => by
    by_cases hj : G.coeff j = 0
    · rw [hj, map_zero]; exact zero_le_one
    · exact (hcw j hj).le
  have hG0 : G ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, Pp.coeff j ≠ 0 := by
      by_contra h; push Not at h; exact hPp (Polynomial.ext (by simpa using h))
    intro hG
    have := hW _ hj
    rw [← hcoef, hG, Polynomial.coeff_zero, map_zero] at this
    exact zero_ne_one this
  have hGl0 : Gl ≠ 0 := fun h => hG0 (by simp [G, h])
  have hup : w (G.eval u) ≤ 1 := by
    rw [Polynomial.eval_eq_sum_range]
    apply Valuation.map_sum_le
    intro j _
    rw [map_mul, map_pow, hu, one_pow, mul_one]; exact hcle j
  have hint : ∀ ρ ∈ G.roots, IsIntegral l ρ := fun ρ hρ => by
    have hr : G.eval ρ = 0 := (Polynomial.mem_roots hG0).mp hρ
    refine IsAlgebraic.isIntegral ⟨Gl, hGl0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hr
  have hlow : 1 ≤ w (G.eval u) := by
    have hroots : Multiset.card G.roots = G.natDegree := IsAlgClosed.card_roots_eq_natDegree
    have hspl := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
    have hev : G.eval u = G.leadingCoeff * (G.roots.map (fun ρ => u - ρ)).prod := by
      conv_lhs => rw [← hspl]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 2; exact Multiset.map_congr rfl (fun ρ _ => by simp)
    rw [hev, map_mul, map_multiset_prod, Multiset.map_map]
    have hlead : w G.leadingCoeff = 1 := hcw _ (Polynomial.leadingCoeff_ne_zero.mpr hG0)
    rw [hlead, one_mul]
    apply Multiset.one_le_prod_of_one_le
    intro x hx
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hx
    exact not_lt.mp (hfar ρ (hint ρ hρ))
  exact le_antisymm hup hlow

end Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks
