import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValueApproximation
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ValuationResidueField

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_eval_eq_one_of_leadingCoeff [IsAlgClosed Ω] (l : IntermediateField k Ω) (u : Ω) (hu : w u = 1)
    (hfar : ∀ ρ, IsIntegral l ρ → ¬ w (u - ρ) < 1) (Gl : Polynomial l) (hle : ∀ j, w (Gl.coeff j : Ω) ≤ 1)
    (hlead1 : w (Gl.leadingCoeff : Ω) = 1) : w ((Gl.map (algebraMap l Ω)).eval u) = 1 := by
  classical
  set G : Polynomial Ω := Gl.map (algebraMap l Ω)
  have hcoef : ∀ j, G.coeff j = (Gl.coeff j : Ω) := fun j => by
    rw [Polynomial.coeff_map, IntermediateField.algebraMap_apply]
  have hGl0 : Gl ≠ 0 := fun h => by
    rw [h, Polynomial.leadingCoeff_zero] at hlead1; simp at hlead1
  have hG0 : G ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap l Ω).injective).2 hGl0
  have hup : w (G.eval u) ≤ 1 := by
    rw [Polynomial.eval_eq_sum_range]
    apply Valuation.map_sum_le
    intro j _
    rw [map_mul, map_pow, hu, one_pow, mul_one, hcoef]; exact hle j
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
    have hlead : w G.leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff_map, IntermediateField.algebraMap_apply]; exact hlead1
    rw [hlead, one_mul]
    apply Multiset.one_le_prod_of_one_le
    intro x hx
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hx
    exact not_lt.mp (hfar ρ (hint ρ hρ))
  exact le_antisymm hup hlow

theorem valuation_eval_eq_one_of_coeff_eq_one [IsAlgClosed Ω] (l : IntermediateField k Ω) (u : Ω) (hu : w u = 1)
    (hfar : ∀ ρ, IsIntegral l ρ → ¬ w (u - ρ) < 1) :
    ∀ (n : ℕ) (Gl : Polynomial l), Gl.natDegree ≤ n → (∀ j, w (Gl.coeff j : Ω) ≤ 1) →
      ∀ j1, w (Gl.coeff j1 : Ω) = 1 → w ((Gl.map (algebraMap l Ω)).eval u) = 1 := by
  intro n
  induction n with
  | zero =>
    intro Gl hn hle j1 hj1
    refine valuation_eval_eq_one_of_leadingCoeff l u hu hfar Gl hle ?_
    have hj : j1 = 0 := by
      by_contra h
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at hj1; simp at hj1
    rw [Polynomial.leadingCoeff, show Gl.natDegree = 0 by omega, ← hj]; exact hj1
  | succ n ih =>
    intro Gl hn hle j1 hj1
    by_cases hlead : w (Gl.leadingCoeff : Ω) = 1
    · exact valuation_eval_eq_one_of_leadingCoeff l u hu hfar Gl hle hlead
    have hlt : w (Gl.leadingCoeff : Ω) < 1 := lt_of_le_of_ne (hle _) hlead
    have hj1n : j1 ≠ Gl.natDegree := fun h => hlead (by rw [Polynomial.leadingCoeff, ← h]; exact hj1)
    have hE := ih Gl.eraseLead (by have := Polynomial.eraseLead_natDegree_le Gl; omega)
      (fun j => by
        by_cases hj : j = Gl.natDegree
        · rw [hj, Polynomial.eraseLead_coeff_natDegree]; simp
        · rw [Polynomial.eraseLead_coeff_of_ne _ hj]; exact hle j)
      j1 (by rw [Polynomial.eraseLead_coeff_of_ne _ hj1n]; exact hj1)
    rw [← Polynomial.eraseLead_add_C_mul_X_pow Gl, Polynomial.map_add, Polynomial.eval_add,
      Valuation.map_add_eq_of_lt_left, hE]
    rw [hE]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow, hu,
      one_pow, mul_one, IntermediateField.algebraMap_apply]
    exact hlt

theorem valuation_aeval_le_one {m : ℕ} (W : Fin m → Ω) (hW : ∀ i, w (W i) ≤ 1) (Q : MvPolynomial (Fin m) k)
    (hQ : ∀ d, w (algebraMap k Ω (Q.coeff d)) ≤ 1) : w (MvPolynomial.aeval W Q) ≤ 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Valuation.map_sum_le
  intro d _
  rw [map_mul, map_prod]
  exact mul_le_one' (hQ d) (Finset.prod_le_one₀ (fun _ _ => zero_le) fun i _ => by
    rw [map_pow]; exact pow_le_one' (hW i) _)

theorem residuesAlgebraicIndependent_cons [IsAlgClosed Ω] (l : IntermediateField k Ω) {m : ℕ} (u : Ω) (hu : w u = 1)
    (hfar : ∀ ρ, IsIntegral l ρ → ¬ w (u - ρ) < 1) (W : Fin m → Ω) (hWl : ∀ i, W i ∈ l)
    (hW : ResiduesAlgebraicIndependent k w W) : ResiduesAlgebraicIndependent k w (Fin.cons u W : Fin (m+1) → Ω) := by
  classical
  intro P hP1 ⟨d, hd⟩
  rw [aeval_cons_eq_eval_finSuccEquiv]
  set Pp := MvPolynomial.finSuccEquiv k m P
  have hPc : ∀ j e, (Pp.coeff j).coeff e = P.coeff (Finsupp.cons j e) := fun j e =>
    MvPolynomial.finSuccEquiv_coeff_coeff e P j
  have hW1 : ∀ i, w (W i) = 1 := fun i => by
    have := hW (MvPolynomial.X i) (fun d => by rw [MvPolynomial.coeff_X]; split_ifs <;> simp)
      ⟨Finsupp.single i 1, by rw [MvPolynomial.coeff_X]; simp⟩
    simpa using this
  let Wl : Fin m → l := fun i => ⟨W i, hWl i⟩
  set Gl : Polynomial l := Pp.map (MvPolynomial.aeval Wl).toRingHom
  have hcoefl : ∀ j, ((Gl.coeff j : l) : Ω) = MvPolynomial.aeval W (Pp.coeff j) := fun j => by
    rw [Polynomial.coeff_map]
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval Wl l.val) (Pp.coeff j)
  have hGeq : Pp.map (MvPolynomial.aeval W).toRingHom = Gl.map (algebraMap l Ω) := by
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_map, IntermediateField.algebraMap_apply, hcoefl]
    rfl
  rw [hGeq]
  refine valuation_eval_eq_one_of_coeff_eq_one l u hu hfar _ Gl le_rfl (fun j => ?_) (d 0) ?_
  · rw [hcoefl]
    exact valuation_aeval_le_one W (fun i => (hW1 i).le) _ (fun e => by rw [hPc]; exact hP1 _)
  · rw [hcoefl]
    refine hW _ (fun e => by rw [hPc]; exact hP1 _) ⟨Finsupp.tail d, ?_⟩
    rw [hPc, Finsupp.cons_tail]; exact hd

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ValuationResidueField
