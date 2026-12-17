import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ResidueApproximation
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ValuationResidueField

theorem ne_zero_and_pow_sub_eq_div_of_mul_pow_eq {a b c : ℝ≥0} {i j : ℕ} (hij : i < j) (hc : c ≠ 0) (ha : a ≠ 0)
    (h : a * c ^ i = b * c ^ j) : b ≠ 0 ∧ c ^ (j - i) = a / b := by
  have hj : c ^ j = c ^ i * c ^ (j - i) := by rw [← pow_add]; congr 1; omega
  have h' : a * c ^ i = (b * c ^ (j - i)) * c ^ i := by rw [h, hj]; ring
  have h2 := mul_right_cancel₀ (pow_ne_zero _ hc) h'
  have hb : b ≠ 0 := fun hb => ha (by rw [h2, hb, zero_mul])
  exact ⟨hb, (eq_div_iff hb).mpr (by rw [h2]; ring)⟩

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_pow_valuation_eq_of_pow_eq_div (l : IntermediateField k Ω) (c x y : Ω) (hx : x ∈ l) (hy : y ∈ l) {n : ℕ}
    (hn : 0 < n) (hxw : w x ≠ 0) (hyw : w y ≠ 0) (h : w c ^ n = w x / w y) :
    ∃ n : ℕ, 0 < n ∧ ∃ e ∈ l, e ≠ 0 ∧ w c ^ n = w e := by
  refine ⟨n, hn, x / y, div_mem hx hy, ?_, by rw [map_div₀]; exact h⟩
  have hx0 : x ≠ 0 := fun h0 => hxw (by rw [h0, map_zero])
  have hy0 : y ≠ 0 := fun h0 => hyw (by rw [h0, map_zero])
  exact div_ne_zero hx0 hy0

theorem exists_pow_valuation_eq_of_isIntegral (l : IntermediateField k Ω) (c : Ω) (hc : IsIntegral l c) (hc0 : c ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ e ∈ l, e ≠ 0 ∧ w c ^ n = w e := by
  classical
  set q := minpoly l c
  have hmon : q.Monic := minpoly.monic hc
  have hq0 : Polynomial.aeval c q = 0 := minpoly.aeval l c
  set d := q.natDegree
  let t : ℕ → Ω := fun j => (q.coeff j : Ω) * c ^ j
  have hsum : ∑ j ∈ Finset.range (d+1), t j = 0 := by
    rw [← hq0, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [t, Algebra.smul_def, IntermediateField.algebraMap_apply]
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image (Finset.range (d+1)) (fun j => w (t j))
    ⟨d, Finset.self_mem_range_succ d⟩
  have htd : w (t d) ≠ 0 := by
    have hd1 : q.coeff d = 1 := hmon.coeff_natDegree
    simp only [t, hd1]; simp [hc0]
  have ht0 : w (t j0) ≠ 0 := by
    intro h
    have := hmax d (Finset.self_mem_range_succ d)
    rw [h] at this
    exact htd (le_antisymm this (by positivity))
  obtain ⟨j1, hj1, hne, hge⟩ : ∃ j1 ∈ Finset.range (d+1), j1 ≠ j0 ∧ w (t j0) ≤ w (t j1) := by
    by_contra hcon
    push Not at hcon
    have := Valuation.map_sum_eq_of_lt w hj0 (fun i hi => by
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      exact hcon i hi.1 hi.2)
    rw [hsum, map_zero] at this
    exact ht0 this.symm
  have heq : w (t j0) = w (t j1) := le_antisymm hge (hmax j1 hj1)
  have ht1 : w (t j1) ≠ 0 := heq ▸ ht0
  simp only [t, map_mul, map_pow] at heq ht0 ht1
  have hcw : w c ≠ 0 := by simpa using hc0
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨hb, hp⟩ := ne_zero_and_pow_sub_eq_div_of_mul_pow_eq h hcw (left_ne_zero_of_mul ht1) heq.symm
    exact exists_pow_valuation_eq_of_pow_eq_div l c _ _ (q.coeff j1).2 (q.coeff j0).2 (by omega) (left_ne_zero_of_mul ht1) hb hp
  · obtain ⟨hb, hp⟩ := ne_zero_and_pow_sub_eq_div_of_mul_pow_eq h hcw (left_ne_zero_of_mul ht0) heq
    exact exists_pow_valuation_eq_of_pow_eq_div l c _ _ (q.coeff j0).2 (q.coeff j1).2 (by omega) (left_ne_zero_of_mul ht0) hb hp

theorem exists_mem_valuesMulIndependent_of_sub_lt (l : IntermediateField k Ω) {m : ℕ} (x : Fin m → Ω) (hx : ValuesMulIndependent k w x)
    (happ : ∀ i, ∃ c, IsIntegral l c ∧ w (x i - c) < w (x i)) :
    ∃ e : Fin m → Ω, (∀ i, e i ∈ l) ∧ ValuesMulIndependent k w e := by
  choose c hci hc using happ
  have hcx : ∀ i, w (c i) = w (x i) := fun i => by
    apply Valuation.map_eq_of_sub_lt; rw [Valuation.map_sub_swap]; exact hc i
  have hc0 : ∀ i, c i ≠ 0 := fun i h => by
    have := hcx i; rw [h, map_zero] at this
    exact hx.1 i ((Valuation.zero_iff w).mp this.symm)
  choose n hn e hel he0 hpow using fun i => exists_pow_valuation_eq_of_isIntegral (w := w) l (c i) (hci i) (hc0 i)
  refine ⟨e, hel, he0, fun a γ hγ ha => ?_⟩
  have h2 : ∏ i, w (x i) ^ ((n i : ℤ) * a i) = (w.comap (algebraMap k Ω)) γ := by
    rw [← ha]; refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hpow i, hcx i, zpow_mul, zpow_natCast]
  have h3 := hx.2 (fun i => (n i : ℤ) * a i) γ hγ h2
  funext i
  have := congrFun h3 i
  simp only [Pi.zero_apply] at this ⊢
  rcases mul_eq_zero.mp this with h | h
  · have := hn i; omega
  · exact h

theorem exists_isIntegral_pow_eq [IsAlgClosed Ω] (l : IntermediateField k Ω) (e : Ω) (he : e ∈ l) {n : ℕ}
    (hn : 0 < n) : ∃ c, IsIntegral l c ∧ c ^ n = e := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq e hn
  refine ⟨c, ⟨Polynomial.X ^ n - Polynomial.C ⟨e, he⟩, Polynomial.monic_X_pow_sub_C _ hn.ne', ?_⟩, hc⟩
  simp [hc]

theorem aeval_cons_eq_eval_finSuccEquiv {m : ℕ} (u : Ω) (W : Fin m → Ω) (P : MvPolynomial (Fin (m+1)) k) :
    MvPolynomial.aeval (Fin.cons u W : Fin (m+1) → Ω) P =
      Polynomial.eval u ((MvPolynomial.finSuccEquiv k m P).map (MvPolynomial.aeval W).toRingHom) := by
  have h : (MvPolynomial.aeval (Fin.cons u W : Fin (m+1) → Ω)) =
      ((Polynomial.aeval u).restrictScalars k).comp
        ((Polynomial.mapAlgHom (MvPolynomial.aeval W)).comp
          (MvPolynomial.finSuccEquiv k m).toAlgHom) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]
  rw [h]
  simp [Polynomial.mapAlgHom]

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ValuationResidueField
