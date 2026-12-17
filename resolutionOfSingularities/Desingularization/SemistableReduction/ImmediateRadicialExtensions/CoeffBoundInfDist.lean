import Desingularization.SemistableReduction.ImmediateRadicialExtensions.BasisMonomialIndependence
import Desingularization.SemistableReduction.AbhyankarInequality.PowerApproximationEstimates
import Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.AlmostOrthogonalPBasis

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

lemma multiset_prod_coeff_mul_pow_le (z : Ω) : ∀ s : Multiset Ω, ∀ j,
    w ((s.map fun r => X - C r).prod.coeff j) * w z ^ j ≤ (s.map fun r => max (w z) (w r)).prod := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro j
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  | cons a s ih =>
    intro j
    simp only [Multiset.map_cons, Multiset.prod_cons]
    set Q := (s.map fun r => X - C r).prod
    set M := (s.map fun r => max (w z) (w r)).prod
    have e : (X - C a) * Q = X * Q - C a * Q := by ring
    rw [e, coeff_sub, coeff_C_mul]
    have h2 : w (a * Q.coeff j) * w z ^ j ≤ max (w z) (w a) * M := by
      rw [map_mul, mul_assoc]
      exact mul_le_mul' (le_max_right _ _) (ih j)
    have h1 : w ((X * Q).coeff j) * w z ^ j ≤ max (w z) (w a) * M := by
      rcases j with _ | j
      · simp
      · rw [coeff_X_mul, pow_succ, mul_comm (w z ^ j) (w z), ← mul_assoc, mul_comm _ (w z),
          mul_assoc]
        exact mul_le_mul' (le_max_left _ _) (ih j)
    calc w ((X * Q).coeff j - a * Q.coeff j) * w z ^ j
        ≤ max (w ((X * Q).coeff j)) (w (a * Q.coeff j)) * w z ^ j := by
          gcongr; exact Valuation.map_sub _ _ _
      _ ≤ max (w z) (w a) * M := by
          rw [max_mul_of_nonneg _ _ zero_le]; exact max_le h1 h2

variable {k : Type u} [Field k] [Algebra k Ω] [IsAlgClosed Ω] {p : ℕ}

lemma max_le_mul_of_infDist_le (E : IntermediateField k Ω) (z r : Ω) (c' : ℝ≥0) (hc : 1 ≤ c')
    (hρ : w z ≤ c' * LocalMonomialization.infDist w z E) (hd : LocalMonomialization.infDist w z E ≤ w (z - r)) :
    max (w z) (w r) ≤ c' * w (z - r) := by
  rcases le_or_gt (w r) (w z) with h | h
  · rw [max_eq_left h]; exact hρ.trans (by gcongr)
  · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right _ h]
    exact le_mul_of_one_le_left zero_le hc

lemma valuation_coeff_mul_pow_le_aeval (h4 : LocalMonomialization.PthRootInfDistLe k Ω w p) (E : IntermediateField k Ω) (z : Ω) (hzp : z ^ p ∈ E)
    (hz : z ∉ E) (c' : ℝ≥0) (hc : 1 ≤ c') (hρ : w z ≤ c' * LocalMonomialization.infDist w z E) (G : Polynomial E)
    (hG : G.natDegree < p) (j : ℕ) :
    w (G.coeff j : Ω) * w z ^ j ≤ c' ^ (p - 1) * w (aeval z G) := by
  classical
  by_cases G0 : G = 0
  · simp [G0]
  set P := G.map (algebraMap E Ω) with hPdef
  have hP0 : P ≠ 0 := Polynomial.map_ne_zero G0
  have hPdeg : P.natDegree = G.natDegree := natDegree_map _
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  set Q := (P.roots.map fun r => X - C r).prod
  have hroot : ∀ r ∈ P.roots, max (w z) (w r) ≤ c' * w (z - r) := by
    intro r hr
    have hr' : P.eval r = 0 := (mem_roots hP0).mp hr
    obtain ⟨hint, hdeg⟩ := Desingularization.SemistableReduction.ImmediateExtensions.RootDiscs.isIntegral_and_natDegree_minpoly_le E P hP0
      (fun i => by rw [hPdef, coeff_map]; exact SetLike.coe_mem _) r hr'
    have hd := (h4 E z r hzp hz hint (by omega)).1
    exact max_le_mul_of_infDist_le w E z r c' hc hρ hd
  have hcoef : (G.coeff j : Ω) = P.leadingCoeff * Q.coeff j := by
    have : P.coeff j = G.coeff j := by rw [hPdef, coeff_map]; rfl
    rw [← this]; conv_lhs => rw [← hfac]
    rw [coeff_C_mul]
  have heval : aeval z G = P.leadingCoeff * (P.roots.map fun r => z - r).prod := by
    have : aeval z G = P.eval z := by rw [hPdef, eval_map_algebraMap]
    rw [this]; conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 2; apply Multiset.map_congr rfl; intro r _; simp
  have hQ := multiset_prod_coeff_mul_pow_le w z P.roots j
  have h2 : (P.roots.map fun r => max (w z) (w r)).prod ≤
      (P.roots.map fun r => c' * w (z - r)).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le) hroot
  have h3 : (P.roots.map fun r => c' * w (z - r)).prod =
      c' ^ Multiset.card P.roots * w (P.roots.map fun r => z - r).prod := by
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, map_multiset_prod,
      Multiset.map_map]
    rfl
  have h4' : c' ^ Multiset.card P.roots ≤ c' ^ (p - 1) :=
    pow_le_pow_right₀ hc (by omega)
  rw [hcoef, heval, map_mul, map_mul, mul_assoc]
  calc w P.leadingCoeff * (w (Q.coeff j) * w z ^ j)
      ≤ w P.leadingCoeff * (c' ^ Multiset.card P.roots * w (P.roots.map fun r => z - r).prod) := by
        exact mul_le_mul' le_rfl (hQ.trans (h2.trans h3.le))
    _ ≤ w P.leadingCoeff * (c' ^ (p - 1) * w (P.roots.map fun r => z - r).prod) := by gcongr
    _ = _ := by ring

end Desingularization.SemistableReduction.AlgClosedValuedFields.AlmostOrthogonalPBasis
