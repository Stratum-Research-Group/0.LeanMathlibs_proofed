import Foliation.AllRanks.Global.InvariantIdeals.BaseChangeOfFoliationCoefficients

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Polynomial
open Statement.RationalCharts

section DP

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

lemma der_aeval (K' : IntermediateField k E) (θ : Derivation k E E) (x : E) (p : K'[X]) :
    θ (aeval x p) = (p.sum fun n a => θ (a : E) * x ^ n) + aeval x (derivative p) * θ x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [_root_.map_add, _root_.map_add, hp, hq, derivative_add, _root_.map_add,
      Polynomial.sum_add_index _ _ _ (fun n => by simp) (fun n a b => by
        rw [IntermediateField.coe_add, _root_.map_add, add_mul])]
    ring
  | monomial n a =>
    rw [Polynomial.sum_monomial_index _ _ (by simp), aeval_monomial, derivative_monomial, aeval_monomial]
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, IntermediateField.algebraMap_apply, _root_.map_mul, _root_.map_natCast]
    ring

lemma aeval_mem_of_le (K' K'' : IntermediateField k E) (h' : K' ≤ K'') (q : K'[X]) {x : E} (hx : x ∈ K'') :
    aeval x q ∈ K'' := by
  rw [aeval_eq_sum_range]
  refine K''.sum_mem (fun n _ => ?_)
  rw [Algebra.smul_def]
  exact K''.mul_mem (h' (q.coeff n).2) (pow_mem hx n)

lemma isIntegral_of_le (K K' : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (hKK' : K ≤ K') (x : E) :
    IsIntegral K' x := by
  obtain ⟨p, hp0, hpx⟩ := hK.isAlgebraic x
  let φ : K →+* K' := (IntermediateField.inclusion hKK').toRingHom
  have hφ : Function.Injective φ := (IntermediateField.inclusion hKK').injective
  refine IsAlgebraic.isIntegral ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).2 hp0, ?_⟩
  have hc : (algebraMap K' E).comp φ = algebraMap K E := RingHom.ext (fun a => rfl)
  rw [aeval_def, eval₂_map, hc]
  rw [aeval_def] at hpx
  exact hpx

theorem derivationsPreserving_mono [CharZero k] (K K' K'' : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (hKK' : K ≤ K') (h' : K' ≤ K'') (θ : Derivation k E E) (hθ : θ ∈ derivationsPreserving K') : θ ∈ derivationsPreserving K'' := by
  haveI : CharZero E := charZero_of_charZero_base k E
  haveI : CharZero K' := ⟨fun a b h => by
    have := congrArg (fun z : K' => (z : E)) h
    simpa using this⟩
  intro x hx
  have hint := isIntegral_of_le K K' hK hKK' x
  set p := minpoly K' x with hp
  have hsep : p.Separable := (minpoly.irreducible hint).separable
  have hd : aeval x (derivative p) ≠ 0 := hsep.aeval_derivative_ne_zero (minpoly.aeval K' x)
  have h0 := der_aeval K' θ x p
  rw [minpoly.aeval K' x, _root_.map_zero] at h0
  have hS : (p.sum fun n a => θ (a : E) * x ^ n) ∈ K'' := by
    rw [Polynomial.sum_def]
    exact K''.sum_mem (fun n _ => K''.mul_mem (h' (hθ _ (p.coeff n).2)) (pow_mem hx n))
  have hD : aeval x (derivative p) ∈ K'' := aeval_mem_of_le K' K'' h' _ hx
  have : θ x = -(p.sum fun n a => θ (a : E) * x ^ n) / aeval x (derivative p) := by
    rw [eq_div_iff hd]
    linear_combination -h0
  rw [this]
  exact K''.div_mem (K''.neg_mem hS) hD

end DP

theorem lmu_inter_baseChange_subset (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E]
    [IsAlgClosed E] (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (K' K'' : IntermediateField k E) (h' : K' ≤ K'') (μ : AddValuation K' (WithTop ℤ))
    (μ'' : AddValuation K'' (WithTop ℤ)) (hdiv : Statement.CompleteModels.IsDivisorial k μ)
    (hdiv'' : Statement.CompleteModels.IsDivisorial k μ'')
    (hext : ∃ e : ℕ, 0 < e ∧ ∀ x : K', μ'' (IntermediateField.inclusion h' x) = e • μ x) :
    foliationValuationLattice K F K'' μ'' ∩ derivationsPreserving K' ⊆ foliationValuationLattice K F K' μ := by
  obtain ⟨e, he, hμ⟩ := hext
  rintro θ ⟨⟨hF, hL''⟩, hP'⟩
  refine ⟨hF, (mem_valuationLogDerivations_iff_dlog k E K' μ hdiv θ hP').2 ?_⟩
  intro f hf hf0
  obtain ⟨_, hv''⟩ := (mem_valuationLogDerivations_iff_dlog k E K'' μ'' hdiv'' θ hL''.1).1 hL'' f (h' hf) hf0
  have hmem : θ f / f ∈ K' := K'.div_mem (hP' f hf) hf
  refine ⟨hmem, ?_⟩
  have hv := hμ ⟨θ f / f, hmem⟩
  have heq : IntermediateField.inclusion h' (⟨θ f / f, hmem⟩ : K') = ⟨θ f / f, h' hmem⟩ := rfl
  rw [heq] at hv
  rw [hv] at hv''
  cases hc : μ ⟨θ f / f, hmem⟩ with
  | top => exact le_top
  | coe a =>
    rw [hc] at hv''
    have : (0 : WithTop ℤ) ≤ (((e : ℤ) * a : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_nsmul] at hv''
      simpa [nsmul_eq_mul] using hv''
    have ha : (0 : ℤ) ≤ (e : ℤ) * a := by exact_mod_cast this
    have : (0 : ℤ) ≤ a := by
      rcases le_or_gt 0 a with h | h
      · exact h
      · exfalso
        have : (e : ℤ) * a < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast he) h
        omega
    exact_mod_cast this

end Foliation.AllRanks.Global.InvariantIdeals
