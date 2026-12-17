import Desingularization.LogResolution.HahnFieldEmbeddings.MonomialBasisChange
open Set MvPolynomial IntermediateField
open scoped NNReal
namespace Desingularization.LogResolution.AdditiveWords.MonomialChartExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation
universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace UnitMonomialExponent
variable {r₀ jT : ℕ} {x : Fin r₀ → Ω} {T : Fin jT → Ω} (D : MonomialBasisChange x T)

noncomputable def unitMonomialExponent (m : Fin D.c' →₀ ℕ) : Fin r₀ ⊕ Fin jT → ℤ := ∑ l, (m l : ℤ) • D.b (Sum.inr l)

variable (hu : ∀ o, Sum.elim x T o ≠ 0)
include hu

theorem prod_unitMonomial_pow_eq_laurentMonomial (m : Fin D.c' →₀ ℕ) : ∏ l, D.unitMonomial l ^ m l = laurentMonomial (Sum.elim x T) (unitMonomialExponent D m) := by
  rw [unitMonomialExponent, laurentMonomial_sum hu]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [laurentMonomial_zsmul, zpow_natCast]
  rfl

theorem laurentMonomial_unitMonomialExponent_eq_mul (m : Fin D.c' →₀ ℕ) : laurentMonomial (Sum.elim x T) (unitMonomialExponent D m) =
    laurentMonomial x (fun j => unitMonomialExponent D m (Sum.inl j)) * laurentMonomial T (fun i => unitMonomialExponent D m (Sum.inr i)) := by
  rw [laurentMonomial_sum_eq_prod_mul_prod]; rfl

theorem norm_laurentMonomial_unitMonomialExponent (m : Fin D.c' →₀ ℕ) : ‖laurentMonomial (Sum.elim x T) (unitMonomialExponent D m)‖ = 1 := by
  rw [← prod_unitMonomial_pow_eq_laurentMonomial D hu, norm_prod]
  exact Finset.prod_eq_one fun l _ => by rw [norm_pow, D.norm_unitMonomial hu l, one_pow]

theorem unitMonomialExponent_injective (hVx : Desingularization.MultiplicativelyIndependentValues (normValuation (Ω)) x) {m m' : Fin D.c' →₀ ℕ}
    (h : (fun i => unitMonomialExponent D m (Sum.inr i)) = (fun i => unitMonomialExponent D m' (Sum.inr i))) : m = m' := by
  have hx : ∀ i, x i ≠ 0 := fun i => hu (Sum.inl i)
  have hT : ∀ i, T i ≠ 0 := fun i => hu (Sum.inr i)
  have e1 := norm_laurentMonomial_unitMonomialExponent D hu m
  have e2 := norm_laurentMonomial_unitMonomialExponent D hu m'
  rw [laurentMonomial_unitMonomialExponent_eq_mul D hu, norm_mul] at e1 e2
  rw [h] at e1
  have hTn : ‖laurentMonomial T (fun i => unitMonomialExponent D m' (Sum.inr i))‖ ≠ 0 := norm_ne_zero_iff.2 (laurentMonomial_ne_zero hT _)
  have h1 : ‖laurentMonomial x (fun j => unitMonomialExponent D m (Sum.inl j))‖ = ‖laurentMonomial x (fun j => unitMonomialExponent D m' (Sum.inl j))‖ :=
    mul_right_cancel₀ hTn (e1.trans e2.symm)
  set a := (fun j => unitMonomialExponent D m (Sum.inl j)) - (fun j => unitMonomialExponent D m' (Sum.inl j)) with ha
  have hm : laurentMonomial x a = laurentMonomial x (fun j => unitMonomialExponent D m (Sum.inl j)) * (laurentMonomial x (fun j => unitMonomialExponent D m' (Sum.inl j)))⁻¹ := by
    rw [ha, sub_eq_add_neg, laurentMonomial_add hx, laurentMonomial_neg]
  have hn : ‖laurentMonomial x a‖ = 1 := by
    rw [hm, norm_mul, norm_inv, h1]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.2 (laurentMonomial_ne_zero hx _))
  have hw : ∏ i, normValuation (Ω) (x i) ^ a i = 1 := by
    have : normValuation (Ω) (laurentMonomial x a) = 1 := NNReal.eq (by rw [normValuation_apply, coe_nnnorm, NNReal.coe_one]; exact hn)
    rw [← this, laurentMonomial, map_prod]
    exact Finset.prod_congr rfl fun i _ => (map_zpow₀ _ _ _).symm
  have ha0 := hVx.2 a hw
  have hV : unitMonomialExponent D m = unitMonomialExponent D m' := by
    funext o
    cases o with
    | inl j => have := congrFun ha0 j; simp only [ha, Pi.sub_apply, Pi.zero_apply] at this; linarith
    | inr i => exact congrFun h i
  have hli : LinearIndependent ℤ (D.b ∘ Sum.inr) := D.b.linearIndependent.comp _ Sum.inr_injective
  have hs : ∑ l, ((m l : ℤ) - m' l) • (D.b ∘ Sum.inr) l = 0 := by
    simp only [Function.comp_apply, sub_smul, Finset.sum_sub_distrib]
    have := hV; unfold unitMonomialExponent at this; rw [this, sub_self]
  have hz := Fintype.linearIndependent_iff.1 hli _ hs
  ext l
  have := hz l
  omega

end UnitMonomialExponent

theorem isGaussTuple_unitMonomial {K : IntermediateField k Ω} (C₀ : ValuationChart (normValuation Ω) K) {jT : ℕ} {T : Fin jT → Ω} (hT0 : ∀ i, T i ≠ 0)
    (hG : IsGaussTuple (normValuation Ω) K.val T (fun i => ‖T i‖₊)) (D : MonomialBasisChange C₀.x T) (hu : ∀ o, Sum.elim C₀.x T o ≠ 0) :
    Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsGaussTuple (normValuation Ω) K D.unitMonomial := by
  classical
  refine ⟨D.unitMonomial_ne_zero hu, fun P d => ?_⟩
  have h1 : ∀ i, normValuation Ω (D.unitMonomial i) = 1 := D.heq1
  simp only [h1, one_pow, Finset.prod_const_one, mul_one]
  by_cases hd : d ∈ P.support
  swap
  · rw [MvPolynomial.notMem_support_iff.1 hd]; simp
  have hxK : ∀ m : Fin D.c' →₀ ℕ, laurentMonomial C₀.x (fun j => UnitMonomialExponent.unitMonomialExponent D m (Sum.inl j)) ∈ K := fun m =>
    prod_mem fun j _ => zpow_mem (C₀.mem_of_mem_centerRing (C₀.x_mem j).1) _
  let c : (Fin D.c' →₀ ℕ) → K := fun m => P.coeff m * ⟨_, hxK m⟩
  have ht : ∀ m, (c m : Ω) * laurentMonomial T (fun i => UnitMonomialExponent.unitMonomialExponent D m (Sum.inr i)) = (P.coeff m : K) * ∏ l, D.unitMonomial l ^ m l := fun m => by
    rw [UnitMonomialExponent.prod_unitMonomial_pow_eq_laurentMonomial D hu, UnitMonomialExponent.laurentMonomial_unitMonomialExponent_eq_mul D hu]; simp only [c]; push_cast; ring
  have h := norm_term_le_norm_sum_of_isGaussTuple hT0 hG P.support c (fun m i => UnitMonomialExponent.unitMonomialExponent D m (Sum.inr i))
    (fun m _ m' _ h => UnitMonomialExponent.unitMonomialExponent_injective D hu C₀.valIndep h) d hd
  simp only [ht] at h
  have e : MvPolynomial.aeval D.unitMonomial P = ∑ m ∈ P.support, ((P.coeff m : K) : Ω) * ∏ l, D.unitMonomial l ^ m l := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']; rfl
  rw [norm_mul, UnitMonomialExponent.prod_unitMonomial_pow_eq_laurentMonomial D hu, UnitMonomialExponent.norm_laurentMonomial_unitMonomialExponent D hu, mul_one, ← e] at h
  rw [normValuation_apply, normValuation_apply]; exact_mod_cast h

end Desingularization.LogResolution.AdditiveWords.MonomialChartExtension
