import Desingularization.SemistableReduction.EquivariantFamilies.ValuationMonomialBasis
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.CoordinateSubstitution
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.ShiftAction

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

theorem norm_aeval_le_one (htriv : ∀ c : k, ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1) {ι : Type*}
    {Y : ι → Desingularization.AbsorbingWords.RealHahnSeries κ} (hY : ∀ i, ‖Y i‖ ≤ 1) (P : MvPolynomial ι k) : ‖aeval Y P‖ ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact htriv a
  | add p q hp hq =>
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, norm_mul]; exact mul_le_one₀ hp (norm_nonneg _) (hY i)

theorem aeval_mem_intermediateField {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {ι : Type*} {Y : ι → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hY : ∀ i, Y i ∈ K₀) (P : MvPolynomial ι k) : aeval Y P ∈ K₀ := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact K₀.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hY i)

theorem laurentMonomial_mem_intermediateField {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {ι : Type} [Fintype ι] {Y : ι → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hY : ∀ i, Y i ∈ K₀) (a : ι → ℤ) : laurentMonomial Y a ∈ K₀ := by
  unfold laurentMonomial; exact prod_mem fun i _ => zpow_mem (hY i) _

theorem aeval_sum_elim_eq_eval₂_sumAlgEquiv {n c : ℕ} (W : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ) (ζ : Fin c → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (Q : MvPolynomial (Fin c ⊕ Fin n) k) :
    aeval (Sum.elim ζ W) Q = eval₂ (aeval W).toRingHom ζ (sumAlgEquiv k (Fin c) (Fin n) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, eval₂_mul, hp]
    cases i <;> simp

def finSumFinSwapEquiv (n c : ℕ) : Fin c ⊕ Fin n ≃ Fin (n + c) := (Equiv.sumComm _ _).trans finSumFinEquiv

variable (k) in
noncomputable def splitLastVariables {n c : ℕ} (P : MvPolynomial (Fin (n + c)) k) :
    MvPolynomial (Fin c) (MvPolynomial (Fin n) k) :=
  sumAlgEquiv k (Fin c) (Fin n) (rename (finSumFinSwapEquiv n c).symm P)

theorem splitLastVariables_ne_zero {n c : ℕ} {P : MvPolynomial (Fin (n + c)) k} (hP : P ≠ 0) : splitLastVariables k P ≠ 0 := by
  intro h
  apply hP
  have h1 : rename (finSumFinSwapEquiv n c).symm P = 0 :=
    (map_eq_zero_iff _ (sumAlgEquiv k (Fin c) (Fin n)).injective).1 h
  exact (map_eq_zero_iff _ (rename_injective _ (finSumFinSwapEquiv n c).symm.injective)).1 h1

theorem aeval_append_eq_sum_splitLastVariables {n c : ℕ} (W : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ) (ζ : Fin c → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (P : MvPolynomial (Fin (n + c)) k) :
    aeval (Fin.append W ζ) P =
      ∑ m ∈ (splitLastVariables k P).support, aeval W ((splitLastVariables k P).coeff m) * ∏ l, ζ l ^ m l := by
  have hP : rename (finSumFinSwapEquiv n c) (rename (finSumFinSwapEquiv n c).symm P) = P := by
    rw [rename_rename]; simp
  have hf : Fin.append W ζ ∘ (finSumFinSwapEquiv n c) = Sum.elim ζ W := by
    funext i; cases i <;> simp [finSumFinSwapEquiv]
  conv_lhs => rw [← hP, aeval_rename, hf, aeval_sum_elim_eq_eval₂_sumAlgEquiv]
  rw [eval₂_eq']
  rfl

namespace UnitMonomialExponent
variable {r₀ jT : ℕ} {x : Fin r₀ → Desingularization.AbsorbingWords.RealHahnSeries κ} {T : Fin jT → Desingularization.AbsorbingWords.RealHahnSeries κ} (D : ValuationMonomialBasis x T)

noncomputable def unitMonomialExponent (m : Fin D.c' →₀ ℕ) : Fin r₀ ⊕ Fin jT → ℤ := ∑ l, (m l : ℤ) • D.b (Sum.inr l)

variable (hu : ∀ o, Sum.elim x T o ≠ 0)
include hu

theorem prod_unitMonomial_pow_eq_laurentMonomial (m : Fin D.c' →₀ ℕ) : ∏ l, D.unitMonomial l ^ m l = laurentMonomial (Sum.elim x T) (unitMonomialExponent D m) := by
  rw [unitMonomialExponent, Desingularization.SemistableReduction.Charts.MonomialDivisibility.laurentMonomial_sum hu]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [laurentMonomial_zsmul, zpow_natCast]
  rfl

theorem laurentMonomial_unitMonomialExponent_eq_mul (m : Fin D.c' →₀ ℕ) : laurentMonomial (Sum.elim x T) (unitMonomialExponent D m) =
    laurentMonomial x (fun j => unitMonomialExponent D m (Sum.inl j)) * laurentMonomial T (fun i => unitMonomialExponent D m (Sum.inr i)) := by
  rw [laurentMonomial_sum_eq_mul]; rfl

theorem norm_laurentMonomial_unitMonomialExponent (m : Fin D.c' →₀ ℕ) : ‖laurentMonomial (Sum.elim x T) (unitMonomialExponent D m)‖ = 1 := by
  rw [← prod_unitMonomial_pow_eq_laurentMonomial D hu, norm_prod]
  exact Finset.prod_eq_one fun l _ => by rw [norm_pow, D.norm_unitMonomial hu l, one_pow]

theorem unitMonomialExponent_inr_injective (hVx : Desingularization.MultiplicativelyIndependentValues (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) x) {m m' : Fin D.c' →₀ ℕ}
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
  have hw : ∏ i, normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (x i) ^ a i = 1 := by
    have : normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (laurentMonomial x a) = 1 := NNReal.eq (by rw [normValuation_apply, coe_nnnorm, NNReal.coe_one]; exact hn)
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

theorem algebraicIndependentResidues_append_unitMonomial (htriv : ∀ c : k, ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1)
    {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (C₀ : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K₀) {jT : ℕ}
    {T : Fin jT → Desingularization.AbsorbingWords.RealHahnSeries κ} (hT0 : ∀ i, T i ≠ 0)
    (hG : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K₀.val T (fun i => ‖T i‖₊))
    (D : ValuationMonomialBasis C₀.x T) (hu : ∀ o, Sum.elim C₀.x T o ≠ 0) :
    Desingularization.AlgebraicIndependentResidues k (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Fin.append C₀.W D.unitMonomial) := by
  classical
  intro P hP
  have hY : ∀ i, ‖Fin.append C₀.W D.unitMonomial i‖ ≤ 1 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun l => ?_) i
    · rw [Fin.append_left]; exact ShiftAction.norm_le_one_of_mem_localRing C₀ (C₀.W_mem j)
    · rw [Fin.append_right, D.norm_unitMonomial hu l]
  have hup := norm_aeval_le_one htriv hY P
  set Q := splitLastVariables k P with hQ
  have hQ0 : Q ≠ 0 := splitLastVariables_ne_zero hP
  obtain ⟨m₀, hm₀⟩ : Q.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, MvPolynomial.support_eq_empty])
  have hxK : ∀ i, C₀.x i ∈ K₀ := fun i => ShiftAction.localRing_le_toSubalgebra C₀ (C₀.x_mem i).1
  have hWK : ∀ l, C₀.W l ∈ K₀ := fun l => ShiftAction.localRing_le_toSubalgebra C₀ (C₀.W_mem l)
  let c : (Fin D.c' →₀ ℕ) → K₀ := fun m =>
    ⟨aeval C₀.W (Q.coeff m) * laurentMonomial C₀.x (fun j => UnitMonomialExponent.unitMonomialExponent D m (Sum.inl j)),
      mul_mem (aeval_mem_intermediateField hWK _) (laurentMonomial_mem_intermediateField hxK _)⟩
  have hβ : Set.InjOn (fun m i => UnitMonomialExponent.unitMonomialExponent D m (Sum.inr i)) (Q.support : Set (Fin D.c' →₀ ℕ)) :=
    fun m _ m' _ h => UnitMonomialExponent.unitMonomialExponent_inr_injective D hu C₀.valIndep h
  have hL := norm_laurentMonomial_term_le_sum hT0 hG Q.support c (fun m i => UnitMonomialExponent.unitMonomialExponent D m (Sum.inr i)) hβ m₀ hm₀
  have hterm : ∀ m, (c m : Desingularization.AbsorbingWords.RealHahnSeries κ) * laurentMonomial T (fun i => UnitMonomialExponent.unitMonomialExponent D m (Sum.inr i)) =
      aeval C₀.W (Q.coeff m) * ∏ l, D.unitMonomial l ^ m l := fun m => by
    rw [UnitMonomialExponent.prod_unitMonomial_pow_eq_laurentMonomial D hu, UnitMonomialExponent.laurentMonomial_unitMonomialExponent_eq_mul D hu, ← mul_assoc]
  simp only [hterm] at hL
  rw [hQ, ← aeval_append_eq_sum_splitLastVariables C₀.W D.unitMonomial P, ← hQ] at hL
  have hres : ‖aeval C₀.W (Q.coeff m₀)‖ = 1 := by
    have := C₀.resIndep (Q.coeff m₀) (MvPolynomial.mem_support_iff.1 hm₀)
    have := congrArg (fun z : ℝ≥0 => (z : ℝ)) this
    simpa only [normValuation_apply, coe_nnnorm, NNReal.coe_one] using this
  rw [norm_mul, hres, one_mul, UnitMonomialExponent.prod_unitMonomial_pow_eq_laurentMonomial D hu, UnitMonomialExponent.norm_laurentMonomial_unitMonomialExponent D hu] at hL
  have h1 : ‖aeval (Fin.append C₀.W D.unitMonomial) P‖ = 1 := le_antisymm hup hL
  exact NNReal.eq (by rw [normValuation_apply, coe_nnnorm, NNReal.coe_one]; exact h1)

end Desingularization.SemistableReduction.EquivariantActions.CoordinateSubstitution
