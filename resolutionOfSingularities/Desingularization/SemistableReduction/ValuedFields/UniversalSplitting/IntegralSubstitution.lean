import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NonlinearPartOrder
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.WeightedBox
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RootCharts
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EtaleFibration
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {R : Type*} [CommRing R] {α γ : Type*}

lemma eval_zero [Finite α] {a : α → MvPowerSeries γ R} (ha : ∀ i, constantCoeff (a i) = 0) : HasSubst a :=
  hasSubst_of_constantCoeff_zero ha

lemma const_subst_zero [Finite α] {a : α → MvPowerSeries γ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (f : MvPowerSeries α R) : constantCoeff (subst a f) = constantCoeff f := by
  have hs : HasSubst a := eval_zero ha
  have h0 : constantCoeff (subst a (f - C (constantCoeff f))) = 0 :=
    constantCoeff_subst_eq_zero hs ha (by simp)
  have e : subst a (f - C (constantCoeff f)) = subst a f - C (constantCoeff f) := by
    rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom, subst_C]
  rw [e, map_sub, constantCoeff_C, sub_eq_zero] at h0
  exact h0

lemma subst_sub [Finite α] {a : α → MvPowerSeries γ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (f g : MvPowerSeries α R) : subst a (f - g) = subst a f - subst a g := by
  rw [← coe_substAlgHom (eval_zero ha), map_sub]

lemma subst_add [Finite α] {a : α → MvPowerSeries γ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (f g : MvPowerSeries α R) : subst a (f + g) = subst a f + subst a g := by
  rw [← coe_substAlgHom (eval_zero ha), map_add]

lemma subst_mul [Finite α] {a : α → MvPowerSeries γ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (f g : MvPowerSeries α R) : subst a (f * g) = subst a f * subst a g := by
  rw [← coe_substAlgHom (eval_zero ha), map_mul]

lemma comp_zero [Finite α] [Finite γ] {δ : Type*} {a : α → MvPowerSeries γ R} {b : γ → MvPowerSeries δ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) (f : MvPowerSeries α R) :
    subst b (subst a f) = subst (fun s => subst b (a s)) f :=
  subst_comp_subst_apply (eval_zero ha) (eval_zero hb) f

lemma subst_zero [Finite α] (f : MvPowerSeries α R) :
    subst (0 : α → MvPowerSeries γ R) f = C (constantCoeff f) := by
  rw [subst_zero_eq_C_constantCoeff]
  ext n; simp

end

section
variable {R : Type*} [Field R] {d : ℕ}

theorem subst_injective (F : Fin d → MvPowerSeries (Fin d) R) (hF0 : ∀ m, constantCoeff (F m) = 0)
    (hdet : (Matrix.of fun m l => coeff (Finsupp.single l 1) (F m)).det ≠ 0)
    {σ : Type*} [Finite σ] {a a' : Fin d → MvPowerSeries σ R}
    (ha : ∀ l, constantCoeff (a l) = 0) (ha' : ∀ l, constantCoeff (a' l) = 0)
    (h : ∀ m, subst a (F m) = subst a' (F m)) : a = a' := by
  set A : Matrix (Fin d) (Fin d) R := Matrix.of fun m l => coeff (Finsupp.single l 1) (F m) with hA
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  obtain ⟨G, hG0, hG1, hInvComp⟩ := WeightedBoxes.exists_inv F A A⁻¹ hF0 (fun m l => rfl)
    (Matrix.mul_nonsing_inv A hu)
  obtain ⟨G', hG'0, -, hG'G⟩ := WeightedBoxes.exists_inv G A⁻¹ A hG0 hG1 (Matrix.nonsing_inv_mul A hu)
  have hFG' : ∀ m, F m = G' m := fun m => by
    have := congrArg (subst G') (hInvComp m)
    rw [subst_X (eval_zero hG'0), comp_zero hG0 hG'0] at this
    rw [← this]
    simp only [hG'G]
    show F m = subst X (F m)
    rw [subst_self]; rfl
  have hFG : ∀ m, subst F (G m) = X m := fun m => by
    rw [show F = G' from funext hFG']; exact hG'G m
  funext m
  have e1 : a m = subst (fun l => subst a (F l)) (G m) := by
    rw [← comp_zero hF0 ha, hFG, subst_X (eval_zero ha)]
  have e2 : a' m = subst (fun l => subst a' (F l)) (G m) := by
    rw [← comp_zero hF0 ha', hFG, subst_X (eval_zero ha')]
  rw [e1, e2]; simp only [h]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {σ : Type}

lemma isIntegral_mul {f g : MvPowerSeries σ P} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : IntegralityCondition (f * g) := by
  classical
  intro I
  rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => by
    rw [norm_mul]; exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

lemma one_mem_integers : IntegralityCondition (1 : MvPowerSeries σ P) := fun I => by
  classical
  rw [coeff_one]; split_ifs <;> simp

lemma isIntegral_X (i : σ) : IntegralityCondition (X i : MvPowerSeries σ P) := fun I => by
  classical
  rw [coeff_X]; split_ifs <;> simp

lemma pow_mem_integers {f : MvPowerSeries σ P} (hf : IntegralityCondition f) : ∀ n : ℕ, IntegralityCondition (f ^ n)
  | 0 => by simpa using one_mem_integers
  | n + 1 => by rw [pow_succ]; exact isIntegral_mul (pow_mem_integers hf n) hf

lemma isIntegral_finsetProd {ι : Type*} (s : Finset ι) (g : ι → MvPowerSeries σ P) (hg : ∀ x ∈ s, IntegralityCondition (g x)) :
    IntegralityCondition (∏ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_integers
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isIntegral_mul (hg a (Finset.mem_insert_self _ _)) (ih fun x hx => hg x (Finset.mem_insert_of_mem hx))

lemma isIntegral_prod_of_mono {α : Type} {a : α → MvPowerSeries σ P} (ha : ∀ i, IntegralityCondition (a i)) (d : α →₀ ℕ) :
    IntegralityCondition (d.prod fun s e => a s ^ e) :=
  isIntegral_finsetProd _ _ fun x _ => pow_mem_integers (ha x) _

lemma norm_coeff_subst_le {α : Type} [Finite α] {a : α → MvPowerSeries σ P}
    (ha0 : ∀ i, constantCoeff (a i) = 0) (ha : ∀ i, IntegralityCondition (a i)) {f : MvPowerSeries α P} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ I, ‖coeff I f‖ ≤ C) (e : σ →₀ ℕ) : ‖coeff e (subst a f)‖ ≤ C := by
  rw [coeff_subst (eval_zero ha0)]
  refine WeightedBoxes.finsum_le _ hC fun d => ?_
  rw [smul_eq_mul, norm_mul]
  have h1 := isIntegral_prod_of_mono ha d e
  calc ‖coeff d f‖ * ‖coeff e (d.prod fun s e => a s ^ e)‖ ≤ C * 1 :=
        mul_le_mul (hf d) h1 (norm_nonneg _) hC
    _ = C := mul_one C

lemma subst_mem_integers {α : Type} [Finite α] {a : α → MvPowerSeries σ P}
    (ha0 : ∀ i, constantCoeff (a i) = 0) (ha : ∀ i, IntegralityCondition (a i)) {f : MvPowerSeries α P}
    (hf : IntegralityCondition f) : IntegralityCondition (subst a f) :=
  norm_coeff_subst_le ha0 ha zero_le_one hf

lemma isIntegral_map {Q : Type u} [NormedField Q] (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    {f : MvPowerSeries σ P} : IntegralityCondition (map i f) ↔ IntegralityCondition f := by
  constructor <;> intro h I
  · have := h I; rwa [coeff_map, hi] at this
  · rw [coeff_map, hi]; exact h I

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EtaleFibration
