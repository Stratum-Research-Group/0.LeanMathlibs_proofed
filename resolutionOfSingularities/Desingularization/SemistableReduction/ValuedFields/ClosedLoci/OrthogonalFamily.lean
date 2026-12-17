import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ResidueMap
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation

theorem isSphericallyComplete_of_equiv {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] (f : A → B)
    (hf : Function.Surjective f) (hd : ∀ a b, dist (f a) (f b) = dist a b)
    (hA : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete A) : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete B := by
  intro S hS hp
  let S' : Set (A × ℝ) := {q | (f q.1, q.2) ∈ S}
  obtain ⟨⟨b, r⟩, hb⟩ := hS
  obtain ⟨a, rfl⟩ := hf b
  have hS' : S'.Nonempty := ⟨(a, r), hb⟩
  have hp' : ∀ q ∈ S', ∀ q' ∈ S',
      (Metric.closedBall q.1 q.2 ∩ Metric.closedBall q'.1 q'.2).Nonempty := by
    intro q hq q' hq'
    obtain ⟨y, hy1, hy2⟩ := hp _ hq _ hq'
    obtain ⟨z, rfl⟩ := hf y
    refine ⟨z, ?_, ?_⟩
    · rw [Metric.mem_closedBall, ← hd]; exact hy1
    · rw [Metric.mem_closedBall, ← hd]; exact hy2
  obtain ⟨z, hz⟩ := hA S' hS' hp'
  refine ⟨f z, ?_⟩
  simp only [Set.mem_iInter] at hz ⊢
  intro q hq
  obtain ⟨a', ha'⟩ := hf q.1
  have hmem : (a', q.2) ∈ S' := by show (f a', q.2) ∈ S; rw [ha']; exact hq
  have h := hz _ hmem
  rw [Metric.mem_closedBall] at h ⊢
  rw [← ha', hd]; exact h

section
variable {P E : Type*} [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
  [Algebra P E]

def IsOrthogonal {ι : Type*} [Fintype ι] (v : ι → E) : Prop :=
  (∀ i, ‖v i‖ ≤ 1) ∧ ∀ (c : ι → P) (i : ι), ‖c i‖ ≤ ‖∑ j, c j • v j‖

variable (hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖)
include hE

theorem norm_smul_eq_mul (c : P) (x : E) : ‖c • x‖ = ‖c‖ * ‖x‖ := by
  rw [Algebra.smul_def, norm_mul, hE]

theorem exists_best_approximation_of_finite (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P) {t : ℕ} (g : Fin t → E) (x : E) :
    ∃ c : Fin t → P, ∀ c' : Fin t → P, ‖x - ∑ i, c i • g i‖ ≤ ‖x - ∑ i, c' i • g i‖ := by
  let K' : Subfield E := (algebraMap P E).fieldRange
  let f : P → K' := fun c => ⟨algebraMap P E c, c, rfl⟩
  have hK : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K' := by
    refine isSphericallyComplete_of_equiv f ?_ ?_ hsph
    · rintro ⟨y, a, rfl⟩; exact ⟨a, rfl⟩
    · intro a b
      rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      show ‖algebraMap P E a - algebraMap P E b‖ = _
      rw [← map_sub, hE]
  obtain ⟨c, hc⟩ := bestApproximation E K' hK 1 t (fun i _ => g i) (fun _ => x)
  have hpre : ∀ i, ∃ a : P, algebraMap P E a = (c i : E) := fun i => (c i).2
  choose a ha using hpre
  have key : ∀ d : Fin t → P, ‖(fun _ : Fin 1 => x) - ∑ i, ((f (d i) : K') : E) •
      (fun _ : Fin 1 => g i)‖ = ‖x - ∑ i, d i • g i‖ := by
    intro d
    have : ((fun _ : Fin 1 => x) - ∑ i, ((f (d i) : K') : E) • (fun _ : Fin 1 => g i)) =
        fun _ => x - ∑ i, d i • g i := by
      funext j; simp [Finset.sum_apply, Algebra.smul_def, f]
    rw [this, pi_norm_const]
  have hc_eq : c = fun i => f (a i) := funext fun i => Subtype.ext (ha i).symm
  refine ⟨a, fun c' => ?_⟩
  have h1 := hc (fun i => f (c' i))
  rw [hc_eq] at h1
  calc ‖x - ∑ i, a i • g i‖ = _ := (key a).symm
    _ ≤ _ := h1
    _ = _ := key c'

theorem exists_best_approximation (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P) {ι : Type*} [Fintype ι] (g : ι → E) (x : E) :
    ∃ c : ι → P, ∀ c' : ι → P, ‖x - ∑ i, c i • g i‖ ≤ ‖x - ∑ i, c' i • g i‖ := by
  let e := Fintype.equivFin ι
  obtain ⟨c, hc⟩ := exists_best_approximation_of_finite hE hsph (g ∘ e.symm) x
  have r : ∀ d : Fin (Fintype.card ι) → P,
      ∑ i, d i • (g ∘ e.symm) i = ∑ i, (d ∘ e) i • g i := fun d =>
    Fintype.sum_equiv e.symm _ _ (fun i => by simp)
  refine ⟨c ∘ e, fun c' => ?_⟩
  have h := hc (c' ∘ e.symm)
  rw [r, r] at h
  have : (c' ∘ e.symm) ∘ e = c' := funext fun i => by simp
  rw [this] at h
  exact h

theorem IsOrthogonal.norm_linearCombination_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → E} (hv : IsOrthogonal (P := P) v) (i : ι) :
    ‖v i‖ = 1 := by
  refine le_antisymm (hv.1 i) ?_
  have h := hv.2 (Pi.single i 1) i
  simpa [Pi.single_apply] using h

theorem sum_le_of_forall_le {ι : Type*} [Fintype ι] {v : ι → E} (hv : ∀ i, ‖v i‖ ≤ 1) (c : ι → P) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, ‖c i‖ ≤ C) : ‖∑ i, c i • v i‖ ≤ C := by
  refine norm_sum_le _ _ hC fun i _ => ?_
  rw [norm_smul_eq_mul hE]
  calc ‖c i‖ * ‖v i‖ ≤ C * 1 := mul_le_mul (h i) (hv i) (norm_nonneg _) hC
    _ = C := mul_one C

omit hE in
theorem IsOrthogonal.linearIndependent {ι : Type*} [Fintype ι] {v : ι → E} (hv : IsOrthogonal (P := P) v) :
    LinearIndependent P v := by
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  have := hv.2 c i
  rw [hc, norm_zero] at this
  exact norm_le_zero_iff.1 this

end

section
variable {P E : Type*} [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
  [Algebra P E]

theorem exists_orthogonal_complement {ι : Type*} [Fintype ι] (U : ι → E) (y : E) (c : ι → P)
    (hc : ∀ c' : ι → P, ‖y - ∑ i, c i • U i‖ ≤ ‖y - ∑ i, c' i • U i‖) (d : ι → P) :
    ‖y - ∑ i, c i • U i‖ ≤ ‖(y - ∑ i, c i • U i) + ∑ i, d i • U i‖ ∧
    ‖∑ i, d i • U i‖ ≤ ‖(y - ∑ i, c i • U i) + ∑ i, d i • U i‖ := by
  set e := y - ∑ i, c i • U i with he
  have h1 : ‖e‖ ≤ ‖e + ∑ i, d i • U i‖ := by
    have := hc (fun i => c i - d i)
    have eq : y - ∑ i, (c i - d i) • U i = e + ∑ i, d i • U i := by
      simp only [he, sub_smul, Finset.sum_sub_distrib]; abel
    rwa [eq] at this
  refine ⟨h1, ?_⟩
  have h2 : ∑ i, d i • U i = (e + ∑ i, d i • U i) - e := by abel
  calc ‖∑ i, d i • U i‖ = ‖(e + ∑ i, d i • U i) - e‖ := by rw [← h2]
    _ ≤ max ‖e + ∑ i, d i • U i‖ ‖e‖ := by
        rw [sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_eq (by rw [norm_neg])
    _ = _ := max_eq_left h1

variable (hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖)

include hE in
theorem exists_orthogonal_succ {ι : Type*} [Fintype ι] (U : ι → E) (y : E) (c : ι → P)
    (hc : ∀ c' : ι → P, ‖y - ∑ i, c i • U i‖ ≤ ‖y - ∑ i, c' i • U i‖) (l : P)
    (hl : ‖l‖ = ‖y - ∑ i, c i • U i‖) (hl0 : l ≠ 0) (d : ι → P) (γ : P) :
    ‖γ‖ ≤ ‖∑ i, d i • U i + γ • (l⁻¹ • (y - ∑ i, c i • U i))‖ ∧
    ‖∑ i, d i • U i‖ ≤ ‖∑ i, d i • U i + γ • (l⁻¹ • (y - ∑ i, c i • U i))‖ := by
  set e := y - ∑ i, c i • U i with he
  by_cases hγ : γ = 0
  · subst hγ; simp
  · set μ := γ * l⁻¹ with hμdef
    have hμ : μ ≠ 0 := mul_ne_zero hγ (inv_ne_zero hl0)
    have hd : ∑ i, d i • U i = μ • ∑ i, (μ⁻¹ * d i) • U i := by
      rw [Finset.smul_sum]; simp only [smul_smul, mul_inv_cancel_left₀ hμ]
    have eq : ∑ i, d i • U i + γ • (l⁻¹ • e) = μ • (e + ∑ i, (μ⁻¹ * d i) • U i) := by
      rw [smul_smul, smul_add, ← hd, add_comm]
    obtain ⟨h1, h2⟩ := exists_orthogonal_complement U y c hc (fun i => μ⁻¹ * d i)
    rw [eq, norm_smul_eq_mul hE]
    have hμn : ‖μ‖ = ‖γ‖ * ‖l‖⁻¹ := by rw [hμdef, norm_mul, norm_inv]
    have hlpos : 0 < ‖l‖ := norm_pos_iff.2 hl0
    constructor
    · calc ‖γ‖ = ‖μ‖ * ‖e‖ := by rw [hμn, ← hl]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    · rw [hd, norm_smul_eq_mul hE]
      exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

end

section
variable {P E : Type*} [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
  [Algebra P E] (hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖)
include hE

theorem exists_orthonormal_extension (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    {a : ℕ} (u : Fin a → E) (hu : IsOrthogonal (P := P) u) :
    ∀ (m : ℕ) (y : Fin m → E), ∃ (b : ℕ) (w : Fin b → E), IsOrthogonal (P := P) (Sum.elim u w) ∧
      (∀ t, y t ∈ Submodule.span P (Set.range (Sum.elim u w))) ∧
      ∀ q, w q ∈ Submodule.span P (Set.range u ∪ Set.range y) := by
  intro m
  induction m with
  | zero =>
    intro y
    refine ⟨0, Fin.elim0, ⟨fun i => ?_, fun c i => ?_⟩, fun t => t.elim0, fun q => q.elim0⟩
    · rcases i with i | i
      · exact hu.1 i
      · exact i.elim0
    · rw [Fintype.sum_sum_type, Fin.sum_univ_zero, add_zero]
      rcases i with i | i
      · simp only [Sum.elim_inl]; exact hu.2 (fun k => c (Sum.inl k)) i
      · exact i.elim0
  | succ m ih =>
    intro y
    obtain ⟨b, w, hw, hy, hws⟩ := ih (fun t => y (Fin.castSucc t))
    have hmono : Set.range u ∪ Set.range (fun t => y (Fin.castSucc t)) ⊆
        Set.range u ∪ Set.range y :=
      Set.union_subset_union_right _ (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩)
    have hU : ∀ i, Sum.elim u w i ∈ Submodule.span P (Set.range u ∪ Set.range y) := by
      rintro (i | i)
      · exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
      · exact Submodule.span_mono hmono (hws i)
    obtain ⟨c, hc⟩ := exists_best_approximation hE hsph (Sum.elim u w) (y (Fin.last m))
    by_cases he0 : y (Fin.last m) - ∑ i, c i • Sum.elim u w i = 0
    · refine ⟨b, w, hw, fun t => ?_, fun q => Submodule.span_mono hmono (hws q)⟩
      induction t using Fin.lastCases with
      | last =>
        rw [sub_eq_zero.1 he0]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      | cast t => exact hy t
    · set e := y (Fin.last m) - ∑ i, c i • Sum.elim u w i with he
      obtain ⟨l, hl⟩ := hon ‖e‖ (norm_nonneg _)
      have hl0 : l ≠ 0 := by
        rintro rfl; rw [norm_zero] at hl; exact he0 (norm_eq_zero.1 hl.symm)
      set w' : Fin (b + 1) → E := Fin.snoc (α := fun _ => E) w (l⁻¹ • e) with hw'
      have hsplit : ∀ c' : Fin a ⊕ Fin (b + 1) → P, ∑ j, c' j • Sum.elim u w' j =
          ∑ j, (Sum.elim (fun k => c' (Sum.inl k)) (fun k => c' (Sum.inr (Fin.castSucc k))) j) •
            Sum.elim u w j + c' (Sum.inr (Fin.last b)) • (l⁻¹ • e) := by
        intro c'
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_castSucc, hw',
          Fin.snoc_castSucc, Fin.snoc_last]
        abel
      refine ⟨b + 1, w', ⟨fun i => ?_, fun c' i => ?_⟩, fun t => ?_, fun q => ?_⟩
      · rcases i with i | i
        · exact hu.1 i
        · induction i using Fin.lastCases with
          | last =>
            simp only [Sum.elim_inr, hw', Fin.snoc_last]
            rw [norm_smul_eq_mul hE, norm_inv, hl, inv_mul_cancel₀ (norm_ne_zero_iff.2 he0)]
          | cast i =>
            simp only [Sum.elim_inr, hw', Fin.snoc_castSucc]; exact hw.1 (Sum.inr i)
      · rw [hsplit]
        obtain ⟨h1, h2⟩ := exists_orthogonal_succ hE (Sum.elim u w) (y (Fin.last m)) c hc l hl hl0
          (Sum.elim (fun k => c' (Sum.inl k)) (fun k => c' (Sum.inr (Fin.castSucc k))))
          (c' (Sum.inr (Fin.last b)))
        rcases i with i | i
        · exact (hw.2 _ (Sum.inl i)).trans h2
        · induction i using Fin.lastCases with
          | last => exact h1
          | cast i => exact (hw.2 _ (Sum.inr i)).trans h2
      · have hsub : Submodule.span P (Set.range (Sum.elim u w)) ≤
            Submodule.span P (Set.range (Sum.elim u w')) := by
          refine Submodule.span_mono ?_
          rintro _ ⟨j, rfl⟩
          rcases j with j | j
          · exact ⟨Sum.inl j, rfl⟩
          · exact ⟨Sum.inr (Fin.castSucc j), by simp [hw']⟩
        induction t using Fin.lastCases with
        | last =>
          have hyl : y (Fin.last m) = l • w' (Fin.last b) + ∑ i, c i • Sum.elim u w i := by
            simp only [hw', Fin.snoc_last, smul_smul, mul_inv_cancel₀ hl0, one_smul, he]; abel
          rw [hyl]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨Sum.inr (Fin.last b), rfl⟩)) (hsub ?_)
          exact Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        | cast t => exact hsub (hy t)
      · induction q using Fin.lastCases with
        | last =>
          simp only [hw', Fin.snoc_last, he]
          refine Submodule.smul_mem _ _
            (Submodule.sub_mem _ (Submodule.subset_span (Or.inr ⟨_, rfl⟩)) ?_)
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hU i)
        | cast q =>
          simp only [hw', Fin.snoc_castSucc]; exact Submodule.span_mono hmono (hws q)

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation
