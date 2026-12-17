import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IdealDefinedOverForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizationForms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_uniformizer_pow_mul_le_one (L : FunctionFieldForm g K) (c : g.Eb) : ∃ k : ℕ, g.vE (L.ϖ ^ k * c) ≤ 1 := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  have hpos : 0 < g.vE c := by
    rcases (zero_le : (0 : ℝ≥0) ≤ g.vE c).lt_or_eq with h | h
    · exact h
    · exact absurd ((map_eq_zero g.vE).mp h.symm) hc
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hpos) L.lt
  refine ⟨k, ?_⟩
  rw [map_mul, map_pow]
  have h := mul_lt_mul_of_pos_right hk hpos
  rw [inv_mul_cancel₀ hpos.ne'] at h
  exact h.le

theorem isIdealDefinedOverForm_univ (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : IsIdealDefinedOverForm L R (Set.univ : Set K) := by
  ext x
  simp only [Set.mem_univ, true_iff]
  show x ∈ (Submodule.span R (L.incl '' L.restrictSet (Set.univ : Set K)) : Set K)
  have hpis : L.incl L.uniformizerForm = algebraMap g.Eb K L.ϖ := L.inclusion_uniformizerForm
  have hϖ : algebraMap g.Eb K L.ϖ ≠ 0 := by rw [map_ne_zero]; exact L.ne
  obtain ⟨n, c, f, hx⟩ := L.gen x
  rw [hx]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨k, hk⟩ := exists_uniformizer_pow_mul_le_one L (c i)
  have h := Submodule.smul_mem (Submodule.span R (L.incl '' L.restrictSet (Set.univ : Set K)))
    (⟨algebraMap g.Eb K (L.ϖ ^ k * c i), R.algebraMap_mem (⟨L.ϖ ^ k * c i, hk⟩ : g.vE.integer)⟩ : R)
    (Submodule.subset_span ⟨(L.uniformizerForm ^ k)⁻¹ * f i, Set.mem_univ _, rfl⟩)
  rw [Subalgebra.smul_def, smul_eq_mul] at h
  convert h using 1
  simp only [map_mul, map_inv₀, map_pow, hpis]
  field_simp

theorem isIdealDefinedOverForm_setOf_mul_mem {L : FunctionFieldForm g K} {R : Subalgebra g.vE.integer K} {I : Set K} (hI : IsIdealDefinedOverForm L R I) (t : L.FormField) :
    IsIdealDefinedOverForm L R {x | x * L.incl t ∈ I} := by
  by_cases ht : t = 0
  · have h : {x | x * L.incl t ∈ I} = (Set.univ : Set K) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ht, map_zero, mul_zero]; exact zero_mem_of_isIdealDefinedOverForm hI
    rw [h]; exact isIdealDefinedOverForm_univ L R
  have ht' : L.incl t ≠ 0 := by rw [map_ne_zero]; exact ht
  set T : Set K := {x | x * L.incl t ∈ I} with hT
  ext x
  constructor
  · intro hx
    show x ∈ (Submodule.span R (L.incl '' L.restrictSet T) : Set K)
    have h := (mem_iff_mem_span_of_isIdealDefinedOverForm hI _).mp hx
    have key : ∀ z ∈ Submodule.span R (L.incl '' L.restrictSet I), z * (L.incl t)⁻¹ ∈ Submodule.span R (L.incl '' L.restrictSet T) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, hi, rfl⟩ := hz
        refine Submodule.subset_span ⟨i * t⁻¹, ?_, by rw [map_mul, map_inv₀]⟩
        show L.incl (i * t⁻¹) * L.incl t ∈ I
        rw [map_mul, map_inv₀, mul_assoc, inv_mul_cancel₀ ht', mul_one]
        exact hi
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
      | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
    have h2 := key _ h
    rwa [mul_assoc, mul_inv_cancel₀ ht', mul_one] at h2
  · intro hx
    change x ∈ (Submodule.span R (L.incl '' L.restrictSet T) : Set K) at hx
    exact mem_of_mem_span_of_subset_closed R T _ (by show (0 : K) * _ ∈ I; rw [zero_mul]; exact zero_mem_of_isIdealDefinedOverForm hI)
      (fun a ha b hb => by show (a + b) * _ ∈ I; rw [add_mul]; exact add_mem_of_isIdealDefinedOverForm hI ha hb)
      (fun r hr a ha => by show r * a * _ ∈ I; rw [mul_assoc]; exact mul_mem_of_isIdealDefinedOverForm hI hr ha)
      (by rintro _ ⟨y, hy, rfl⟩; exact hy) x hx

theorem isIdealDefinedOverForm_fractionalColon {L : FunctionFieldForm g K} {R : Subalgebra g.vE.integer K}
    (hInter : ∀ I J : Set K, IsIdealDefinedOverForm L R I → IsIdealDefinedOverForm L R J → IsIdealDefinedOverForm L R (I ∩ J))
    {I : Set K} (hI : IsIdealDefinedOverForm L R I) (s : Finset L.FormField) : IsIdealDefinedOverForm L R (fractionalColon I (L.extendIdeal R (s : Set L.FormField))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : fractionalColon I (L.extendIdeal R ((∅ : Finset L.FormField) : Set L.FormField)) = (Set.univ : Set K) := by
      ext x
      simp only [Set.mem_univ, iff_true]
      intro j hj
      change j ∈ (Submodule.span R (L.incl '' ((∅ : Finset L.FormField) : Set L.FormField)) : Set K) at hj
      have hj0 : j = 0 := by simpa using hj
      rw [hj0, mul_zero]; exact zero_mem_of_isIdealDefinedOverForm hI
    rw [h]; exact isIdealDefinedOverForm_univ L R
  | insert t s _ ih =>
    have h : fractionalColon I (L.extendIdeal R ((insert t s : Finset L.FormField) : Set L.FormField)) =
        fractionalColon I (L.extendIdeal R (s : Set L.FormField)) ∩ {x | x * L.incl t ∈ I} := by
      ext x
      constructor
      · intro hx
        refine ⟨fun j hj => hx j ?_, hx _ ?_⟩
        · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert t s))) hj
        · exact Submodule.subset_span ⟨t, Finset.mem_coe.mpr (Finset.mem_insert_self t s), rfl⟩
      · rintro ⟨hx, hxt⟩ j hj
        change j ∈ (Submodule.span R (L.incl '' ((insert t s : Finset L.FormField) : Set L.FormField)) : Set K) at hj
        exact mem_of_mem_span_of_subset_closed R {j | x * j ∈ I} _ (by show x * 0 ∈ I; rw [mul_zero]; exact zero_mem_of_isIdealDefinedOverForm hI)
          (fun a ha b hb => by show x * (a + b) ∈ I; rw [mul_add]; exact add_mem_of_isIdealDefinedOverForm hI ha hb)
          (fun r hr a ha => by show x * (r * a) ∈ I; rw [mul_left_comm]; exact mul_mem_of_isIdealDefinedOverForm hI hr ha)
          (by
            rintro _ ⟨y, hy, rfl⟩
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy
            · exact hxt
            · exact hx _ (Submodule.subset_span ⟨y, Finset.mem_coe.mpr hy, rfl⟩)) j hj
    rw [h]
    exact hInter _ _ ih (isIdealDefinedOverForm_setOf_mul_mem hI t)

end

end Desingularization.SemistableReduction.LevelIdeals
