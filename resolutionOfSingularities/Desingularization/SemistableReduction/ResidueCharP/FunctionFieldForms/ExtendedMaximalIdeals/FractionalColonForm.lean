import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FractionalColon
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ExtendedSubmoduleForm
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isIdealDefinedOverForm_inter_of_isPointDefinedOverForm (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) {L : FunctionFieldForm g K} {R : Subalgebra g.vE.integer K}
    (hR : IsVertical g R ∧ IsPointDefinedOverForm L R) {I J : Set K} (hI : IsIdealDefinedOverForm L R I) (hJ : IsIdealDefinedOverForm L R J) : IsIdealDefinedOverForm L R (I ∩ J) := by
  by_cases htop : L.extendedMaxIdeal (L.restrictSubalgebra R) = ⊤
  · have hC : IsChartDefinedOverForm L R := by
      have h := hR.2
      unfold IsPointDefinedOverForm at h
      rw [L.baseChangePoint_eq_of_extendedMaxIdeal_eq_top _ htop] at h
      exact h
    exact isIdealDefinedOverForm_inter hS hL hC hI hJ
  have hmax := L.extendedMaxIdeal_isMaximal_of_one_notMem _ fun h1 => htop ((Ideal.eq_top_iff_one _).2 h1)
  have hP : R = L.baseChangePoint (L.restrictSubalgebra R) := hR.2
  have hImul : ∀ {T : Set K}, IsIdealDefinedOverForm L R T → ∀ s ∈ L.restrictSubalgebra R, ∀ i ∈ L.restrictSet T, s * i ∈ L.restrictSet T := by
    intro T hT s hs i hi
    show L.incl (s * i) ∈ T
    rw [map_mul]; exact mul_mem_of_isIdealDefinedOverForm hT hs hi
  ext x
  constructor
  · rintro ⟨hxI, hxJ⟩
    have hz1 : x ∈ Submodule.span (L.baseChangePoint (L.restrictSubalgebra R)) (L.incl '' L.restrictSet I) := by
      rw [← hP]; exact (mem_iff_mem_span_of_isIdealDefinedOverForm hI x).mp hxI
    have hz2 : x ∈ Submodule.span (L.baseChangePoint (L.restrictSubalgebra R)) (L.incl '' L.restrictSet J) := by
      rw [← hP]; exact (mem_iff_mem_span_of_isIdealDefinedOverForm hJ x).mp hxJ
    obtain ⟨b, hb, hrep⟩ := L.exists_not_mem_extendedMaxIdeal_hasIntegralRepresentation_mul _ (hImul hI) hmax hz1
    obtain ⟨b', hb', hrep'⟩ := L.exists_not_mem_extendedMaxIdeal_hasIntegralRepresentation_mul _ (hImul hJ) hmax hz2
    obtain ⟨n, c, u, hc, hu, e1⟩ := L.hasIntegralRepresentation_mul _ (hImul hI) hrep b'.2
    obtain ⟨n', d, w, hd, hw, e2⟩ := L.hasIntegralRepresentation_mul _ (hImul hJ) hrep' b.2
    obtain ⟨m, e, U, he, hye, hU1, hU2⟩ := exists_common_refinement_of_sum_eq hS hL L c hc u d hd w (x * ((b : K) * (b' : K)))
      (by rw [← e1]; ring) (by rw [← e2]; ring)
    have hys : x * ((b : K) * (b' : K)) ∈ Submodule.span R (L.incl '' L.restrictSet (I ∩ J)) := by
      rw [hye]
      refine sum_algebraMap_mul_inclusion_mem_span L R _ e he U fun j => ⟨?_, ?_⟩
      · obtain ⟨β, hβ, hβU⟩ := hU1 j
        have h := sum_mul_mem_restrictSet L R I hI β hβ u hu
        rw [← hβU] at h; exact h
      · obtain ⟨β, hβ, hβU⟩ := hU2 j
        have h := sum_mul_mem_restrictSet L R J hJ β hβ w hw
        rw [← hβU] at h; exact h
    have hbb : b * b' ∉ L.extendedMaxIdeal (L.restrictSubalgebra R) := fun hm => (hmax.isPrime.mem_or_mem hm).elim hb hb'
    have hne : (b : K) * (b' : K) ≠ 0 := by
      intro h0
      apply hbb
      have : b * b' = 0 := Subtype.ext (by push_cast; exact h0)
      rw [this]; exact Ideal.zero_mem _
    have hinv : ((b : K) * (b' : K))⁻¹ ∈ R := by
      have h' : ((b : K) * (b' : K))⁻¹ ∈ L.baseChangePoint (L.restrictSubalgebra R) :=
        Algebra.subset_adjoin (Or.inr ⟨b * b', hbb, by push_cast; rfl⟩)
      exact (le_of_eq hP.symm) h'
    have h := Submodule.smul_mem (Submodule.span R (L.incl '' L.restrictSet (I ∩ J))) (⟨_, hinv⟩ : R) hys
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ hne, mul_one] at h
    exact h
  · intro hx
    change x ∈ (Submodule.span R (L.incl '' L.restrictSet (I ∩ J)) : Set K) at hx
    exact mem_of_mem_span_of_subset_closed R (I ∩ J) _ ⟨zero_mem_of_isIdealDefinedOverForm hI, zero_mem_of_isIdealDefinedOverForm hJ⟩
      (fun x hx y hy => ⟨add_mem_of_isIdealDefinedOverForm hI hx.1 hy.1, add_mem_of_isIdealDefinedOverForm hJ hx.2 hy.2⟩)
      (fun r hr x hx => ⟨mul_mem_of_isIdealDefinedOverForm hI hr hx.1, mul_mem_of_isIdealDefinedOverForm hJ hr hx.2⟩)
      (by rintro _ ⟨y, hy, rfl⟩; exact hy) x hx

end

theorem fractionalColonHasForm_of_integersSplit (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) : FractionalColonHasForm.{u} := by
  intro kk _ g K _ _ L R hR I s hI
  rcases hR with hC | hV
  · exact isIdealDefinedOverForm_fractionalColon (fun I J hI hJ => isIdealDefinedOverForm_inter hS hL hC hI hJ) hI s
  · exact isIdealDefinedOverForm_fractionalColon (fun I J hI hJ => isIdealDefinedOverForm_inter_of_isPointDefinedOverForm hS hL hV hI hJ) hI s

theorem fractionalColonHasForm : FractionalColonHasForm.{u} := fractionalColonHasForm_of_integersSplit integersSplitOverLevelIntegers linearIndepOverFieldFormOfLevelField

end Desingularization.SemistableReduction.LevelIdeals
