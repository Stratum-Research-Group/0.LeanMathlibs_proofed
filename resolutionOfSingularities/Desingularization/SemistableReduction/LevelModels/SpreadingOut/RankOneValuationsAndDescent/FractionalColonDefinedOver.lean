import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FractionalColonIdeal
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FaithfullyFlatOverForm
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isIdealDefinedOver_inter_of_isPointDefinedOver (hS : ExistsFreeBasisStartingWithOne.{u}) (hL : LinearDisjointSymm.{u}) {L : FunctionFieldForm g K} {R : Subalgebra g.vE.integer K}
    (hR : IsVertical g R ∧ IsPointDefinedOver L R) {I J : Set K} (hI : IsIdealDefinedOver L R I) (hJ : IsIdealDefinedOver L R J) : IsIdealDefinedOver L R (I ∩ J) := by
  by_cases htop : L.extendedMaximalIdeal (L.comapSubalgebra R) = ⊤
  · have hC : IsChartDefinedOver L R := by
      have h := hR.2
      unfold IsPointDefinedOver at h
      rw [L.baseChangeLocalization_eq_of_eq_top _ htop] at h
      exact h
    exact isIdealDefinedOver_inter_of_isChartDefinedOver hS hL hC hI hJ
  have hmax := L.extendedMaximalIdeal_isMaximal_of_one_notMem _ fun h1 => htop ((Ideal.eq_top_iff_one _).2 h1)
  have hP : R = L.baseChangeLocalization (L.comapSubalgebra R) := hR.2
  have hImul : ∀ {T : Set K}, IsIdealDefinedOver L R T → ∀ s ∈ L.comapSubalgebra R, ∀ i ∈ L.comapSet T, s * i ∈ L.comapSet T := by
    intro T hT s hs i hi
    show L.incl (s * i) ∈ T
    rw [map_mul]
    exact mul_mem_of_isIdealDefinedOver hT hs hi
  ext x
  constructor
  · rintro ⟨hxI, hxJ⟩
    have hz1 : x ∈ Submodule.span (L.baseChangeLocalization (L.comapSubalgebra R)) (L.incl '' L.comapSet I) := by
      rw [← hP]
      exact (mem_iff_mem_span_comapSet_of_isIdealDefinedOver hI x).mp hxI
    have hz2 : x ∈ Submodule.span (L.baseChangeLocalization (L.comapSubalgebra R)) (L.incl '' L.comapSet J) := by
      rw [← hP]
      exact (mem_iff_mem_span_comapSet_of_isIdealDefinedOver hJ x).mp hxJ
    obtain ⟨b, hb, hrep⟩ := L.exists_mul_isIntegralCombination_of_mem_span _ (hImul hI) hmax hz1
    obtain ⟨b', hb', hrep'⟩ := L.exists_mul_isIntegralCombination_of_mem_span _ (hImul hJ) hmax hz2
    obtain ⟨n, c, u, hc, hu, e1⟩ := L.isIntegralCombination_mul _ (hImul hI) hrep b'.2
    obtain ⟨n', d, w, hd, hw, e2⟩ := L.isIntegralCombination_mul _ (hImul hJ) hrep' b.2
    obtain ⟨m, e, U, he, hye, hU1, hU2⟩ := exists_common_combination_of_sum_eq_sum hS hL L c hc u d hd w (x * ((b : K) * (b' : K)))
      (by rw [← e1]; ring) (by rw [← e2]; ring)
    have hys : x * ((b : K) * (b' : K)) ∈ Submodule.span R (L.incl '' L.comapSet (I ∩ J)) := by
      rw [hye]
      refine sum_mul_embedding_mem_span L R _ e he U fun j => ⟨?_, ?_⟩
      · obtain ⟨β, hβ, hβU⟩ := hU1 j
        have h := sum_mul_mem_comapSet L R I hI β hβ u hu
        rw [← hβU] at h
        exact h
      · obtain ⟨β, hβ, hβU⟩ := hU2 j
        have h := sum_mul_mem_comapSet L R J hJ β hβ w hw
        rw [← hβU] at h
        exact h
    have hbb : b * b' ∉ L.extendedMaximalIdeal (L.comapSubalgebra R) := fun hm => (hmax.isPrime.mem_or_mem hm).elim hb hb'
    have hne : (b : K) * (b' : K) ≠ 0 := by
      intro h0
      apply hbb
      have : b * b' = 0 := Subtype.ext (by push_cast; exact h0)
      rw [this]
      exact Ideal.zero_mem _
    have hinv : ((b : K) * (b' : K))⁻¹ ∈ R := by
      have h' : ((b : K) * (b' : K))⁻¹ ∈ L.baseChangeLocalization (L.comapSubalgebra R) :=
        Algebra.subset_adjoin (Or.inr ⟨b * b', hbb, by push_cast; rfl⟩)
      exact (le_of_eq hP.symm) h'
    have h := Submodule.smul_mem (Submodule.span R (L.incl '' L.comapSet (I ∩ J))) (⟨_, hinv⟩ : R) hys
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ hne, mul_one] at h
    exact h
  · intro hx
    change x ∈ (Submodule.span R (L.incl '' L.comapSet (I ∩ J)) : Set K) at hx
    exact mem_of_mem_span_of_subset R (I ∩ J) _ ⟨zero_mem_of_isIdealDefinedOver hI, zero_mem_of_isIdealDefinedOver hJ⟩
      (fun x hx y hy => ⟨add_mem_of_isIdealDefinedOver hI hx.1 hy.1, add_mem_of_isIdealDefinedOver hJ hx.2 hy.2⟩)
      (fun r hr x hx => ⟨mul_mem_of_isIdealDefinedOver hI hr hx.1, mul_mem_of_isIdealDefinedOver hJ hr hx.2⟩)
      (by rintro _ ⟨y, hy, rfl⟩; exact hy) x hx

end

theorem fractionalColonDefinedOver_of_linearDisjointSymm (hS : ExistsFreeBasisStartingWithOne.{u}) (hL : LinearDisjointSymm.{u}) : FractionalColonDefinedOver.{u} := by
  intro kk _ g K _ _ L R hR I s hI
  rcases hR with hC | hV
  · exact isIdealDefinedOver_fractionalColon_spanImage (fun I J hI hJ => isIdealDefinedOver_inter_of_isChartDefinedOver hS hL hC hI hJ) hI s
  · exact isIdealDefinedOver_fractionalColon_spanImage (fun I J hI hJ => isIdealDefinedOver_inter_of_isPointDefinedOver hS hL hV hI hJ) hI s

theorem fractionalColonDefinedOver : FractionalColonDefinedOver.{u} := fractionalColonDefinedOver_of_linearDisjointSymm existsFreeBasisStartingWithOne linearDisjoint_symm

end Desingularization.SemistableReduction.LevelSubrings
