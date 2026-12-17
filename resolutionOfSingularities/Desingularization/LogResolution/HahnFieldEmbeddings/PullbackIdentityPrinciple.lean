import Desingularization.LogResolution.HahnFieldEmbeddings.PullbackSubalgebraMembership
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.PresentedFunction
import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves
namespace EvaluationAlongAlgHom
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace ExtensionData
variable (D : ExtensionData k Ω)

theorem embedding_mem_centerRing_of_mem_centerSubalgebraAdjoin (x : D.L₁) (hx : D.σ x ∈ centerSubalgebraSupAdjoin D.C D.d0) : D.σ x ∈ D.C.R := by
  obtain ⟨pg, ph, hh, he⟩ := exists_eq_div_aevalOverSubalgebra hx
  have hz : D.σ x ∈ closure (D.F : Set Ω) := subset_closure (D.hσF x)
  have h0 : aevalOverSubalgebra D.C.R D.d0 ph ≠ 0 := ne_zero_of_norm_eq_one hh
  have hm : aevalOverSubalgebra D.C.R D.d0 pg = D.σ x * aevalOverSubalgebra D.C.R D.d0 ph := by rw [he, div_mul_cancel₀ _ h0]
  obtain ⟨α, hα⟩ := exists_norm_coeff_eq_one_of_norm_aeval_eq_one (fun i => (D.norm_targetGaussVars i).le) D.norm_le_one_of_mem_centerRing ph hh
  have hc := coeff_eq_mul_coeff_of_aevalOverSubalgebra_eq_mul (fun f hf => D.mem_targetField_of_mem_centerRing hf) D.hGd0 hz hm α
  have hα0 : ((ph.coeff α : D.C.R) : Ω) ≠ 0 := ne_zero_of_norm_eq_one hα
  have : D.σ x = ((pg.coeff α : D.C.R) : Ω) / ((ph.coeff α : D.C.R) : Ω) := by
    rw [hc, mul_div_cancel_right₀ _ hα0]
  rw [this]
  exact div_mem_centerRing D.C (pg.coeff α).2 (ph.coeff α).2 hα

theorem embedding_mem_centerRing_of_coe_eq (x : D.L₁) (f : D.pullbackSubalgebra) (h : (f : Ω) = x) : D.σ x ∈ D.C.R := by
  have := D.embeddingOnPullback_mem_centerSubalgebraAdjoin f
  rw [D.embeddingOnPullback_apply_of_eq_coe x f h] at this
  exact D.embedding_mem_centerRing_of_mem_centerSubalgebraAdjoin x this

def toCenterSubalgebraAdjoin : D.pullbackSubalgebra →ₐ[k] centerSubalgebraSupAdjoin D.C D.d0 := D.embeddingOnPullback.codRestrict (centerSubalgebraSupAdjoin D.C D.d0) D.embeddingOnPullback_mem_centerSubalgebraAdjoin

theorem hasIdentityPrinciple [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] {κ : Subfield Ω} (hκ : IsFFiniteSubfield κ) (hκA : ∀ c ∈ κ, c ∈ D.pullbackSubalgebra)
    (hA1 : ∀ x ∈ D.pullbackSubalgebra, ‖x‖ ≤ 1) (hT : IsFull (normValuation Ω) (adjoinTuple D.L₁ D.d)) : IdentityPrinciple.HasIdentityPrinciple κ D.pullbackSubalgebra := by
  obtain ⟨p, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  obtain ⟨C', hR, -⟩ := LocalUniformizationCharts.LocalUniformizationCharts.existsChartAdjoinGaussUnits p hk D.F D.C D.M D.d0 D.hGd0.1 fun P d => by simpa using D.hGd0.2 P d
  have hT' : Desingularization.LogResolution.ThickLocalUniformization.IsThick p (Desingularization.restrict (normValuation Ω) (adjoinTuple D.L₁ D.d)) := by
    rw [← LocalUniformizationCharts.LocalUniformizationCharts.ringExpChar_eq (Ω := Ω) (p := p)]; exact hT
  have hL : ∀ x : D.L₁, D.extendedEmbedding (IntermediateField.inclusion le_sup_left x) = D.σ x := fun x => D.extendedEmbedding_apply_of_eq_coe x _ rfl
  have hd : ∀ i, D.d i ∈ adjoinTuple D.L₁ D.d := fun i =>
    (le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  refine ⟨hκA, hκ, GroundAdjunction.isPresentedFunction_eq_zero_of_isThick p hk D.extendedEmbedding (fun x => ?_) (fun y hy => ?_) C' D.pullbackSubalgebra
    (fun x => by rw [hR]; exact D.mem_pullbackSubalgebra_iff) hA1 hT' hκ hκA⟩
  · have : adjoinTuple D.L₁ D.d ≤ ((adjoinTuple D.F D.d0).comap D.extendedEmbedding).map (adjoinTuple D.L₁ D.d).val := by
      refine sup_le (fun z hz => ⟨IntermediateField.inclusion le_sup_left ⟨z, hz⟩, ?_, rfl⟩)
        (IntermediateField.adjoin_le_iff.2 ?_)
      · show D.extendedEmbedding _ ∈ adjoinTuple D.F D.d0
        rw [hL]; exact (le_sup_left : D.F ≤ _) (D.hσF _)
      · rintro _ ⟨i, rfl⟩
        refine ⟨⟨D.d i, hd i⟩, ?_, rfl⟩
        show D.extendedEmbedding _ ∈ adjoinTuple D.F D.d0
        rw [D.extendedEmbedding_apply_of_eq_gaussVars i _ rfl]
        exact (le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
    obtain ⟨y, hy, e⟩ := this x.2
    rw [← show y = x from Subtype.ext e]
    exact hy
  · have : adjoinTuple D.F D.d0 ≤ D.extendedEmbedding.fieldRange := by
      refine sup_le (fun z hz => ?_) (IntermediateField.adjoin_le_iff.2 ?_)
      · obtain ⟨x, rfl⟩ := D.hFσ z hz; exact ⟨_, hL x⟩
      · rintro _ ⟨i, rfl⟩; exact ⟨⟨D.d i, hd i⟩, D.extendedEmbedding_apply_of_eq_gaussVars i _ rfl⟩
    exact this hy

theorem exists_algHom_near_embeddingOnPullback (S : Subalgebra k Ω) (hCS : D.C.R ≤ S) (π : S →ₐ[k] Ω) (hπ : ∃ θ : ℝ, θ < 1 ∧ ∀ f : S, ‖π f - f‖ ≤ θ)
    (d' : Fin D.M → Ω) (hd' : ∀ i, ‖d' i - D.d0 i‖ < 1) :
    ∃ χ : D.pullbackSubalgebra →ₐ[k] Ω, (∃ θu : ℝ, θu < 1 ∧ ∀ f, ‖χ f - D.embeddingOnPullback f‖ ≤ θu) ∧
      (∀ (x : D.L₁) (f : D.pullbackSubalgebra) (z : S), (f : Ω) = x → (z : Ω) = D.σ x → χ f = π z) ∧
      ∀ i (f : D.pullbackSubalgebra), (f : Ω) = D.d i → χ f = d' i := by
  obtain ⟨θ, hθ, hπ⟩ := hπ
  let φ : D.C.R →ₐ[k] Ω := π.comp (Subalgebra.inclusion hCS)
  have hφ : ∀ f : D.C.R, ‖φ f - f‖ < 1 := fun f => (hπ _).trans_lt hθ
  obtain ⟨P, hP, hPc⟩ := exists_extension_to_centerSubalgebra_adjoin (fun f hf => D.mem_targetField_of_mem_centerRing hf) D.norm_le_one_of_mem_centerRing D.hGd0 hd' φ hφ
  obtain ⟨θ', hθ', h0, h1, h2⟩ : ∃ θ' : ℝ, θ' < 1 ∧ 0 ≤ θ' ∧ θ ≤ θ' ∧ ∀ i, ‖d' i - D.d0 i‖ ≤ θ' := by
    refine ⟨max θ ((Finset.univ.sup fun i => ‖d' i - D.d0 i‖₊ : ℝ≥0) : ℝ), max_lt hθ ?_,
      (NNReal.coe_nonneg _).trans (le_max_right _ _), le_max_left _ _, fun i => le_trans ?_ (le_max_right _ _)⟩
    · exact_mod_cast (Finset.sup_lt_iff (by norm_num : (⊥ : ℝ≥0) < 1)).2 fun i _ => by exact_mod_cast hd' i
    · exact_mod_cast Finset.le_sup (f := fun i => ‖d' i - D.d0 i‖₊) (Finset.mem_univ i)
  have hu : ∀ f, ‖P f - f‖ ≤ θ' := GroundAdjunction.norm_sub_le_of_le_on_generators P (fun f => norm_le_one_of_mem_centerSubalgebra_sup_adjoin D.norm_targetGaussVars D.norm_le_one_of_mem_centerRing f.2) hPc h0
    (fun f hf => by
      rw [hP f (MvPolynomial.C ⟨f, hf⟩) 1 (by rw [map_one, norm_one]) (by rw [aevalOverSubalgebra_C, map_one, div_one]),
        evalAlongAlgHom_C, map_one, div_one]
      exact (hπ _).trans h1)
    (fun i f hf => by
      rw [hP f (MvPolynomial.X i) 1 (by rw [map_one, norm_one]) (by rw [aevalOverSubalgebra_X, map_one, div_one]; exact hf),
        evalAlongAlgHom_X, map_one, div_one, hf]
      exact h2 i)
  refine ⟨P.comp D.toCenterSubalgebraAdjoin, ⟨θ', hθ', fun f => hu (D.toCenterSubalgebraAdjoin f)⟩, fun x f z hf hz => ?_, fun i f hf => ?_⟩
  · have hm := D.embedding_mem_centerRing_of_coe_eq x f hf
    have e1 : ((D.toCenterSubalgebraAdjoin f : centerSubalgebraSupAdjoin D.C D.d0) : Ω) = D.σ x := D.embeddingOnPullback_apply_of_eq_coe x f hf
    have e2 : ((D.toCenterSubalgebraAdjoin f : centerSubalgebraSupAdjoin D.C D.d0) : Ω) =
        aevalOverSubalgebra D.C.R D.d0 (MvPolynomial.C (⟨D.σ x, hm⟩ : D.C.R)) / aevalOverSubalgebra D.C.R D.d0 1 := by
      rw [aevalOverSubalgebra_C, map_one, div_one]; exact e1
    rw [AlgHom.comp_apply, hP _ _ _ (by rw [map_one, norm_one]) e2, evalAlongAlgHom_C, map_one, div_one]
    show π _ = π z
    congr 1
    exact Subtype.ext hz.symm
  · have e1 : ((D.toCenterSubalgebraAdjoin f : centerSubalgebraSupAdjoin D.C D.d0) : Ω) = aevalOverSubalgebra D.C.R D.d0 (MvPolynomial.X i) / aevalOverSubalgebra D.C.R D.d0 1 := by
      rw [aevalOverSubalgebra_X, map_one, div_one]; exact D.embeddingOnPullback_apply_of_eq_gaussVars i f hf
    rw [AlgHom.comp_apply, hP _ _ _ (by rw [map_one, norm_one]) e1, evalAlongAlgHom_X, map_one, div_one]

end ExtensionData
end
end EvaluationAlongAlgHom
end Desingularization.LogResolution.AdditiveWords
