import Foliation.AllRanks.Global.Stages.InvariantSubringsCommonBasicOpen
import Foliation.AllRanks.Global.FieldCriterion.DecompositionRingEtale

noncomputable section

set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.Stages.QuotientChart

open Desingularization.LogRegularModels Compat.Torification Stages FieldCriterion Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section R

variable (K : IntermediateField k E) (Ω : IntermediateField K E) (A : Subalgebra k E)

theorem le_integralClosureInField (hAK : A ≤ K.toSubalgebra) : A ≤ integralClosureInField A Ω := fun a ha =>
  mem_integralClosureInField.2 ⟨isIntegral_algebraMap (R := A) (A := E) (x := ⟨a, ha⟩), Ω.algebraMap_mem (⟨a, hAK ha⟩ : K)⟩

theorem mem_integralClosureInField_of_isIntegral (hAK : A ≤ K.toSubalgebra) {y : E} (hyΩ : y ∈ Ω) (hy : IsIntegral (integralClosureInField A Ω) y) :
    y ∈ integralClosureInField A Ω :=
  mem_integralClosureInField.2 ⟨FieldCriterion.isIntegral_trans_subalgebra (le_integralClosureInField K Ω A hAK) (fun c hc => (mem_integralClosureInField.1 hc).1) hy, hyΩ⟩

theorem mem_of_mem_integralClosureInField : ∀ y ∈ integralClosureInField A Ω, y ∈ Ω := fun _ hy => (mem_integralClosureInField.1 hy).2

theorem aut_apply_mem_integralClosureInField [Normal K Ω] (hAK : A ≤ K.toSubalgebra) (σ : E ≃ₐ[K] E) : ∀ y ∈ integralClosureInField A Ω, σ y ∈ integralClosureInField A Ω :=
  fun _ hy => algEquiv_apply_mem_integralClosureInField hAK σ hy

theorem mem_locAt_integralClosureInField_of_isIntegral (hAK : A ≤ K.toSubalgebra) {P : Ideal (integralClosureInField A Ω)} (hP : P.IsPrime) {y : E} (hyΩ : y ∈ Ω)
    (hy : IsIntegral (localizationAt (integralClosureInField A Ω) P) y) : y ∈ localizationAt (integralClosureInField A Ω) P :=
  mem_locAt_of_isIntegral (integralClosureInField A Ω) P hP (Ω.restrictScalars k).toSubalgebra (fun y hy => mem_of_mem_integralClosureInField K Ω A y hy)
    (fun y hy h => mem_integralClosureInField_of_isIntegral K Ω A hAK hy h) hyΩ hy

theorem normE_le_locAt_integralClosureInField (hAK : A ≤ K.toSubalgebra) {P : Ideal (integralClosureInField A Ω)} (hP : P.IsPrime) {C : Subalgebra k E}
    (hCV : C ≤ localizationAt (integralClosureInField A Ω) P) (hCΩ : ∀ c ∈ C, c ∈ Ω) : normE C ≤ localizationAt (integralClosureInField A Ω) P := by
  intro y hy
  have hint : IsIntegral C y := hy.1
  have hyΩ : y ∈ Ω := by
    have hle : IntermediateField.adjoin k (C : Set E) ≤ Ω.restrictScalars k :=
      IntermediateField.adjoin_le_iff.2 (fun c hc => hCΩ c hc)
    exact hle hy.2
  exact mem_locAt_integralClosureInField_of_isIntegral K Ω A hAK hP hyΩ (FieldCriterion.isIntegral_of_subalgebra_le hCV hint)

theorem fixingSubgroup_normal_in_decomposition [Normal K Ω] (hAK : A ≤ K.toSubalgebra) {P : Ideal (integralClosureInField A Ω)} (hP : P.IsPrime)
    (hres : ∀ y ∈ integralClosureInField A Ω, ∃ c : k, y - algebraMap k E c ∈ idealSet P)
    (B : Subalgebra k E) (hBV : B ≤ localizationAt (integralClosureInField A Ω) P) (hBΩ : ∀ b ∈ B, b ∈ Ω)
    (hs5 : ∀ σ : E ≃ₐ[K] E, ∀ P'' : Ideal (fibreProductNormalization K B B σ), P''.IsPrime → IsEtaleOverAt B (fibreProductNormalization K B B σ) (idealSet P''))
    {σ τ : E ≃ₐ[K] E} (hσ : σ ∈ decompositionSet K (integralClosureInField A Ω) (idealSet P)) (hτ : τ ∈ decompositionSet K (integralClosureInField A Ω) (idealSet P))
    (hτB : ∀ b ∈ B, τ b = b) : ∀ b ∈ B, τ (σ b) = σ b := by
  have hσV : ∀ y ∈ localizationAt (integralClosureInField A Ω) P, σ y ∈ localizationAt (integralClosureInField A Ω) P :=
    fun y hy => algEquiv_mem_localizationAt_of_stable hP σ (aut_apply_mem_integralClosureInField K Ω A hAK σ) hσ hy
  set C : Subalgebra k E := Algebra.adjoin k ((B : Set E) ∪ autImage K σ B) with hC
  have hCV : C ≤ localizationAt (integralClosureInField A Ω) P := by
    refine Algebra.adjoin_le (Set.union_subset (fun b hb => hBV hb) ?_)
    rintro _ ⟨b, hb, rfl⟩
    exact hσV _ (hBV hb)
  have hCΩ : ∀ c ∈ C, c ∈ Ω := by
    have : C ≤ (Ω.restrictScalars k).toSubalgebra := by
      refine Algebra.adjoin_le (Set.union_subset (fun b hb => hBΩ b hb) ?_)
      rintro _ ⟨b, hb, rfl⟩
      exact algEquiv_apply_mem_of_normal σ (hBΩ b hb)
    exact fun c hc => this hc
  have hFV : fibreProductNormalization K B B σ ≤ localizationAt (integralClosureInField A Ω) P := normE_le_locAt_integralClosureInField K Ω A hAK hP hCV hCΩ
  obtain ⟨-, g, hg, hgP, hEt⟩ := hs5 σ (maximalIdealComapOfLocAt P hP (fibreProductNormalization K B B σ) hFV) (traceIdeal_isPrime P hP _ hFV)
  have hgN : g ∉ nonUnits (localizationAt (integralClosureInField A Ω) P) := fun h1 => hgP ((mem_idealSet_traceIdeal_iff P hP _ hFV g).2 ⟨hg, h1⟩)
  have hgV : g⁻¹ ∈ localizationAt (integralClosureInField A Ω) P := (inv_mem_of_not_mem_nonUnits (hFV hg) hgN).2
  have hSV : awayE (fibreProductNormalization K B B σ) g ≤ localizationAt (integralClosureInField A Ω) P := CentreLocus.awayE_le_of_inv_mem hFV hgV
  have hfix := eq_self_on_isEtaleOver_of_decomposition hEt P hP hres τ (aut_apply_mem_integralClosureInField K Ω A hAK τ) hτ hτB hSV
  intro b hb
  have h1 : σ b ∈ fibreProductNormalization K B B σ := subalgebra_le_normE C (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))
  exact hfix _ (subalgebra_le_awayE _ _ h1)

end R

end Foliation.AllRanks.Global.Stages.QuotientChart
