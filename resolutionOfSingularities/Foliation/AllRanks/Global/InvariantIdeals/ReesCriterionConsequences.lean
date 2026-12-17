import Foliation.AllRanks.Global.InvariantIdeals.FinerAdmissibleCovers
import Foliation.Curves.GlobalStep.ChaseIntoNormalSubring

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification

section Rc

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem normalizationIn_eq_of_isIntegral {B₁ B₂ : Subalgebra k E} (F : IntermediateField k E) (h : B₁ ≤ B₂)
    (hint : ∀ y ∈ B₂, IsIntegral B₁ y) : normalizationIn B₁ F = normalizationIn B₂ F := by
  apply le_antisymm
  · intro x hx
    exact Algebra.mem_inf.2 ⟨isIntegral_mono_subalgebra h (isIntegral_of_mem_normalizationIn hx), mem_field_of_mem_normalizationIn hx⟩
  · intro x hx
    exact Algebra.mem_inf.2 ⟨isIntegral_trans_subalgebra B₁ B₂ hint (isIntegral_of_mem_normalizationIn hx), mem_field_of_mem_normalizationIn hx⟩

theorem pow_div_mem_blowupChart (C : Subalgebra k E) (I : Set E) (a : E) :
    ∀ j : ℕ, ∀ z ∈ Submodule.span C I ^ j, z / a ^ j ∈ blowupChart C I a := by
  intro j
  induction j with
  | zero =>
    intro z hz
    rw [pow_zero, Submodule.mem_one] at hz
    obtain ⟨c, rfl⟩ := hz
    rw [pow_zero, div_one]
    exact le_blowupChart C I a c.2
  | succ j ih =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz (fun u hu v hv => ?_) (fun u v hu hv => ?_)
    · rw [pow_succ, ← div_mul_div_comm]
      exact Subalgebra.mul_mem _ (ih u hu) (div_mem_blowupChart C I a hv)
    · rw [add_div]; exact Subalgebra.add_mem _ hu hv

def integralClosureIdeal (C : Subalgebra k E) (I : Set E) : Set E := {y | y ∈ C ∧ y ∈ Desingularization.LogRegularModels.integralClosureIdeal C I}

theorem normalizedBlowupChart_integralClosureIdeal [Desingularization.PerfectBaseField k] (C : Subalgebra k E) (I : Set E) (hI : I ⊆ C) (a : E)
    (ha : a ∈ spanIn C I) : normalizedBlowupChart C (integralClosureIdeal C I) a = normalizedBlowupChart C I a := by
  have hIJ : I ⊆ integralClosureIdeal C I := fun x hx => ⟨hI hx, (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span hx)⟩
  have hle : blowupChart C I a ≤ blowupChart C (integralClosureIdeal C I) a := by
    apply Algebra.adjoin_le
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact le_blowupChart _ _ _ hz
    · exact Algebra.subset_adjoin (Or.inr ⟨x, hIJ hx, rfl⟩)
  have hint : ∀ y ∈ blowupChart C (integralClosureIdeal C I) a, IsIntegral (blowupChart C I a) y := by
    have hle2 : blowupChart C (integralClosureIdeal C I) a ≤ normalizationIn (blowupChart C I a) (fractionFieldIn (blowupChart C I a)) := by
      apply Algebra.adjoin_le
      rintro z (hz | ⟨x, hx, rfl⟩)
      · exact le_normalizationIn _ _ le_rfl (le_blowupChart C I a hz)
      · refine Algebra.mem_inf.2 ⟨?_, ?_⟩
        · exact Curves.GlobalStep.isIntegral_div_of_mem_icl (le_blowupChart C I a) (fun y hy => div_mem_blowupChart C I a (Submodule.subset_span hy))
            x hx.2
        · rw [fractionFieldIn_blowupChart C I hI a ha]
          show x / a ∈ fractionFieldIn C
          exact div_mem (mem_fractionFieldIn_of_mem C hx.1) (mem_fractionFieldIn_of_mem C (spanIn_sub C hI ha))
    exact fun y hy => isIntegral_of_mem_normalizationIn (hle2 hy)
  unfold normalizedBlowupChart
  exact (normalizationIn_eq_of_isIntegral (fractionFieldIn C) hle hint).symm

theorem integralClosureIdeal_subset (C : Subalgebra k E) (I : Set E) : integralClosureIdeal C I ⊆ C := fun _ h => h.1

theorem isIdealSpanStable_integralClosureIdeal [Desingularization.PerfectBaseField k] (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (C : Subalgebra k E) (P I : Set E) (hS : IsIntegralClosureStable K F C P I) : IsIdealSpanStable K F C P (integralClosureIdeal C I) := by
  have hIcl := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  have hsp : ∀ z ∈ spanIn C (integralClosureIdeal C I), z ∈ integralClosureIdeal C I := by
    intro z hz
    refine ⟨spanIn_sub C (integralClosureIdeal_subset C I) hz, ?_⟩
    have : z ∈ spanIn C (Desingularization.LogRegularModels.integralClosureIdeal C I) := by
      change z ∈ Submodule.span C (integralClosureIdeal C I) at hz
      show z ∈ Submodule.span C (Desingularization.LogRegularModels.integralClosureIdeal C I)
      exact Submodule.span_mono (by intro y hy; exact hy.2) hz
    rw [hIcl.span.1] at this
    exact this
  intro θ hθ z hz
  have hθC := ((mem_foliationLogDerivationExtensions_iff K F C P θ).1 hθ).2.1
  obtain ⟨hzC, hzi⟩ := hsp z hz
  exact Submodule.subset_span (show θ z ∈ integralClosureIdeal C I from ⟨hθC z hzC, hS θ hθ z hzC hzi⟩)

theorem isReesValuation_integralClosureIdeal [Desingularization.PerfectBaseField k] (C : Subalgebra k E) (I : Set E) (hI : I ⊆ C)
    (μ : AddValuation (fractionFieldIn C) (WithTop ℤ)) (hμ : IsReesValuation C I μ) : IsReesValuation C (integralClosureIdeal C I) μ := by
  obtain ⟨hdiv, a, ha, ha0, hrest⟩ := hμ
  have ha' : a ∈ spanIn C (integralClosureIdeal C I) := by
    change a ∈ Submodule.span C I at ha
    change a ∈ Submodule.span C (integralClosureIdeal C I)
    exact Submodule.span_mono (fun x hx => (show x ∈ integralClosureIdeal C I from ⟨hI hx, (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span hx)⟩)) ha
  refine ⟨hdiv, a, ha', ha0, ?_⟩
  rw [normalizedBlowupChart_integralClosureIdeal C I hI a ha]
  exact hrest

theorem mem_valuationLogDerivations_of_isIntegralClosureStable [CharZero k] [Desingularization.PerfectBaseField k] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (hfg : C.FG) (P I : Set E) (hI : I ⊆ C)
    (hS : IsIntegralClosureStable K F C P I) (μ : AddValuation (fractionFieldIn C) (WithTop ℤ)) (hμ : IsReesValuation C I μ) :
    foliationLogDerivationExtensions K F C P ⊆ valuationLogDerivations (fractionFieldIn C) μ :=
  mem_valuationLogDerivations_of_isReesValuation K F C hfg P (integralClosureIdeal C I) (integralClosureIdeal_subset C I) (isIdealSpanStable_integralClosureIdeal K F C P I hS) μ
    (isReesValuation_integralClosureIdeal C I hI μ hμ)

theorem isReesValuation_idealPowSet (C : Subalgebra k E) (I : Set E) (hI : I ⊆ C) (N : ℕ) (hN : 0 < N)
    (μ : AddValuation (fractionFieldIn C) (WithTop ℤ)) (hμ : IsReesValuation C I μ) : IsReesValuation C (idealPowSet C I N) μ := by
  obtain ⟨hdiv, a, ha, ha0, Q, hQ, hQh, haQ, hO⟩ := hμ
  have haN : a ^ N ∈ spanIn C (idealPowSet C I N) := by
    change a ^ N ∈ Submodule.span C (idealPowSet C I N)
    apply Submodule.subset_span
    exact Submodule.pow_mem_pow _ ha N
  have hpowC : idealPowSet C I N ⊆ C := idealPowSet_sub C hI N
  have hle : blowupChart C (idealPowSet C I N) (a ^ N) ≤ blowupChart C I a := by
    apply Algebra.adjoin_le
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact le_blowupChart C I a hz
    · exact pow_div_mem_blowupChart C I a N x hx
  have hint : ∀ y ∈ blowupChart C I a, IsIntegral (blowupChart C (idealPowSet C I N) (a ^ N)) y := by
    have hle2 : blowupChart C I a ≤ (integralClosure (blowupChart C (idealPowSet C I N) (a ^ N)) E).restrictScalars k := by
      apply Algebra.adjoin_le
      rintro z (hz | ⟨x, hx, rfl⟩)
      · show IsIntegral _ z
        exact isIntegral_algebraMap (x := (⟨z, le_blowupChart _ _ _ hz⟩ : blowupChart C (idealPowSet C I N) (a ^ N)))
      · show IsIntegral _ (x / a)
        apply IsIntegral.of_pow hN
        have hm : (x / a) ^ N ∈ blowupChart C (idealPowSet C I N) (a ^ N) := by
          rw [div_pow]
          exact Algebra.subset_adjoin (Or.inr ⟨x ^ N, Submodule.pow_mem_pow _ (Submodule.subset_span hx) N, rfl⟩)
        exact isIntegral_algebraMap (x := (⟨_, hm⟩ : blowupChart C (idealPowSet C I N) (a ^ N)))
    exact fun y hy => hle2 hy
  have heq : normalizedBlowupChart C (idealPowSet C I N) (a ^ N) = normalizedBlowupChart C I a := normalizationIn_eq_of_isIntegral (fractionFieldIn C) hle hint
  refine ⟨hdiv, a ^ N, haN, pow_ne_zero N ha0, ?_⟩
  rw [heq]
  refine ⟨Q, hQ, hQh, fun y hy => ?_, hO⟩
  have haN' : (⟨a, le_normalizedBlowupChart C I hI a ha (spanIn_sub C hI ha)⟩ : normalizedBlowupChart C I a) ∈ Q := haQ _ rfl
  have : y = (⟨a, le_normalizedBlowupChart C I hI a ha (spanIn_sub C hI ha)⟩ : normalizedBlowupChart C I a) ^ N := Subtype.ext (by simp [hy])
  rw [this]
  exact Q.pow_mem_of_mem haN' N hN

end Rc

section Crit

open Statement.CompleteModels

def ReesValuativeCriterion : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (C : Subalgebra k E), C.FG → (∀ x ∈ fractionFieldIn C, IsIntegral C x → x ∈ C) →
  ∀ I : Set E, I ⊆ C → (∃ g ∈ I, g ≠ 0) → ∀ y ∈ C,
    (∀ μ : AddValuation (fractionFieldIn C) (WithTop ℤ), IsReesValuation C I μ →
      ∃ g ∈ I, ∃ (hg : g ∈ fractionFieldIn C) (hy : y ∈ fractionFieldIn C), μ ⟨g, hg⟩ ≤ μ ⟨y, hy⟩) →
    y ∈ Desingularization.LogRegularModels.integralClosureIdeal C I

end Crit

end Foliation.AllRanks.Global.InvariantIdeals
