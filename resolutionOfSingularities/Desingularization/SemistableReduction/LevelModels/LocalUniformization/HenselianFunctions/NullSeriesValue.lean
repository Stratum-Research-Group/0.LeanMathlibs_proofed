import Mathlib
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
open Filter Topology
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {e : ℕ}

instance (priority := 50) instNonarchimedeanRing : NonarchimedeanRing Ω :=
  { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }

def monomialValue (σ : Fin e → Ω) (d : Fin e →₀ ℕ) : Ω := ∏ i, σ i ^ d i

theorem monomialValue_zero (σ : Fin e → Ω) : monomialValue σ 0 = 1 := by simp [monomialValue]

theorem monomialValue_add (σ : Fin e → Ω) (d d' : Fin e →₀ ℕ) :
    monomialValue σ (d + d') = monomialValue σ d * monomialValue σ d' := by
  simp only [monomialValue, Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

def IsNullSeriesValue (T : Subring Ω) (σ : Fin e → Ω) (y c₀ : Ω) : Prop :=
  ∃ c : (Fin e →₀ ℕ) → Ω, Tendsto c cofinite (𝓝 0) ∧ (∀ d, c d ∈ T) ∧ c 0 = c₀ ∧
    HasSum (fun d => c d * monomialValue σ d) y

variable {T : Subring Ω} {σ : Fin e → Ω}

theorem isNullSeriesValue_const {c : Ω} (hc : c ∈ T) : IsNullSeriesValue T σ c c := by
  classical
  refine ⟨fun d => if d = 0 then c else 0, ?_, fun d => ?_, by simp, ?_⟩
  · apply tendsto_nhds_of_eventually_eq
    refine Filter.eventually_cofinite.2
      ((Set.finite_singleton (0 : Fin e →₀ ℕ)).subset fun d hd => ?_)
    by_contra h
    exact hd (by simp [show d ≠ 0 from h])
  · show (if d = 0 then c else 0) ∈ T
    split_ifs
    · exact hc
    · exact T.zero_mem
  · have := hasSum_single (f := fun d : Fin e →₀ ℕ => (if d = 0 then c else 0) * monomialValue σ d) 0
      (fun d hd => by simp [hd])
    simpa [monomialValue_zero] using this

theorem isNullSeriesValue_add {y₁ y₂ c₁ c₂ : Ω} (h₁ : IsNullSeriesValue T σ y₁ c₁) (h₂ : IsNullSeriesValue T σ y₂ c₂) :
    IsNullSeriesValue T σ (y₁ + y₂) (c₁ + c₂) := by
  obtain ⟨a, ha, haT, ha0, has⟩ := h₁
  obtain ⟨b, hb, hbT, hb0, hbs⟩ := h₂
  refine ⟨fun d => a d + b d, by simpa using ha.add hb, fun d => T.add_mem (haT d) (hbT d),
    by simp [ha0, hb0], ?_⟩
  simpa [add_mul] using has.add hbs

theorem isNullSeriesValue_neg {y c : Ω} (h : IsNullSeriesValue T σ y c) : IsNullSeriesValue T σ (-y) (-c) := by
  obtain ⟨a, ha, haT, ha0, has⟩ := h
  refine ⟨fun d => -a d, by simpa using ha.neg, fun d => T.neg_mem (haT d), by simp [ha0], ?_⟩
  simpa [neg_mul] using has.neg

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
