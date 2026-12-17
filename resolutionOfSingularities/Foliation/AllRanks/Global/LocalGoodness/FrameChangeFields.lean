import Foliation.AllRanks.Global.LocalGoodness.ListedPieceBasics
import Foliation.AllRanks.Global.LocalGoodness.ListNonVacuity
import Foliation.AllRanks.Global.KummerCharts.KummerChartAdmissibleCover
import Foliation.AllRanks.Local.Uniformization.EveryValuation

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

namespace FrameData

theorem rootDegree_pos (ff : FrameData K F X π) : 0 < ff.rootDegree := ff.isStronglyVeryGood_atCenter.1.1.1

theorem roots_pow (ff : FrameData K F X π) (i : Fin ff.numEquations) : ff.roots i ^ ff.rootDegree = ((ff.equations i : K) : E) := ff.isStronglyVeryGood_atCenter.1.1.2.2.1 i

theorem localPiGenerator_ne_zero (ff : FrameData K F X π) : ff.fπ ≠ 0 := by
  obtain ⟨J, -, -, -, hW⟩ := ff.isNormalizedBlowupModel
  obtain ⟨g, hg, hgs⟩ := hW ff.ξ ff.hξ
  intro h0
  have h1 : g ∈ spanIn ff.ξ {g} := Submodule.subset_span rfl
  rw [← hgs, ff.hfπ, h0] at h1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  exact hg (by rw [← ha, smul_zero])

theorem roots_ne_zero (ff : FrameData K F X π) (i : Fin ff.numEquations) : ff.roots i ≠ 0 := by
  obtain ⟨a, ha, hM⟩ := ff.isStronglyVeryGood_atCenter.2
  obtain ⟨M, hMm⟩ := Ideal.exists_maximal (kummerNormalization K (Statement.mapToExtension K ff.ξ) ff.roots ff.rootDegree)
  obtain ⟨w, -, -, hw⟩ := hM M hMm
  intro h0
  have hf : ((ff.fπ : K) : E) ≠ 0 := fun h => ff.localPiGenerator_ne_zero (Subtype.ext h)
  apply hf
  rw [hw, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, zero_pow (ha i).ne']), mul_zero]

theorem equations_ne_zero (ff : FrameData K F X π) (i : Fin ff.numEquations) : ff.equations i ≠ 0 := by
  intro h0
  have := ff.roots_pow i
  rw [h0] at this
  exact pow_ne_zero _ (ff.roots_ne_zero i) (by simpa using this)

end FrameData

theorem isDivisorZeroAt_principalDivisor_of_isUnitIn {R : Subalgebra k K} {g : K} (hg : IsUnitIn R g) : IsDivisorZeroAt (principalDivisor g) R := by
  unfold IsDivisorZeroAt principalDivisor spanIn
  have : Submodule.span R {g} = Submodule.span R {(1 : K)} := by
    apply le_antisymm
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.mem_span_singleton.2 ⟨⟨g, hg.1⟩, by rw [Subalgebra.smul_def]; simp⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.mem_span_singleton.2 ⟨⟨g⁻¹, hg.2.2⟩, by
        rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hg.2.1⟩
  rw [this]

theorem kummerField_le_of_roots (K : IntermediateField k E) {r' r₁ t t₁ : ℕ} (G : Fin r' → E) (m : ℕ) (n : Fin r' → E)
    (hn : ∀ i, n i ^ m = G i) (hn0 : ∀ i, n i ≠ 0) (h : Fin t → E) (e : Fin t → ℕ) (G₁ : Fin r₁ → E) (m₁ : ℕ)
    (h₁ : Fin t₁ → E) (e₁ : Fin t₁ → ℕ) (hh : ∀ a, ∃ b, h b = h₁ a ∧ e b = e₁ a)
    (hG : ∀ i, (∃ b, h b = G₁ i ∧ e b = m₁) ∨ (∃ i' b, h b = G₁ i ^ m / G i' ^ m₁ ∧ e b = m * m₁)) :
    KummerCharts.kummerField K G₁ m₁ h₁ e₁ ≤ KummerCharts.kummerField K G m h e := by
  have key : KummerCharts.kummerExtension K G₁ m₁ h₁ e₁ ≤ KummerCharts.kummerExtension K G m h e := by
    rw [KummerCharts.kummerExtension, IntermediateField.adjoin_le_iff]
    rintro x (⟨i, hx⟩ | ⟨a, hx⟩)
    · rcases hG i with ⟨b, hb, heb⟩ | ⟨i', b, hb, heb⟩
      · exact KummerCharts.equationRoot_mem_kummerExtension K G m h e b (by rw [heb, hb]; exact hx)
      · have hz : (x / n i') ^ e b = h b := by
          rw [heb, hb, ← hx, ← hn i', div_pow, ← pow_mul, ← pow_mul, mul_comm m₁ m]
        have hz' := KummerCharts.equationRoot_mem_kummerExtension K G m h e b hz
        have hn' := KummerCharts.frameRoot_mem_kummerExtension K G m h e i' (hn i')
        have hx' : x = x / n i' * n i' := (div_mul_cancel₀ x (hn0 i')).symm
        rw [hx']
        exact mul_mem hz' hn'
    · obtain ⟨b, hb, heb⟩ := hh a
      exact KummerCharts.equationRoot_mem_kummerExtension K G m h e b (by rw [heb, hb]; exact hx)
  exact fun x hx => key hx

end Foliation.AllRanks.Global.LocalGoodness
