import Foliation.AllRanks.Global.FieldCriterion.FieldCriterionFromInputs
import Foliation.AllRanks.Global.LocalGoodness.PiGeneratorsAway

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_ne_zero_mem_piGens_of_isChart {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K}
    {π : IdealSheaf k K} (hS : FoliationSetting K F X π) (ff : FrameData K F X π) {Sg : Model k K} (hV : ff.IsFrameOpen Sg)
    {A : Subalgebra k K} (hAc : IsAffineChart A) (hAS : spec A ⊆ Sg) : ∃ f ∈ piGens K X π A, f ≠ 0 := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨S, hSA, hSgen⟩ := piGens_coherent hS ff hV hAc hAS

  have hR : Desingularization.LogRegularModels.localizationAt A (⊥ : Ideal A) ∈ spec A := ⟨⊥, Ideal.isPrime_bot, rfl⟩
  obtain ⟨R₀, hR₀, hdom⟩ := exists_dominated_of_isFrameOpen ff hV _ (hAS hR)

  have hX : IsNormalVariety X := hS.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := hS.2.2.2.2.2.2.1
  obtain ⟨⟨s, -, -, hsch, hXeq⟩, -⟩ := hX
  have hR₀' := hR₀
  rw [hXeq] at hR₀'
  obtain ⟨A₀, hA₀, hR₀A₀⟩ := Set.mem_iUnion₂.1 hR₀'
  have hA₀X : spec A₀ ⊆ X := by
    rw [hXeq]; exact Set.subset_biUnion_of_mem hA₀
  obtain ⟨S₀, -, -, ⟨f, hfS₀, hf0⟩, hS₀gen⟩ := hπ A₀ (hsch A₀ hA₀) hA₀X
  have hfπ : f ∈ π R₀ := by rw [hS₀gen R₀ hR₀A₀]; exact Submodule.subset_span hfS₀
  have hfpull : f ∈ pullback X π (Desingularization.LogRegularModels.localizationAt A (⊥ : Ideal A)) :=
    Submodule.subset_span ⟨R₀, hR₀, hdom, hfπ⟩
  rw [hSgen _ hR] at hfpull
  by_contra hne
  have hS0 : ∀ t ∈ S, t = 0 := by
    intro t ht
    by_contra ht0
    exact hne ⟨((t : K) : E),
      ⟨t, hSA ht, fun R hR' => by rw [hSgen R hR']; exact Submodule.subset_span ht, rfl⟩,
      fun h0 => ht0 (Subtype.val_injective (by simpa using h0))⟩
  have hspan : Submodule.span (Desingularization.LogRegularModels.localizationAt A (⊥ : Ideal A)) S = ⊥ := by
    rw [Submodule.span_eq_bot]; exact hS0
  have : f ∈ (Submodule.span (Desingularization.LogRegularModels.localizationAt A (⊥ : Ideal A)) S : Set K) := hfpull
  rw [hspan] at this
  exact hf0 (by simpa using this)

theorem piSectionNonzero (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) : PiSectionNonzero K F X π := by
  intro hS ff Sg La A h hL hA
  exact exists_ne_zero_mem_piGens_of_isChart hS ff hL.1 hA.1 hA.2.1

end Foliation.AllRanks.Global.FieldCriterion
