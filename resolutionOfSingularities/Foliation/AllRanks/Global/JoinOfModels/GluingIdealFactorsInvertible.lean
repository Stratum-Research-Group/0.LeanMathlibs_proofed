import Foliation.AllRanks.Global.JoinOfModels.AdmissibleGluingChoices
import Foliation.AllRanks.Global.FoliationFreePatching.SeeingPresentations
import Foliation.Curves.GlobalStep.PrincipalPullbackLemmas
import Foliation.Curves.GlobalStep.GluedModelDominatesSides

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section

section gen
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem principal_pull_oneIdeal {W : Model k K} {R : Subalgebra k K} (h : ∃ R₀ ∈ W, Dominates R R₀) :
    IsPrincipalAt (pullback W oneIdeal) R := by
  obtain ⟨R₀, hR₀, hd⟩ := h
  refine ⟨1, ?_⟩
  show ((Submodule.span R _ : Submodule R K) : Set K) = ((Submodule.span R {(1 : K)} : Submodule R K) : Set K)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨R₁, -, hd₁, hf⟩
    have hfR : f ∈ R := hd₁.1 hf
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨f, hfR⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨R₀, hR₀, hd, R₀.one_mem⟩

theorem principal_pull_idealListProd {W : Model k K} (hW : IsNormalVariety W) {R₀ R : Subalgebra k K} (hR₀ : R₀ ∈ W) (hRl : IsLocalSubalgebra R)
    (hd : Dominates R R₀) : ∀ l : List (IdealSheaf k K), (∀ I ∈ l, IsPrincipalAt (pullback W I) R) → IsPrincipalAt (pullback W (idealListProd l)) R
  | [], _ => principal_pull_oneIdeal ⟨R₀, hR₀, hd⟩
  | a :: l, h => by
    show IsPrincipalAt (pullback W (mulIdeal a (idealListProd l))) R
    exact principal_pull_mulIdeal_of_dominates hW hR₀ hRl hd (h a (List.mem_cons_self ..))
      (principal_pull_idealListProd hW hR₀ hRl hd l (fun I hI => h I (List.mem_cons_of_mem _ hI)))

theorem principal_pull_of_mem_of_principal_pull_idealListProd {W : Model k K} (hW : IsNormalVariety W) {y : Subalgebra k K} (hy : IsLocalSubalgebra y)
    (hdom : ∃ R ∈ W, Dominates y R) : ∀ (l : List (IdealSheaf k K)) (g : K), g ≠ 0 → pullback W (idealListProd l) y = spanIn y {g} →
    ∀ I ∈ l, ∃ a, a ≠ 0 ∧ pullback W I y = spanIn y {a}
  | [], _, _, _, I, hI => by simp at hI
  | a :: l, g, hg, h, I, hI => by
    have h' : pullback W (mulIdeal a (idealListProd l)) y = spanIn y {g} := h
    obtain ⟨⟨b, hb0, hb⟩, ⟨c, hc0, hc⟩⟩ := pull_factors_principal_of_pull_mulIdeal_principal hW hy hdom hg h'
    rcases List.mem_cons.1 hI with rfl | hI
    · exact ⟨b, hb0, hb⟩
    · exact principal_pull_of_mem_of_principal_pull_idealListProd hW hy hdom l c hc0 hc I hI

end gen

section main
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem mem_factors_gluingIdeal_iff {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (ch : GluingExponents) (I : IdealSheaf k K) :
    I ∈ [G.mixedIdealA ch, G.mixedIdealB ch, G.numeratorA ch, G.denominatorA ch, G.numeratorB ch, G.denominatorB ch] ++ List.ofFn (G.mixedMemberIdealA ch) ++ List.ofFn (G.mixedMemberIdealB ch) ↔
      I = G.mixedIdealA ch ∨ I = G.mixedIdealB ch ∨ I = G.numeratorA ch ∨ I = G.denominatorA ch ∨ I = G.numeratorB ch ∨ I = G.denominatorB ch ∨
        (∃ i, G.mixedMemberIdealA ch i = I) ∨ ∃ i, G.mixedMemberIdealB ch i = I := by
  simp only [List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil, or_false]
  tauto

theorem principal_pull_factor_gluingIdeal_of_mem_gluedModel {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (G : ListedPiecesGluingData W β) (ch : GluingExponents)
    (hJst : IsFrameSupportedIdeal W β (G.gluingIdeal ch)) {R : Subalgebra k K} (hR : R ∈ G.gluedModel ch) :
    ∀ I ∈ [G.mixedIdealA ch, G.mixedIdealB ch, G.numeratorA ch, G.denominatorA ch, G.numeratorB ch, G.denominatorB ch] ++ List.ofFn (G.mixedMemberIdealA ch) ++ List.ofFn (G.mixedMemberIdealB ch),
      ∃ a, a ≠ 0 ∧ pullback W I R = spanIn R {a} := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hv := (ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1
  obtain ⟨R₁, hR₁, hdy⟩ := hv.2.1.1 R hR
  obtain ⟨g, hg⟩ := hv.2.2.1 R hR
  have hg0 := ne_zero_of_pull_eq_spanIn_singleton hW hJst.1 hR₁ hdy hg
  exact principal_pull_of_mem_of_principal_pull_idealListProd hW (Seeing.isLocalSubalgebra_of_mem_isVariety hv.1 hR) ⟨R₁, hR₁, hdy⟩ _ g hg0 hg

end main

end

end Foliation.AllRanks.Global.JoinOfModels
