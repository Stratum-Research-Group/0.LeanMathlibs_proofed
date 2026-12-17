import Foliation.AllRanks.Global.InvariantIdeals.DerivationConjugation
import Foliation.AllRanks.Global.LocalGoodness.GoodStarCongruence

universe u

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem icl_congr_of_spanIn_eq {C : Subalgebra k E} {S S' : Set E} (h : spanIn C S = spanIn C S') : Desingularization.LogRegularModels.integralClosureIdeal C S = Desingularization.LogRegularModels.integralClosureIdeal C S' := by
  have h' : Submodule.span C S = Submodule.span C S' := SetLike.coe_injective h
  unfold Desingularization.LogRegularModels.integralClosureIdeal
  rw [h']

theorem foliationLogDerivationExtensions_congr (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) {C : Subalgebra k E}
    {P P' : Set E} (h : spanIn C P = spanIn C P') : foliationLogDerivationExtensions K F C P = foliationLogDerivationExtensions K F C P' := by
  unfold foliationLogDerivationExtensions
  rw [LocalGoodness.tsharp_congr (K := K) (F := F) h]

theorem isIntegralClosureStable_congr (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) {C : Subalgebra k E}
    {P P' I I' : Set E} (hP : spanIn C P = spanIn C P') (hI : spanIn C I = spanIn C I')
    (hS : IsIntegralClosureStable K F C P I) : IsIntegralClosureStable K F C P' I' := by
  intro θ hθ x hx hxi
  rw [← foliationLogDerivationExtensions_congr K F hP] at hθ
  rw [← icl_congr_of_spanIn_eq hI] at hxi ⊢
  exact hS θ hθ x hx hxi

theorem spanIn_congr_of_le {A A'' : Subalgebra k E} {P P' : Set E} (h : spanIn A P = spanIn A P') (hle : A ≤ A'') :
    spanIn A'' P = spanIn A'' P' := by
  have key : ∀ {Q Q' : Set E}, spanIn A Q = spanIn A Q' → spanIn A'' Q ⊆ spanIn A'' Q' := by
    intro Q Q' hQ z hz
    change z ∈ Submodule.span A'' Q at hz
    change z ∈ Submodule.span A'' Q'
    refine (Submodule.span_le.2 ?_) hz
    intro q hq
    have h1 : q ∈ spanIn A Q' := by rw [← hQ]; exact Submodule.subset_span hq
    exact spanIn_mono_ring hle h1
  exact Set.Subset.antisymm (key h) (key h.symm)

theorem fractionFieldIn_map (σ : E ≃ₐ[k] E) (C : Subalgebra k E) :
    fractionFieldIn (C.map σ.toAlgHom) = (fractionFieldIn C).map σ.toAlgHom := by
  unfold fractionFieldIn
  rw [IntermediateField.adjoin_map]
  rfl

end Foliation.AllRanks.Global.InvariantIdeals
