import Foliation.AllRanks.Global.LocalGoodness.ChangeOfTrivialization
import Foliation.AllRanks.Global.LocalGoodness.LogTangentLocalisation

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

attribute [local instance] algebraAway

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem tsharpLocalToGlobal (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) : TsharpLocalToGlobal K F := by
  intro hk hKE C P hfg hKC hPC hcov
  let t : Set C := {g | (g : E) ≠ 0 ∧
    Module.Free (InvariantIdeals.awayIn C g) (InvariantIdeals.foliationLogDerivations K F (InvariantIdeals.awayIn C g) P) ∧
    Module.Finite (InvariantIdeals.awayIn C g) (InvariantIdeals.foliationLogDerivations K F (InvariantIdeals.awayIn C g) P)}
  have ht : Ideal.span t = ⊤ := by
    by_contra hne
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨g, hgQ, hfr, hfn⟩ := hcov Q hQ.isPrime
    have hg0 : (g : E) ≠ 0 := by
      intro h0
      apply hgQ
      have : g = 0 := Subtype.ext h0
      rw [this]; exact Q.zero_mem
    exact hgQ (hle (Ideal.subset_span ⟨hg0, hfr, hfn⟩))
  have hKC' : ∀ g : C, K ≤ InvariantIdeals.fractionFieldIn (InvariantIdeals.awayIn C g) := fun g x hx ↦
    IntermediateField.adjoin_le_iff.2 (fun y hy ↦ IntermediateField.subset_adjoin _ _ (KummerCharts.le_awayIn C g hy))
      (hKC x hx)
  haveI hloc : ∀ g : t, IsLocalization.Away g.val (InvariantIdeals.awayIn C (g.val : E)) := fun g ↦
    isLocalization_awayIn C g.val.2 g.2.1
  haveI hlm : ∀ g : t, IsLocalizedModule (Submonoid.powers g.val)
      (tsharpInclusionAway K F C g.val.2 g.2.1 hPC) := fun g ↦
    isLocalizedModule_tsharpInclusionAway K F C hfg g.val.2 g.2.1 hPC
  have hfree : ∀ g : t, Module.Free (InvariantIdeals.awayIn C (g.val : E)) (logDerivationExtensionSubmodule K F (InvariantIdeals.awayIn C (g.val : E)) P) := fun g ↦
    haveI := g.2.2.1
    Module.Free.of_equiv (restrictLinearEquiv K hKE F (InvariantIdeals.awayIn C (g.val : E)) P (hKC' g.val)).symm
  have hfin : ∀ g : t, Module.Finite (InvariantIdeals.awayIn C (g.val : E)) (logDerivationExtensionSubmodule K F (InvariantIdeals.awayIn C (g.val : E)) P) := fun g ↦
    haveI := g.2.2.2
    Module.Finite.equiv (restrictLinearEquiv K hKE F (InvariantIdeals.awayIn C (g.val : E)) P (hKC' g.val)).symm
  obtain ⟨hF, hPr⟩ := Foliation.AllRanks.Global.LocalGoodness.finite_and_projective_of_free_of_span_eq_top (M := logDerivationExtensionSubmodule K F C P) t ht
    (Rₚ := fun g : t ↦ InvariantIdeals.awayIn C (g.val : E)) (Mₚ := fun g : t ↦ logDerivationExtensionSubmodule K F (InvariantIdeals.awayIn C (g.val : E)) P)
    (fun g ↦ tsharpInclusionAway K F C g.val.2 g.2.1 hPC) hfree hfin
  exact ⟨Module.Projective.of_equiv (restrictLinearEquiv K hKE F C P hKC), Module.Finite.equiv (restrictLinearEquiv K hKE F C P hKC)⟩

theorem goodStarIndepOfTrivialisation_of_finerCover_etaleDescent_kummerData {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K}
    {π : IdealSheaf k K} (hg1 : GoodStarFinerCover K F X π) (hg2 : GoodStarEtaleDescent K F X π) (hKD : TrivializedAffineKummerData K F X π) :
    GoodStarIndepOfTrivialisation K F X π :=
  goodStarIndepOfTrivialisation_of_finerCover_etaleDescent_kummerData_localToGlobal hg1 hg2 hKD (tsharpLocalToGlobal K F)

end Foliation.AllRanks.Global.LocalGoodness
