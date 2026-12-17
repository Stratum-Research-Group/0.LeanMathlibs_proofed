import Foliation.AllRanks.Global.Stages.IdealQuasiCoherence

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Up

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K))

theorem isGood_congr {C : Subalgebra k E} {P P' : Set E} (hspan : spanIn C P = spanIn C P')
    (hG : InvariantIdeals.IsFoliationGood K F C P) : InvariantIdeals.IsFoliationGood K F C P' := by
  have hT := LocalGoodness.tsharp_congr (K := K) (F := F) hspan
  obtain ⟨⟨hfree, hfin, hrk⟩, hpg2⟩ := hG
  refine ⟨?_, ?_⟩
  · show Module.Free C (InvariantIdeals.foliationLogDerivations K F C P') ∧ Module.Finite C (InvariantIdeals.foliationLogDerivations K F C P') ∧
      Module.finrank C (InvariantIdeals.foliationLogDerivations K F C P') = Module.finrank K F
    rw [← hT]; exact ⟨hfree, hfin, hrk⟩
  · intro μ hμ
    have hPsub : P ⊆ spanIn C P' := by
      rw [← hspan]; exact fun x hx => Submodule.subset_span hx
    have := hpg2 μ (LocalGoodness.isDivisorialCenteredOver_of_span hPsub hμ)
    show InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn C) μ ⊆
      InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn C) μ) (InvariantIdeals.derivationExtensions K F C (InvariantIdeals.foliationLogDerivations K F C P'))
    rw [← hT]; exact this

theorem goodPP1_of_etale_le [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (hK : Algebra.IsAlgebraic K E)
    (X : Model k K) (π : IdealSheaf k K) (hXv : IsNormalVariety X) (hπ : IsCoherentIdeal X π) {C C' : Subalgebra k E}
    (hfg : C.FG) (hnorm : ∀ x ∈ InvariantIdeals.fractionFieldIn C, IsIntegral C x → x ∈ C) (hKC : K ≤ InvariantIdeals.fractionFieldIn C)
    (hCX : ∀ Q : Ideal C, Q.IsPrime → ∃ R ∈ X, LiesOverPoint K C Q R) (hEt : InvariantIdeals.IsEtaleOver C C')
    (hG : goodFnOfIsGood K F X π C) : goodFnOfIsGood K F X π C' := by
  have hPC : idealOnChart K X π C ⊆ C := fun x hx => hx.1
  have h10 := InvariantIdeals.logDerivationsEtaleBaseChange k E K hK F C C' (idealOnChart K X π C) hfg hKC hPC hEt
  obtain ⟨⟨hfree, hfin, hrk⟩, hpg2⟩ := hG
  have g1 := h10.2.1 (Module.finrank K F) ⟨hfree, hfin, hrk⟩
  have hT : InvariantIdeals.foliationLogDerivationExtensions K F C (idealOnChart K X π C) ⊆ InvariantIdeals.foliationLogDerivationExtensions K F C' (idealOnChart K X π C) := by
    rw [h10.1]
    intro θ hθ
    exact ⟨1, fun _ => 1, fun _ => θ, fun _ => C'.one_mem, fun _ => hθ, by simp⟩
  have g2 := InvariantIdeals.latticesInValuationSpans_of_le K hK F C C' (idealOnChart K X π C) hEt.1 hfg hnorm hKC hPC hpg2 hT
  exact isGood_congr K F (spanIn_idealOnChart_eq_of_le K X π hXv hπ hEt.1 hCX) ⟨g1, g2⟩

end Up

end Foliation.AllRanks.Global.Stages
