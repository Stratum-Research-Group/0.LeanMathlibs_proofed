import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltGaussPointNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TorusGaussNorm

theorem mem_and_eq_of_reflTransGen_openMove {PV PY : Type u} (D : MoveDictionary PV PY) (TTT : Set PV) (f : PV → ℝ)
    (hT : ∀ P P', P ∈ TTT → (D.tball P P' ∨ D.om P P') → P' ∈ TTT ∧ f P' = f P)
    {z z' : PY} (h : Relation.ReflTransGen D.omY z z') :
    ∀ P, P ∈ TTT → D.lies z P → ∀ P', D.lies z' P' → P' ∈ TTT ∧ f P' = f P := by
  induction h with
  | refl =>
    intro P hP hz P' hz'
    exact hT P P' hP (Or.inl (D.same_under _ _ _ hz hz'))
  | @tail z1 z2 _ hstep ih =>
    intro P hP hz P' hz'
    obtain ⟨Q, hQ⟩ := D.ex_under z1
    obtain ⟨hQT, hfQ⟩ := ih P hP hz Q hQ
    have hch := D.fwd _ _ _ _ hQ hstep hz'
    have key : ∀ Q', Relation.ReflTransGen (fun Q Q' => D.tball Q Q' ∨ D.om Q Q') Q Q' →
        Q' ∈ TTT ∧ f Q' = f Q := by
      intro Q' hQQ
      induction hQQ with
      | refl => exact ⟨hQT, rfl⟩
      | tail _ hs ih2 =>
        obtain ⟨h1, h2⟩ := ih2
        obtain ⟨h3, h4⟩ := hT _ _ h1 hs
        exact ⟨h3, h4.trans h2⟩
    obtain ⟨h1, h2⟩ := key P' hch
    exact ⟨h1, h2.trans hfQ⟩

end TorusGaussNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
