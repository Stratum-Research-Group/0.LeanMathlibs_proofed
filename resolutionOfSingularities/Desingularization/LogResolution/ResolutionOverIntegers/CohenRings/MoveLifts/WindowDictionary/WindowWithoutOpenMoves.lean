import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
namespace MoveInvariantSeminorm

variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'}
  {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem tMove_openMoves_of_tMove_noMoves {V : PointSpace k K'} {T : IdealSheaf k K'} {P Q : UntiltPoint Vp k K' t}
    (h : IsMonomialRadiusMove X'.F (fun _ _ : UntiltPoint Vp k K' t => False) V T P Q) :
    IsMonomialRadiusMove X'.F (fun P Q : UntiltPoint Vp k K' t => IsMove none X' P Q true) V T P Q := by
  refine ⟨?_, h.2⟩
  rcases h.1 with h1 | h1
  · exact h1.elim
  · exact Or.inr h1

theorem tStable_noMoves_of_tStable_openMoves {V : PointSpace k K'} {T J : IdealSheaf k K'}
    (h : IsMonomialRadiusStable X'.F (fun P Q : UntiltPoint Vp k K' t => IsMove none X' P Q true) V T V J) :
    IsMonomialRadiusStable X'.F (fun _ _ : UntiltPoint Vp k K' t => False) V T V J :=
  ⟨h.1, h.2.1, h.2.2.1, fun P hP Q hPQ => h.2.2.2 P hP Q (tMove_openMoves_of_tMove_noMoves hPQ)⟩

theorem tStable_openMoves_of_tStable_noMoves {V : PointSpace k K'} {T J : IdealSheaf k K'}
    (hInv : ∀ J, IsCoherentIdeal V J → X'.F.G.IsHomogeneousIdeal V J → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) X'.F V, ∀ Q, IsMove none X' P Q true →
      untiltIdealNorm V J Q = untiltIdealNorm V J P)
    (h : IsMonomialRadiusStable X'.F (fun _ _ : UntiltPoint Vp k K' t => False) V T V J) :
    IsMonomialRadiusStable X'.F (fun P Q : UntiltPoint Vp k K' t => IsMove none X' P Q true) V T V J := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun P hP Q hPQ => ?_⟩
  rcases hPQ.1 with h1 | h1
  · exact hInv J h.1 h.2.1 P hP Q h1
  · exact h.2.2.2 P hP Q ⟨Or.inr h1, hPQ.2⟩

end MoveInvariantSeminorm

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm in
theorem windowConditionsWithoutOpenMoves (k : Type u) [CommRing k] : WindowConditionsOfNoMoves k := by
  intro K K' _ _ _ _ _ _ F₀ l X' p _ O _ _ _ Vp m t V T r₀ _ hInv hW
  obtain ⟨h1, h2, h3w, h3p⟩ := hW
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I hI
    obtain ⟨D, J, hD, hJ, hEq⟩ := h1 I ⟨hI.1, hI.2.1, hI.2.2.1⟩
    exact ⟨D, J, hD, tStable_openMoves_of_tStable_noMoves hInv hJ, hEq⟩
  · intro J₁ hJ hInvJ hCo
    obtain ⟨D, J'', hD, hJ'', hle, hTTT⟩ := h2 J₁ hJ hInvJ hCo
    refine ⟨D, J'', hD, tStable_openMoves_of_tStable_noMoves hInv hJ'', hle, fun TTT hsub hcl P hP => hTTT TTT hsub ?_ P hP⟩
    intro P hP Q hPQ
    exact hcl P hP Q (tMove_openMoves_of_tMove_noMoves hPQ)
  · intro J I₀ aa bb x' x hJ hI₀ haa hbb hx
    obtain ⟨I, hI, hrest⟩ := h3w J I₀ aa bb x' x (tStable_noMoves_of_tStable_openMoves hJ) (tStable_noMoves_of_tStable_openMoves hI₀) haa hbb hx
    exact ⟨I, tStable_openMoves_of_tStable_noMoves hInv hI, hrest⟩
  · intro J hJ
    obtain ⟨I, hI, hrest⟩ := h3p J (tStable_noMoves_of_tStable_openMoves hJ)
    exact ⟨I, tStable_openMoves_of_tStable_noMoves hInv hI, hrest⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
