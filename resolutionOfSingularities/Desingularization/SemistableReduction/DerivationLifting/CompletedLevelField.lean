import Desingularization.SeparableResidueExtensions.NormedFieldResidue
import Desingularization.SemistableReduction.OrthonormalFrames.DeckTransformations
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ExtendedSeriesEvaluation

open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

theorem exists_pow_char_pow_mem_completedLevelField {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : DiscQuotientKind}
    (Y : LevelData p η t j hj κ) [Fact p.Prime] [CharP P p] :
    ∃ a : ℕ, ∀ x ∈ Y.T.KK, x ^ p ^ a ∈ Y.KKj := by
  have : ExpChar P p := ExpChar.prime (Fact.out : p.Prime)
  refine ⟨Y.S₀.a, fun x hx => ?_⟩
  set F : P →+* P := iterateFrobenius P p Y.S₀.a with hF
  have hFx : ∀ y, F y = y ^ p ^ Y.S₀.a := fun y => by rw [hF, iterateFrobenius_def]
  have h1 : Y.KKj.map F ≤ Y.KKj := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hFx]
    exact Y.KKj.pow_mem hy _
  have h2 : η.fieldRange.toSubfield.map F ≤ Y.KKj := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨g, rfl⟩ := (AlgHom.mem_fieldRange (f := η)).1 hy
    rw [hFx, ← map_pow]
    have hg : g ^ p ^ Y.S₀.a ∈ Y.S₀.M := Y.S₀.pow_mem g
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S₀.Φ ⟨_, hg⟩) := ⟨‖Y.ι₀ (g ^ p ^ Y.S₀.a)‖, fun I => Y.S₀.vc.contr _ I⟩
    have hO : Y.S₀.Φ ⟨_, hg⟩ ∈ Y.O := (Y.O_eq _).2 hb
    have hξ := Y.ξ_L ⟨_, hg⟩ ⟨_, hO⟩ rfl
    rw [← hξ]
    exact Y.O_le _
  have h3 : Y.T.KK.map F ≤ Y.KKj := by
    rw [Y.KK_eq, Subfield.map_sup]
    exact sup_le h1 h2
  have hx' := h3 ⟨x, hx, rfl⟩
  rwa [hFx] at hx'

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ExtendedSeriesEvaluation
