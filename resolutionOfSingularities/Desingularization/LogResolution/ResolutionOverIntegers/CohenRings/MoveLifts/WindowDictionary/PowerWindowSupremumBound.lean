import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowSupremumBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames in
theorem windowSupBoundOfPowerDictionary (k : Type u) [CommRing k] : WindowSupBoundOfPowerDictionary k := by
  intro K _ _ p _ O _ _ _ Vp m t j F om V T ι kb _ _ A lies d hin J₁ hI hInv hCo
  obtain ⟨JG, D, hD, hJG⟩ := d.lift J₁ hI hInv hCo
  have hst : ∀ i, ∃ Jst : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf (kb i) (A i).K, (A i).IsStable Jst ∧ (∀ R ∈ (A i).space, JG i R ⊆ Jst R) ∧
      ∀ w ∈ (A i).F.tube (A i).space, ∀ η, (A i).c.IsGaussPoint w η → (A i).idealNorm Jst w = (A i).idealNorm (JG i) η := fun i => by
    have hP := (hin i).2.2.1
    exact (hP.2.2.1 (A i).K (A i).j (A i).F (A i).space (A i).space (A i).c (hP.2.2.2.2.2.2.2.2.sm _ _ _)
      (IdealNormMonotonicity.isOpenIn_self_of_isNormalSeparatedVariety (A i).F.var) (A i).F.inv).2.2.1 (JG i) (hJG i).1 (hJG i).2.2.1
  choose Jst hSt hsub hgauss using hst
  have hmono : ∀ i ζ, (A i).idealNorm (JG i) ζ ≤ (A i).idealNorm (Jst i) ζ := fun i ζ =>
    IdealNormMonotonicity.idealNorm_mono (IdealNormMonotonicity.isOpenIn_self_of_isNormalSeparatedVariety (A i).F.var) (hSt i).1.1 (hsub i) ζ
  obtain ⟨J'', E, hE, hTS, hJ''⟩ := d.down Jst hSt
  refine ⟨D * E, J'', Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), hTS, ?_, ?_⟩
  · intro P hP
    obtain ⟨i, ζ, hl⟩ := d.exOver P hP
    have h2 := (hJG i).2.2.2 ζ P hl
    have h0 := IdealNormMonotonicity.untiltIdealNorm_nonneg V J₁ P
    have h3 := d.supGe J₁ hI hCo P hP
    calc untiltIdealNorm V J₁ P ^ (D * E) = (untiltIdealNorm V J₁ P ^ D) ^ E := pow_mul _ _ _
      _ ≤ (ballSupNorm F V T J₁ P ^ D) ^ E := pow_le_pow_left₀ (pow_nonneg h0 _) (pow_le_pow_left₀ h0 h3 D) E
      _ = (A i).idealNorm (JG i) ζ ^ E := by rw [h2]
      _ ≤ (A i).idealNorm (Jst i) ζ ^ E := pow_le_pow_left₀ (h2 ▸ pow_nonneg (h0.trans h3) D) (hmono i ζ) E
      _ = untiltIdealNorm V J'' P := (hJ'' i ζ P hl).symm
  · intro TTT hsubT hclos P hPT
    obtain ⟨i, ζ, hl⟩ := d.exOver P (hsubT hPT)
    have hwin := d.supEqIdealNormOnMoveClosedSet J₁ hI hInv hCo TTT hsubT (fun P hP Q _ hQ => hclos P hP Q hQ)
    obtain ⟨η, hη, hle⟩ := d.gaussLe i (JG i) (hJG i).1 (hJG i).2.1 (hJG i).2.2.1 TTT
      (fun P => ballSupNorm F V T J₁ P ^ D) hsubT
      (fun P hP Q _ hQ => ⟨(hclos P hP Q hQ).1, by
        simp only [hwin Q (hclos P hP Q hQ).1, hwin P hP, (hclos P hP Q hQ).2]⟩)
      (fun ζ P _ hl => (hJG i).2.2.2 ζ P hl) ζ P hPT hl
    have hg := hgauss i ζ (d.under i ζ P hl).1 η hη
    have heq : (A i).idealNorm (Jst i) ζ = (A i).idealNorm (JG i) ζ := le_antisymm (hg ▸ hle) (hmono i ζ)
    rw [hJ'' i ζ P hl, heq, (hJG i).2.2.2 ζ P hl, hwin P hPT, pow_mul]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
