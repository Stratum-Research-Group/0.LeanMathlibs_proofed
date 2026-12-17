import Mathlib
import Foliation.AllRanks.Local.GoodLocus.NonStronglyGoodWitness
import Foliation.AllRanks.Local.GoodLocus.DerivationsAlongCurve
import Foliation.AllRanks.Local.GoodLocus.LocalizedDerivationBasis
import Foliation.AllRanks.Local.GoodLocus.DerivationExtensionLocalization

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing MvPowerSeries Statement.RationalCharts Foliation.Statement

theorem leibnizMaps_eq_of_localization_units {B O T : Type*} [CommRing B] [CommRing O] [CommRing T] [Algebra B O] (M : Submonoid B)
    [IsLocalization M O] (φ : O →+* T) (hu : ∀ s ∈ M, IsUnit (φ (algebraMap B O s))) (F1 F2 : O → T)
    (h1 : ∀ a b, F1 (a * b) = φ a * F1 b + φ b * F1 a) (h2 : ∀ a b, F2 (a * b) = φ a * F2 b + φ b * F2 a)
    (hB : ∀ b, F1 (algebraMap B O b) = F2 (algebraMap B O b)) (z : O) : F1 z = F2 z := by
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective M z
  have e := IsLocalization.mk'_spec O b s
  have e1 := h1 (IsLocalization.mk' O b s) (algebraMap B O s)
  have e2 := h2 (IsLocalization.mk' O b s) (algebraMap B O s)
  rw [e, hB, hB] at e1
  rw [e] at e2
  have : φ (algebraMap B O s) * F1 (IsLocalization.mk' O b s) = φ (algebraMap B O s) * F2 (IsLocalization.mk' O b s) := by
    linear_combination e2 - e1
  exact (hu s s.2).mul_left_cancel this

theorem isNilpotent_fromBlocks_zero_zero {F : Type*} [CommRing F] {c r : ℕ} (A : Matrix (Fin c) (Fin c) F)
    (G : Matrix (Fin r) (Fin c) F) (hA : IsNilpotent A) :
    IsNilpotent (Matrix.fromBlocks A 0 G (0 : Matrix (Fin r) (Fin r) F)) := by
  have hp : ∀ N : ℕ, (Matrix.fromBlocks A 0 G (0 : Matrix (Fin r) (Fin r) F)) ^ (N + 1) =
      Matrix.fromBlocks (A ^ (N + 1)) 0 (G * A ^ N) 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ, ih, Matrix.fromBlocks_multiply]
      simp [pow_succ, Matrix.mul_assoc]
  obtain ⟨N, hN⟩ := hA
  refine ⟨N + 1, ?_⟩
  rw [hp, hN, pow_succ, hN]
  simp

end Foliation.AllRanks.Local.GoodLocus
