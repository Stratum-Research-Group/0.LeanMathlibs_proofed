import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ReesSpecialization
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CorrespondenceChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametric
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : PerfectCompleteValuation p O)

noncomputable def untiltNormHom (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    WittVector p O →* ℝ≥0 where
  toFun := untiltNorm V ξ
  map_one' := (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  map_mul' := (hN ξ hξ).2.1

theorem untiltNormHom_apply (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNormHom V hN hξ x = untiltNorm V ξ x := rfl

theorem eq_zero_of_forall_le_pow (u c : ℝ≥0) (hc : c < 1) (h : ∀ m : ℕ, u ≤ c ^ m) : u = 0 := by
  by_contra hu
  obtain ⟨m, hm⟩ := _root_.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hu) hc
  exact absurd (h m) (not_le.2 hm)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall
