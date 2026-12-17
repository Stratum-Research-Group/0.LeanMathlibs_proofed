import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BaseLocalizationOfChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase boundaryTube)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mt : ℕ} {tB : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.seminorm_mul (hCy : UntiltFieldIsValued V) (Q : UntiltPoint V k K tB) {x y : K} (hx : x ∈ Q.R) (hy : y ∈ Q.R) :
    Q.seminorm (x * y) = Q.seminorm x * Q.seminorm y := by
  unfold UntiltPoint.seminorm
  rw [dif_pos (Q.R.mul_mem hx hy), dif_pos hx, dif_pos hy]
  have e : Q.η ⟨x * y, Q.R.mul_mem hx hy⟩ = Q.η ⟨x, hx⟩ * Q.η ⟨y, hy⟩ := by
    rw [← map_mul]; rfl
  rw [e, (hCy Q.ξ Q.dist).2.2.1]
  push_cast
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.seminorm_ne_zero_of_isUnitIn (hCy : UntiltFieldIsValued V) (Q : UntiltPoint V k K tB) {x : K} (hx : x ∈ Q.R) (hU : IsUnitIn Q.R x) : Q.seminorm x ≠ 0 := by
  unfold UntiltPoint.seminorm
  rw [dif_pos hx]
  intro h0
  have h1 : untiltFieldNorm V Q.ξ (Q.η ⟨x, hx⟩) = 0 := by exact_mod_cast h0
  exact (Q.ker ⟨x, hx⟩).1 (((hCy Q.ξ Q.dist).2.2.2.2.1 _).1 h1) hU

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.isUnitIn_of_seminorm_ne_zero (hCy : UntiltFieldIsValued V) (Q : UntiltPoint V k K tB) {x : K} (hx : x ∈ Q.R) (h : Q.seminorm x ≠ 0) : IsUnitIn Q.R x := by
  by_contra hn
  apply h
  unfold UntiltPoint.seminorm
  rw [dif_pos hx, (Q.ker ⟨x, hx⟩).2 hn]
  have := ((hCy Q.ξ Q.dist).2.2.2.2.1 (0 : UntiltField V Q.ξ)).2 rfl
  exact_mod_cast this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.untiltFieldNorm_congr {ξ ξ' : WittVector p O} (h : ξ = ξ') (w : WittVector p O) :
    untiltFieldNorm V ξ (algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ w)) =
      untiltFieldNorm V ξ' (algebraMap (UntiltRing V ξ') (UntiltField V ξ') (Ideal.Quotient.mk _ w)) := by
  subst h; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.untiltField_mk_eq_zero_congr {ξ ξ' : WittVector p O} (h : ξ = ξ') (w : WittVector p O) :
    algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ w) = 0 ↔
      algebraMap (UntiltRing V ξ') (UntiltField V ξ') (Ideal.Quotient.mk _ w) = 0 := by
  subst h; rfl

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.SameWittValueAt (Q1 Q2 : UntiltPoint V k K tB) (a : K) : Prop :=
  ∃ (w : WittVector p O) (h1 : a ∈ Q1.R) (h2 : a ∈ Q2.R),
    Q1.η ⟨a, h1⟩ = algebraMap (UntiltRing V Q1.ξ) (UntiltField V Q1.ξ) (Ideal.Quotient.mk _ w) ∧
    Q2.η ⟨a, h2⟩ = algebraMap (UntiltRing V Q2.ξ) (UntiltField V Q2.ξ) (Ideal.Quotient.mk _ w)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.SameWittValueAt.symm {Q1 Q2 : UntiltPoint V k K tB} {a : K} (h : SameWittValueAt Q1 Q2 a) : SameWittValueAt Q2 Q1 a := by
  obtain ⟨w, h1, h2, e1, e2⟩ := h
  exact ⟨w, h2, h1, e2, e1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.seminorm_eq_of_sameWittValueAt {Q1 Q2 : UntiltPoint V k K tB} (hξ : Q1.ξ = Q2.ξ) {a : K} (h : SameWittValueAt Q1 Q2 a) :
    Q1.seminorm a = Q2.seminorm a := by
  obtain ⟨w, h1, h2, e1, e2⟩ := h
  unfold UntiltPoint.seminorm
  rw [dif_pos h1, dif_pos h2, e1, e2, untiltFieldNorm_congr hξ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.isUnitIn_of_sameWittValueAt {Q1 Q2 : UntiltPoint V k K tB} (hξ : Q1.ξ = Q2.ξ) {a : K} (h : SameWittValueAt Q1 Q2 a) :
    IsUnitIn Q1.R a → IsUnitIn Q2.R a := by
  obtain ⟨w, h1, h2, e1, e2⟩ := h
  intro hU
  by_contra hn
  have z2 := (Q2.ker ⟨a, h2⟩).2 hn
  rw [e2, ← untiltField_mk_eq_zero_congr hξ, ← e1] at z2
  exact (Q1.ker ⟨a, h1⟩).1 z2 hU

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.support_le_and_seminorm_eq_of_sameWittValueAt (hCy : UntiltFieldIsValued V) {Q1 Q2 : UntiltPoint V k K tB} (hξ : Q1.ξ = Q2.ξ) {A : Subalgebra k K}
    (h1 : IsLocalizationOf A Q1.R) (hη : ∀ a ∈ A, SameWittValueAt Q1 Q2 a) :
    Q1.R ≤ Q2.R ∧ ∀ x ∈ Q1.R, Q1.seminorm x = Q2.seminorm x := by
  have key : ∀ x ∈ Q1.R, x ∈ Q2.R ∧ Q1.seminorm x = Q2.seminorm x := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := h1.2 x hx
    have hbU2 := isUnitIn_of_sameWittValueAt hξ (hη b hb) hbU
    obtain ⟨-, -, ha2, -⟩ := hη a ha
    have hx2 : a / b ∈ Q2.R := by
      rw [div_eq_mul_inv]; exact Q2.R.mul_mem ha2 hbU2.2.2
    refine ⟨hx2, ?_⟩
    have hb0 : b ≠ 0 := hbU.2.1
    have e : a / b * b = a := div_mul_cancel₀ a hb0
    have m1 := seminorm_mul hCy Q1 hx hbU.1
    have m2 := seminorm_mul hCy Q2 hx2 hbU2.1
    rw [e] at m1 m2
    have hvb : Q1.seminorm b = Q2.seminorm b := seminorm_eq_of_sameWittValueAt hξ (hη b hb)
    have hva : Q1.seminorm a = Q2.seminorm a := seminorm_eq_of_sameWittValueAt hξ (hη a ha)
    have hne : Q2.seminorm b ≠ 0 := seminorm_ne_zero_of_isUnitIn hCy Q2 hbU2.1 hbU2
    apply mul_right_cancel₀ hne
    rw [← m2, ← hvb, ← m1, hva]
  exact ⟨fun x hx => (key x hx).1, fun x hx => (key x hx).2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.support_eq_and_seminorm_eq_of_sameWittValueAt (hCy : UntiltFieldIsValued V) {Q1 Q2 : UntiltPoint V k K tB} (hξ : Q1.ξ = Q2.ξ) {A : Subalgebra k K}
    (h1 : IsLocalizationOf A Q1.R) (h2 : IsLocalizationOf A Q2.R) (hη : ∀ a ∈ A, SameWittValueAt Q1 Q2 a) :
    Q1.R = Q2.R ∧ ∀ f, Q1.seminorm f = Q2.seminorm f := by
  obtain ⟨l1, v1⟩ := support_le_and_seminorm_eq_of_sameWittValueAt hCy hξ h1 hη
  obtain ⟨l2, -⟩ := support_le_and_seminorm_eq_of_sameWittValueAt hCy hξ.symm h2 (fun a ha => (hη a ha).symm)
  refine ⟨le_antisymm l1 l2, fun f => ?_⟩
  by_cases hf : f ∈ Q1.R
  · exact v1 f hf
  · have hf2 : f ∉ Q2.R := fun h => hf (l2 h)
    unfold UntiltPoint.seminorm
    rw [dif_neg hf, dif_neg hf2]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue
