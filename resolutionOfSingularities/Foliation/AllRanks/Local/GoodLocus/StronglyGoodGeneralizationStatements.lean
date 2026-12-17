import Mathlib
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodLocusOpenReduction
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodLocusCorollaries

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open Statement.RationalCharts Foliation.Statement

def StronglyGoodConstantOnDenseOpen : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B],
    (∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) →
    ∀ TT : Submodule B (Derivation k B B), Module.Free B TT → Module.Finite B TT → IsInvolutive TT →
    ∀ (P : Ideal B) [P.IsPrime], ∃ g : B, g ∉ P ∧
      (¬ IsStronglyGood (localizeDerivationModule TT P) → ∀ (Q : Ideal B) [Q.IsPrime], P ≤ Q → g ∉ Q → ¬ IsStronglyGood (localizeDerivationModule TT Q)) ∧
      (IsStronglyGood (localizeDerivationModule TT P) → ∃ h : B, h ∉ P ∧ ∀ (Q : Ideal B) [Q.IsPrime], P ≤ Q → g ∉ Q → h ∉ Q → IsStronglyGood (localizeDerivationModule TT Q))

def CurveSelection : Prop :=
  ∀ (k : Type u) [Field k] (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (P p : Ideal B) [P.IsPrime] [p.IsMaximal], P ≤ p → P ≠ p → ∀ g : B, g ∉ P →
    ∃ (Q : Ideal B) (_ : Q.IsPrime), P ≤ Q ∧ Q ≤ p ∧ Q ≠ p ∧ g ∉ Q ∧
      ∀ (Q' : Ideal B) [Q'.IsPrime], Q ≤ Q' → Q' = Q ∨ Q'.IsMaximal

def StronglyGoodAlongCurves : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B],
    (∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) →
    ∀ TT : Submodule B (Derivation k B B), Module.Free B TT → Module.Finite B TT → IsInvolutive TT →
    ∀ (p Q : Ideal B) [p.IsMaximal] [Q.IsPrime], Q ≤ p → Q ≠ p → (∀ (Q' : Ideal B) [Q'.IsPrime], Q ≤ Q' → Q' = Q ∨ Q'.IsMaximal) →
      IsStronglyGood (localizeDerivationModule TT p) → IsStronglyGood (localizeDerivationModule TT Q)

section

theorem stronglyGoodStableUnderGeneralization_of_curveSelection (hL : StronglyGoodConstantOnDenseOpen.{u}) (hC : CurveSelection.{u}) (hA : StronglyGoodAlongCurves.{u}) : StronglyGoodStableUnderGeneralization.{u} := by
  intro k _ _ _ B _ _ _ _ hreg TT hF hFin hI P Q _ _ hPQ hQ
  have hmax : ∀ (M : Ideal B) [M.IsMaximal], P ≤ M → IsStronglyGood (localizeDerivationModule TT M) → IsStronglyGood (localizeDerivationModule TT P) := by
    intro M _ hPM hM
    by_contra hnP
    obtain ⟨g, hg, h1, -⟩ := hL k B hreg TT hF hFin hI P
    by_cases hgM : g ∈ M
    · have hne : P ≠ M := fun h => hg (h ▸ hgM)
      obtain ⟨Q', _, hPQ', hQ'M, hQ'ne, hgQ', hcurve⟩ := hC k B P M hPM hne g hg
      exact h1 hnP Q' hPQ' hgQ' (hA k B hreg TT hF hFin hI M Q' hQ'M hQ'ne hcurve hM)
    · exact h1 hnP M hPM hgM hM
  obtain ⟨g, hg, -, h2⟩ := hL k B hreg TT hF hFin hI Q
  obtain ⟨h, hh, hall⟩ := h2 hQ
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨M, hM, hQM, hghM⟩ := exists_isMaximal_le_not_mem_of_isJacobsonRing Q (h := g * h) (Ideal.IsPrime.mul_notMem ‹_› hg hh)
  exact hmax M (hPQ.trans hQM) (hall M hQM (fun h' => hghM (Ideal.mul_mem_right _ _ h'))
    fun h' => hghM (Ideal.mul_mem_left _ _ h'))

end
end Foliation.AllRanks.Local.GoodLocus
