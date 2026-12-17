import Mathlib
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodGeneralizationStatements
import Foliation.AllRanks.Local.GoodLocus.ArcNonvanishingStatements

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open MvPowerSeries Statement.RationalCharts Foliation.Statement CodimOne.ClosedForms IsLocalRing

noncomputable def embedTVariable (K : Type u) [Field K] (n : ℕ) : PowerSeries K →ₐ[K] MvPowerSeries (Option (Fin n)) K :=
  PowerSeries.substAlgHom (PowerSeries.HasSubst.X (S := K) (none : Option (Fin n)))

set_option synthInstance.maxHeartbeats 400000 in

def ExistsArcAlongCurve : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (p Q : Ideal B) [p.IsMaximal] [Q.IsPrime], Q ≤ p → Q ≠ p →
    (∀ (Q' : Ideal B) [Q'.IsPrime], Q ≤ Q' → Q' = Q ∨ Q'.IsMaximal) →
    ∀ (s : ℕ) (w : Fin s → AlgebraicClosure (ResidueField (Localization.AtPrime Q))),
    ∃ (ψ : B →ₐ[k] PowerSeries k)
      (χ : ↥(IntermediateField.adjoin (ResidueField (Localization.AtPrime Q)) (Set.range w)) →+* LaurentSeries k),
      (∀ b, ψ b = 0 ↔ b ∈ Q) ∧ (∀ b ∈ p, PowerSeries.constantCoeff (ψ b) = 0) ∧
      ∀ b, χ (algebraMap (ResidueField (Localization.AtPrime Q))
          ↥(IntermediateField.adjoin (ResidueField (Localization.AtPrime Q)) (Set.range w))
          (residue (Localization.AtPrime Q) (algebraMap B (Localization.AtPrime Q) b))) =
        HahnSeries.ofPowerSeries ℤ k (ψ b)

def ExistsFormalModelAlongArc : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B],
    (∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) →
    ∀ TT : Submodule B (Derivation k B B), IsInvolutive TT → ∀ (ρ : ℕ) (δ : Module.Basis (Fin ρ) B TT)
    (p : Ideal B) [p.IsMaximal], IsStronglyGood (localizeDerivationModule TT p) →
    ∀ ψ : B →ₐ[k] PowerSeries k, (∀ b ∈ p, PowerSeries.constantCoeff (ψ b) = 0) →
    ∃ (n : ℕ) (j : B →ₐ[k] MvPowerSeries (Option (Fin n)) k)
      (TTt : Submodule (MvPowerSeries (Option (Fin n)) k)
        (Derivation k (MvPowerSeries (Option (Fin n)) k) (MvPowerSeries (Option (Fin n)) k)))
      (δt : Fin ρ → Derivation k (MvPowerSeries (Option (Fin n)) k) (MvPowerSeries (Option (Fin n)) k))
      (y : Fin n → B),
      IsFreeInvolutiveLogModule k ∅ TTt ρ ∧ IsStronglyGood TTt ∧ IsBasisOfDerivationSubmodule k TTt δt ∧ (∀ m, δt m (X none) = 0) ∧
      (∀ m b, δt m (j b) = j ((δ m : Derivation k B B) b)) ∧ (∀ b, j b - embedTVariable k n (ψ b) ∈ curveIdeal k n) ∧
      ∀ i, j (y i) = X (some i) + embedTVariable k n (ψ (y i))

set_option synthInstance.maxHeartbeats 400000 in

def NonStronglyGoodHasFormalWitness : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (TT : Submodule B (Derivation k B B)), IsInvolutive TT → ∀ (ρ : ℕ) (δ : Module.Basis (Fin ρ) B TT)
    (Q : Ideal B) [Q.IsPrime], ¬ IsStronglyGood (localizeDerivationModule TT Q) →
    ∃ (s : ℕ) (w : Fin s → AlgebraicClosure (ResidueField (Localization.AtPrime Q))),
    ∀ (ψ : B →ₐ[k] PowerSeries k)
      (χ : ↥(IntermediateField.adjoin (ResidueField (Localization.AtPrime Q)) (Set.range w)) →+* LaurentSeries k),
      (∀ b, ψ b = 0 ↔ b ∈ Q) →
      (∀ b, χ (algebraMap (ResidueField (Localization.AtPrime Q))
          ↥(IntermediateField.adjoin (ResidueField (Localization.AtPrime Q)) (Set.range w))
          (residue (Localization.AtPrime Q) (algebraMap B (Localization.AtPrime Q) b))) =
        HahnSeries.ofPowerSeries ℤ k (ψ b)) →
    ∀ (n : ℕ) (j : B →ₐ[k] MvPowerSeries (Option (Fin n)) k)
      (δt : Fin ρ → Derivation k (MvPowerSeries (Option (Fin n)) k) (MvPowerSeries (Option (Fin n)) k))
      (y : Fin n → B),
      (∀ m, δt m (X none) = 0) → (∀ m b, δt m (j b) = j ((δ m : Derivation k B B) b)) →
      (∀ b, j b - embedTVariable k n (ψ b) ∈ curveIdeal k n) → (∀ i, j (y i) = X (some i) + embedTVariable k n (ψ (y i))) →
      ∃ (a : Fin ρ → MvPowerSeries (Option (Fin n)) k) (Lm : Matrix (Fin n) (Fin n) (MvPowerSeries (Option (Fin n)) k)),
        (∃ m, a m ∉ curveIdeal k n) ∧
        (∀ i, (∑ m, a m • δt m) (X (some i)) - ∑ l, Lm i l * X (some l) ∈ curveIdeal k n ^ 2) ∧
        (∀ i l, (Lm ^ n) i l ∈ curveIdeal k n)

section

set_option synthInstance.maxHeartbeats 400000 in

theorem isStronglyGood_curveGenericPoint_of_arcReduction (hA : ExistsArcAlongCurve.{u}) (hM : ExistsFormalModelAlongArc.{u}) (hW : NonStronglyGoodHasFormalWitness.{u}) (hP : NoNilpotentNormalVanishingOnCurve.{u}) : StronglyGoodAlongCurves.{u} := by
  intro k _ _ _ B _ _ _ _ hreg TT hF hFin hI p Q _ _ hQp hne hcurve hSGp
  by_contra hnQ
  have := hF; have := hFin
  let δ := Module.finBasis B TT
  obtain ⟨s, w, hw⟩ := hW k B TT hI _ δ Q hnQ
  obtain ⟨ψ, χ, hker, hpt, hχ⟩ := hA k B p Q hQp hne hcurve s w
  obtain ⟨n, j, TTt, δt, y, hTT, hSG, hbas, ht, hcomp, hjψ, hy⟩ := hM k B hreg TT hI _ δ p hSGp ψ hpt
  obtain ⟨a, Lm, ha, hX, hLm⟩ := hw ψ χ hker hχ n j δt y ht hcomp hjψ hy
  exact hP k n _ TTt hTT hSG δt hbas ht a Lm ha hX hLm

end
end Foliation.AllRanks.Local.GoodLocus
