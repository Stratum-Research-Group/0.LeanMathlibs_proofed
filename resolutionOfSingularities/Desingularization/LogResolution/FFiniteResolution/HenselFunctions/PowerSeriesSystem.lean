import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
open MvPolynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω]

structure PowerSeriesSystem (κ L : Subfield Ω) where
  m : ℕ
  r : ℕ
  n : Fin r → ℕ
  arg : ∀ l, Fin (n l) → Fin m
  φ : ∀ l, MvPowerSeries (Fin (n l)) κ
  G : Fin m → MvPolynomial (Fin m ⊕ Fin r) L

variable {κ L : Subfield Ω}

noncomputable def PowerSeriesSystem.seriesValue (S : PowerSeriesSystem κ L) (y : Fin S.m → Ω) (l : Fin S.r) : Ω :=
  ∑' d : Fin (S.n l) →₀ ℕ, (S.φ l d : Ω) * ∏ i, y (S.arg l i) ^ d i

noncomputable def PowerSeriesSystem.jacobian (S : PowerSeriesSystem κ L) (y : Fin S.m → Ω) : Matrix (Fin S.m) (Fin S.m) Ω := Matrix.of fun j a =>
  eval₂ (Subfield.subtype L) (Sum.elim y (S.seriesValue y)) (pderiv (Sum.inl a) (S.G j)) +
    ∑ l : Fin S.r, eval₂ (Subfield.subtype L) (Sum.elim y (S.seriesValue y)) (pderiv (Sum.inr l) (S.G j)) *
      ∑ i : Fin (S.n l), if S.arg l i = a then
        ∑' d : Fin (S.n l) →₀ ℕ, ((S.φ l d : Ω) * (d i : Ω)) * ∏ i', y (S.arg l i') ^ ((d - Finsupp.single i 1 : Fin (S.n l) →₀ ℕ) i')
      else 0

def PowerSeriesSystem.IsSimpleZero (S : PowerSeriesSystem κ L) (y : Fin S.m → Ω) : Prop :=
  (∀ j, y j ∈ closure (L : Set Ω)) ∧ (∀ l i, ‖y (S.arg l i)‖ < 1) ∧
    (∀ j, eval₂ (Subfield.subtype L) (Sum.elim y (S.seriesValue y)) (S.G j) = 0) ∧ (S.jacobian y).det ≠ 0

def sharpClosure (κ L : Subfield Ω) : Set Ω :=
  {z | ∃ (S : PowerSeriesSystem κ L) (y : Fin S.m → Ω) (j : Fin S.m), S.IsSimpleZero y ∧ z = y j}

def SharpClosureProperties {p e : ℕ} (κ : Subfield Ω) (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum κ p e) : Prop :=
  ∀ L : Subfield Ω, κ ≤ L → (∀ c : κ, c ≠ 0 → ‖(c : Ω)‖ = 1) →
    (∃ L' : Subfield Ω, (L' : Set Ω) = sharpClosure κ L) ∧ (L : Set Ω) ⊆ sharpClosure κ L ∧
    ∀ (g : Ω ≃+* Ω) (S : Set Ω), (∀ z, ‖g z‖ = ‖z‖) → Subfield.closure ((κ : Set Ω) ∪ S) = L →
      (∀ z ∈ S, g z ∈ sharpClosure κ L) →
      (∀ b, g (t.s b) - t.s b ∈ sharpClosure κ L ∧ ‖g (t.s b) - t.s b‖ < 1) →
      Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsTwist t (Subfield.subtype κ) (fun b => g (t.s b) - t.s b) (g.toRingHom.comp (Subfield.subtype κ)) →
      g '' sharpClosure κ L ⊆ sharpClosure κ L

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions
