import Desingularization.WeakFactorization.Fans.Defs
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

noncomputable section

variable {m : ℕ}

def liftWithHeight (v : Fin m → ℤ) (h : ℤ) : Fin (m + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) v h

def rays (Δ : RegularFan m) : Finset (Fin m → ℤ) := Δ.cones.biUnion id

def lexAbove (σ : Finset (Fin m → ℤ)) (p : Fin m → ℤ) : Finset (Fin m → ℤ) :=
  σ.filter (fun v => toLex p ≤ toLex v)

def AdmissibleFacePair (Δ₀ Δ' : RegularFan m) (σ₀ P Q : Finset (Fin m → ℤ)) : Prop :=
  σ₀ ∈ Δ₀.cones ∧ P ⊆ σ₀ ∧ Q ∈ Δ'.cones ∧ rationalCone Q ⊆ rationalCone σ₀ ∧ ∀ p ∈ P, rationalCone Q ⊆ rationalCone (lexAbove σ₀ p)

noncomputable def coordinateSum (Δ₀ : RegularFan m) (x : Fin m → ℚ) : ℚ :=
  if h : ∃ σ ∈ Δ₀.cones, x ∈ rationalCone σ then ∑ v ∈ h.choose, h.choose_spec.2.choose v else 0

noncomputable def supportDenominator (Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) : ℕ := ∏ w ∈ rays Δ', (ψ (toRatVec w)).den

noncomputable def heightBound (Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) : ℚ :=
  1 + ∑ w ∈ rays Δ', |(supportDenominator Δ' ψ : ℚ) * ψ (toRatVec w)|

noncomputable def upperHeight (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) (x : Fin m → ℚ) : ℚ :=
  (supportDenominator Δ' ψ : ℚ) * ψ x + heightBound Δ' ψ * coordinateSum Δ₀ x

noncomputable def upperVertexHeight (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) (w : Fin m → ℤ) : ℤ := ⌊upperHeight Δ₀ Δ' ψ (toRatVec w)⌋

def lowerVertex (v : Fin m → ℤ) : Fin (m + 1) → ℤ := liftWithHeight v 0

noncomputable def upperVertex (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) (w : Fin m → ℤ) : Fin (m + 1) → ℤ :=
  liftWithHeight w (upperVertexHeight Δ₀ Δ' ψ w)

noncomputable def cobordismCones (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) : Finset (Finset (Fin (m + 1) → ℤ)) :=
  ((Δ₀.cones ×ˢ ((rays Δ₀).powerset ×ˢ Δ'.cones)).filter (fun x => AdmissibleFacePair Δ₀ Δ' x.1 x.2.1 x.2.2)).image
    (fun x => x.2.1.image lowerVertex ∪ x.2.2.image (upperVertex Δ₀ Δ' ψ))

noncomputable def verticesOver (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) (σ₀ : Finset (Fin m → ℤ)) :
    Finset (Fin (m + 1) → ℤ) :=
  σ₀.image lowerVertex ∪ ((rays Δ').filter (fun w => toRatVec w ∈ rationalCone σ₀)).image (upperVertex Δ₀ Δ' ψ)

noncomputable def maximalConesOver (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) (σ₀ : Finset (Fin m → ℤ)) :
    Finset (Finset (Fin (m + 1) → ℤ)) :=
  (cobordismCones Δ₀ Δ' ψ).filter (fun C => projRat '' rationalCone C ⊆ rationalCone σ₀ ∧ C.card = σ₀.card + 1)

noncomputable def lexHeight (Δ₀ : RegularFan m) (D : ℚ) (p : Fin (m + 1) → ℤ) : ℚ :=
  if p (Fin.last m) = 0 then D ^ ((rays Δ₀).filter (fun u => toLex (projInt p) < toLex u)).card else 0

def IsConvexHeightBase (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) (D : ℚ) : Prop :=
  ∀ σ₀ ∈ Δ₀.cones, ∀ C ∈ maximalConesOver Δ₀ Δ' ψ σ₀, ∃ ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ,
    ∀ p ∈ verticesOver Δ₀ Δ' ψ σ₀, lexHeight Δ₀ D p ≤ ℓ (toRatVec p) ∧ (lexHeight Δ₀ D p = ℓ (toRatVec p) ↔ p ∈ C)

noncomputable def heightBase (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) : ℚ :=
  if h : ∃ D, IsConvexHeightBase Δ₀ Δ' ψ D then h.choose else 1

noncomputable def heightInterpolant (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) (z : Fin (m + 1) → ℚ) : ℚ :=
  if h : ∃ C ∈ cobordismCones Δ₀ Δ' ψ, z ∈ rationalCone C then
    ∑ p ∈ h.choose, h.choose_spec.2.choose p * lexHeight Δ₀ (heightBase Δ₀ Δ' ψ) p else 0

end

end Desingularization.WeakFactorization.Fans.Cobordism
