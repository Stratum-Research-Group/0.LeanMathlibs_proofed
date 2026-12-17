import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
open scoped BigOperators

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

open Desingularization.LogRegularModels

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def HasPDegree (p : ℕ) (K : Type u) [CommRing K] (D : ℕ) : Prop := ∃ t : Fin D → K, Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t

def IsResidueFieldPBasis (p : ℕ) (R : Subalgebra k K) {d : ℕ} (W : Fin d → K) : Prop :=
  (∀ i, W i ∈ R) ∧
  (∀ f ∈ R, ∃ c : (Fin d → Fin p) → K, (∀ β, c β ∈ R) ∧
      f - ∑ β, (∏ i, W i ^ (β i : ℕ)) * c β ^ p ∈ Desingularization.LogRegularModels.nonUnits R) ∧
  (∀ c : (Fin d → Fin p) → K, (∀ β, c β ∈ R) →
      ∑ β, (∏ i, W i ^ (β i : ℕ)) * c β ^ p ∈ Desingularization.LogRegularModels.nonUnits R → ∀ β, c β ∈ Desingularization.LogRegularModels.nonUnits R)

structure LogCoordinatesFFinite (R : Subalgebra k K) (πR : Set K) where
  (r c d : ℕ)
  e : Fin r → Kˣ
  Q : AddSubmonoid (Fin r → ℤ)
  y : Fin c → K
  W : Fin d → K
  fg : Q.FG
  sat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q
  gen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤
  maxl : Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R ({f | ∃ a ∈ Q, a ≠ 0 ∧ f = ((∏ i, e i ^ a i : Kˣ) : K)} ∪ Set.range y)
  res : IsResidueFieldPBasis (ringExpChar K) R W
  dim : HasPDegree (ringExpChar K) K (r + c + d)
  bdry : ∃ a₀ ∈ Q, (∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) ∧
    Desingularization.LogRegularModels.radical R πR = Desingularization.LogRegularModels.radical R {((∏ i, e i ^ a₀ i : Kˣ) : K)}

def IsLogRegularFFinite (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : Prop := Nonempty (LogCoordinatesFFinite R (π R))

def IsStrictNormalCrossingsFFinite (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : Prop :=
  ∃ C : LogCoordinatesFFinite R (π R), ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
