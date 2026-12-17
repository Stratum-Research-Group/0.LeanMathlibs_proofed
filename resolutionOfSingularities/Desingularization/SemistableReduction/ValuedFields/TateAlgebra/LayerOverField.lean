import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TaylorIsomorphism
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P}

structure LayerOverField (L : FieldTower S₀ hj w₀ E) where
  iso : ∀ h, ‖L.η h‖ = ‖ι h‖
  closed : IsClosed (L.KK : Set E.Q)
  ΦL : K →ₐ[k] series n P
  vc : IsValuationCompatible p ι ΦL
  c₀ : Fin n → series n P
  rad : UniversalSplitting.IsRadical p c₀
  c₀_eq : ∀ h : S₀.M, ΦL h = subst c₀ (S₀.Φ h)
  ξL : L.O →+* E.Q
  ξL_iso : ∀ f : L.O, ‖ξL f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series n P)
  ξL_mem : ∀ f, ξL f ∈ L.KK
  ξL_c : ∀ f f' : L.O, (f' : series n P) = subst c₀ (f : series n P) → ξL f' = L.ξ f
  ξL_L : ∀ (h : K) (f : L.O), (f : series n P) = ΦL h → ξL f = L.η h
  ε : Fin n → L.KK
  ε_eq : ∀ m (f : L.O), (f : series n P) = X m → (ε m : E.Q) = ξL f
  opb : IsOrthogonalBasis p ε
end

variable (k : Type u) [Field k] (p : ℕ)

def ExistsLayerOverField : Prop := AllWeightedModels k p fun hj S _ w => ∀ E (L : FieldTower S hj w E), Nonempty (LayerOverField L)
def layerOfField : Prop := AllWeightedModels k p fun hj S _ w => ∀ E (L : FieldTower S hj w E), Nonempty (LayerOverField L) → Nonempty (TowerLayer L)

def taylorTower : Prop :=
  ∀ (j : ℕ) (P Q : Type u) [NormedField P] [IsUltrametricDist P] [CharP P p] [NormedField Q] [IsUltrametricDist Q]
    (O : Subalgebra P (series j P)) (ξ : O →+* Q), (∀ f, f ∈ O ↔ IsBounded f) → (∀ f : O, ‖ξ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series j P)) →
    ∀ (r : ℕ) (w : Fin j → series j P) (w' : Fin j → series j Q), HullDynamics.IsTower p r w →
      (∀ m, constantCoeff (w' m) = 0) →
      (∀ m I (f : O), I ≠ 0 → (f : series j P) = hasseDeriv I (w m) → coeff I (w' m) = ξ f) → HullDynamics.IsTower p r w'

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
