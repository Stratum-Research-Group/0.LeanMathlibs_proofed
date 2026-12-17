import Desingularization.SemistableReduction.OrthonormalFrames.OrthonormalTaylorExpansion
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P}

structure LayerFieldData (L : FieldTower S₀ hj w₀ E) where
  iso : ∀ h, ‖L.η h‖ = ‖ι h‖
  closed : IsClosed (L.KK : Set E.Q)
  ΦL : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P
  vc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p ι ΦL
  c₀ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P
  rad : ArtinSchreierDiscs.IsRadicialFreeSubst p c₀
  c₀_eq : ∀ h : S₀.M, ΦL h = subst c₀ (S₀.Φ h)
  ξL : L.O →+* E.Q
  ξL_iso : ∀ f : L.O, ‖ξL f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)
  ξL_mem : ∀ f, ξL f ∈ L.KK
  ξL_c : ∀ f f' : L.O, (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = subst c₀ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) → ξL f' = L.ξ f
  ξL_L : ∀ (h : K) (f : L.O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = ΦL h → ξL f = L.η h
  ε : Fin n → L.KK
  ε_eq : ∀ m (f : L.O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = X m → (ε m : E.Q) = ξL f
  opb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p ε
end

variable (k : Type u) [Field k] (p : ℕ)

def ExistsLayerFieldData : Prop := ForallTowerState k p fun hj S _ w => ∀ E (L : FieldTower S hj w E), Nonempty (LayerFieldData L)
def ExistsLayerOfFieldData : Prop := ForallTowerState k p fun hj S _ w => ∀ E (L : FieldTower S hj w E), Nonempty (LayerFieldData L) → Nonempty (TaylorData L)
def TaylorExpansionPreservesTower : Prop :=
  ∀ (j : ℕ) (P Q : Type u) [NormedField P] [IsUltrametricDist P] [CharP P p] [NormedField Q] [IsUltrametricDist Q]
    (O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (ξ : O →+* Q), (∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) → (∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) →
    ∀ (r : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (w' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), UniversalPolydiscs.IsArtinSchreierTower p r w →
      (∀ m, constantCoeff (w' m) = 0) →
      (∀ m I (f : O), I ≠ 0 → (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = hasseDeriv I (w m) → coeff I (w' m) = ξ f) → UniversalPolydiscs.IsArtinSchreierTower p r w'

end Desingularization.SemistableReduction.AffinoidFrames
