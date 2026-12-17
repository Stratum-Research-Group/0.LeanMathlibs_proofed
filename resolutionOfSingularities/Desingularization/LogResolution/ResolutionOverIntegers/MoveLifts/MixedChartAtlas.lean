import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MixedPresentations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MixedPresentationAlgebraicity
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels

structure MixedChartAtlas {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) where
  tor : Presentation k K
  isTor : IsTorusPresentation F.G tor
  r : ℕ
  X : Fin r → K
  T : K
  r₀ : ℕ
  M : ℕ
  E : ℕ
  ι : Type
  fin : Finite ι
  A : ι → Subalgebra k K
  CA : ι → MixedCoordinates K r
  CB : ι → MixedCoordinates K r
  chart : ∀ i, Desingularization.LogRegularModels.IsAffineChart (A i) ∧ Desingularization.LogRegularModels.spec (A i) ⊆ F.X
  cover : ∀ R ∈ F.X, ∃ i, R ∈ Desingularization.LogRegularModels.spec (A i)
  X_eq : ∀ i, (CA i).X = X ∧ (CB i).X = X
  dimN : ∀ i, (CA i).m = M ∧ (CB i).m = M ∧ (CA i).e = E ∧ (CB i).e = E
  sep : ∀ i, IsSeparatingTranscendenceBasis k (CA i) ∧ IsSeparatingTranscendenceBasis k (CB i)
  etale : ∀ i, IsEtaleOverCoordinates (A i) (CA i) ∧ IsEtaleOverCoordinates (A i) (CB i)
  T_mem : ∀ i, T ∈ A i
  T_ne : T ≠ 0
  T_X : T ∈ IntermediateField.adjoin k (Set.range X)
  r₀_pos : 0 < r₀
  π_eq : ∀ R ∈ F.X, T ^ r₀ ∈ F.π R ∧ F.π R ⊆ Desingularization.LogRegularModels.spanIn R {T ^ r₀}
  hom : ∀ i, IsHomogeneousCoordinates F.G (CA i) ∧ IsHomogeneousCoordinates F.G (CB i)
  T_hom : ∃ l, T ∈ F.G.pc l
  X_wt : ∃ (w : Fin r → Fin j → ℤ) (s : Fin r → Fin j), (∀ i, X i ∈ F.G.pc (w i)) ∧
    ∀ i i', w i (s i') = if i = i' then 1 else 0
  X_unit : ∀ R ∈ F.X, Desingularization.LogRegularModels.IsUnitIn R T → ∀ i, Desingularization.LogRegularModels.IsUnitIn R (X i)
  compatA : ∀ i l, ∀ R ∈ Desingularization.LogRegularModels.spec (A i) ∩ Desingularization.LogRegularModels.spec (A l), ∀ p : Presentation k K, IsMixedPresentation (CA l) T p →
    ∀ a, SeriesCongrMod R T (p.τ ((CA i).θ a)) ((CA i).θ a)
  compatB : ∀ i l, ∀ R ∈ Desingularization.LogRegularModels.spec (A i) ∩ Desingularization.LogRegularModels.spec (A l), ∀ p : Presentation k K, IsMixedPresentation (CB l) T p →
    ∀ a, SeriesCongrMod R T (p.τ ((CB i).θ a)) ((CB i).θ a)
  affA : ∀ i (p : Presentation k K), IsMixedPresentation (CA i) T p → IsOpenOnZeroLocusOverInvariantFunctions (A i) (CA i) T p
  affB : ∀ i (p : Presentation k K), IsMixedPresentation (CB i) T p → IsOpenOnZeroLocusOverInvariantFunctions (A i) (CB i) T p
  desc : ∀ i l, ∀ R ∈ Desingularization.LogRegularModels.spec (A i) ∩ Desingularization.LogRegularModels.spec (A l), ∀ p q : Presentation k K, IsMixedPresentation (CA i) T p → IsMixedPresentation (CB l) T q →
    ∀ a d, SeriesCongrMod R T (q.τ (coeff d (p.τ ((CB l).θ a)))) (coeff d (p.τ ((CB l).θ a)))

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
