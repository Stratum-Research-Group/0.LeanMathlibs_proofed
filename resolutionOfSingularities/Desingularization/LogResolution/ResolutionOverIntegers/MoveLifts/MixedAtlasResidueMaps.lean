import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MixedChartAtlas
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.AdditivityDescent
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MixedPresentationAlgebraicity

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels

abbrev ChartCoordAlgebra (k : Type u) [Field k] (r M : ℕ) := MvPolynomial (Fin r ⊕ Fin M) k

structure MixedAtlasWithResidueMaps {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) where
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
  θA : ι → Fin M → K
  θB : ι → Fin M → K
  ω : ι → Fin E → K
  chart : ∀ i, Desingularization.LogRegularModels.IsAffineChart (A i) ∧ Desingularization.LogRegularModels.spec (A i) ⊆ F.X
  cover : ∀ R ∈ F.X, ∃ i, R ∈ Desingularization.LogRegularModels.spec (A i)
  sep : ∀ i, IsSeparatingTranscendenceBasis k (⟨M, E, X, θA i, ω i⟩ : MixedCoordinates K r) ∧ IsSeparatingTranscendenceBasis k (⟨M, E, X, θB i, ω i⟩ : MixedCoordinates K r)
  etale : ∀ i, IsEtaleOverCoordinates (A i) (⟨M, E, X, θA i, ω i⟩ : MixedCoordinates K r) ∧ IsEtaleOverCoordinates (A i) (⟨M, E, X, θB i, ω i⟩ : MixedCoordinates K r)
  T_mem : ∀ i, T ∈ A i
  T_ne : T ≠ 0
  T_X : T ∈ IntermediateField.adjoin k (Set.range X)
  r₀_pos : 0 < r₀
  π_eq : ∀ R ∈ F.X, T ^ r₀ ∈ F.π R ∧ F.π R ⊆ Desingularization.LogRegularModels.spanIn R {T ^ r₀}
  hom : ∀ i, IsHomogeneousCoordinates F.G (⟨M, E, X, θA i, ω i⟩ : MixedCoordinates K r) ∧ IsHomogeneousCoordinates F.G (⟨M, E, X, θB i, ω i⟩ : MixedCoordinates K r)
  T_hom : ∃ l, T ∈ F.G.pc l
  X_wt : ∃ (w : Fin r → Fin j → ℤ) (s : Fin r → Fin j), (∀ i, X i ∈ F.G.pc (w i)) ∧
    ∀ i i', w i (s i') = if i = i' then 1 else 0
  X_unit : ∀ R ∈ F.X, Desingularization.LogRegularModels.IsUnitIn R T → ∀ i, Desingularization.LogRegularModels.IsUnitIn R (X i)
  Esh : ι → Type u
  instCommRingSheet : ∀ i, CommRing (Esh i)
  instAlgebraChartCoordAlgebraSheet : ∀ i, Algebra (ChartCoordAlgebra k r M) (Esh i)
  instAlgebraBaseFieldSheet : ∀ i, Algebra k (Esh i)
  tower : ∀ i, IsScalarTower k (ChartCoordAlgebra k r M) (Esh i)
  ft : ∀ i, Algebra.FiniteType k (Esh i)
  unr : ∀ i, Algebra.FormallyUnramified (ChartCoordAlgebra k r M) (Esh i)
  s : ∀ i, Esh i →ₐ[k] A i ⧸ Ideal.span {(⟨T, T_mem i⟩ : A i)}
  t : ∀ i, Esh i →ₐ[k] A i ⧸ Ideal.span {(⟨T, T_mem i⟩ : A i)}
  s_X : ∀ i l, ∃ a : A i, (a : K) = X l ∧ s i (algebraMap (ChartCoordAlgebra k r M) (Esh i) (MvPolynomial.X (Sum.inl l))) = Ideal.Quotient.mk _ a
  s_θ : ∀ i m, ∃ a : A i, (a : K) = θA i m ∧ s i (algebraMap (ChartCoordAlgebra k r M) (Esh i) (MvPolynomial.X (Sum.inr m))) = Ideal.Quotient.mk _ a
  t_X : ∀ i l, ∃ a : A i, (a : K) = X l ∧ t i (algebraMap (ChartCoordAlgebra k r M) (Esh i) (MvPolynomial.X (Sum.inl l))) = Ideal.Quotient.mk _ a
  t_θ : ∀ i m, ∃ a : A i, (a : K) = θB i m ∧ t i (algebraMap (ChartCoordAlgebra k r M) (Esh i) (MvPolynomial.X (Sum.inr m))) = Ideal.Quotient.mk _ a
  lcA : ∀ i (P : Ideal (A i)), P.IsPrime → (⟨T, T_mem i⟩ : A i) ∈ P → ∀ f : A i, ∃ g h : A i, h ∉ P ∧ f * h - g ∈ P ∧
    Ideal.Quotient.mk (Ideal.span {(⟨T, T_mem i⟩ : A i)}) g ∈ Algebra.adjoin k (Set.range (s i) ∪ {y | ∃ b, ∃ a : A i, (a : K) = ω i b ∧ y = Ideal.Quotient.mk (Ideal.span {(⟨T, T_mem i⟩ : A i)}) a}) ∧
    Ideal.Quotient.mk (Ideal.span {(⟨T, T_mem i⟩ : A i)}) h ∈ Algebra.adjoin k (Set.range (s i) ∪ {y | ∃ b, ∃ a : A i, (a : K) = ω i b ∧ y = Ideal.Quotient.mk (Ideal.span {(⟨T, T_mem i⟩ : A i)}) a})
  lcB : ∀ i (P : Ideal (A i)), P.IsPrime → (⟨T, T_mem i⟩ : A i) ∈ P → ∀ f : A i, ∃ g h : A i, h ∉ P ∧ f * h - g ∈ P ∧
    Ideal.Quotient.mk (Ideal.span {(⟨T, T_mem i⟩ : A i)}) g ∈ Algebra.adjoin k (Set.range (t i) ∪ {y | ∃ b, ∃ a : A i, (a : K) = ω i b ∧ y = Ideal.Quotient.mk (Ideal.span {(⟨T, T_mem i⟩ : A i)}) a}) ∧
    Ideal.Quotient.mk (Ideal.span {(⟨T, T_mem i⟩ : A i)}) h ∈ Algebra.adjoin k (Set.range (t i) ∪ {y | ∃ b, ∃ a : A i, (a : K) = ω i b ∧ y = Ideal.Quotient.mk (Ideal.span {(⟨T, T_mem i⟩ : A i)}) a})
  ovlA : ∀ i l, ∀ R ∈ Desingularization.LogRegularModels.spec (A i) ∩ Desingularization.LogRegularModels.spec (A l), ∀ hT : T ∈ R, ∃ (E' : Type u) (_ : CommRing E') (_ : Algebra (ChartCoordAlgebra k r M) E')
    (_ : Algebra.FormallyUnramified (ChartCoordAlgebra k r M) E') (σ : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}),
    (∀ c : k, σ (algebraMap (ChartCoordAlgebra k r M) E' (MvPolynomial.C c)) = algebraMap k (R ⧸ Ideal.span {(⟨T, hT⟩ : R)}) c) ∧
    (∀ q, ∃ a : R, (a : K) = Sum.elim X (θA l) q ∧ σ (algebraMap (ChartCoordAlgebra k r M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) ∧
    ∀ m, ∃ a : R, (a : K) = θA i m ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) a ∈ Set.range σ
  ovlB : ∀ i l, ∀ R ∈ Desingularization.LogRegularModels.spec (A i) ∩ Desingularization.LogRegularModels.spec (A l), ∀ hT : T ∈ R, ∃ (E' : Type u) (_ : CommRing E') (_ : Algebra (ChartCoordAlgebra k r M) E')
    (_ : Algebra.FormallyUnramified (ChartCoordAlgebra k r M) E') (σ : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}),
    (∀ c : k, σ (algebraMap (ChartCoordAlgebra k r M) E' (MvPolynomial.C c)) = algebraMap k (R ⧸ Ideal.span {(⟨T, hT⟩ : R)}) c) ∧
    (∀ q, ∃ a : R, (a : K) = Sum.elim X (θB l) q ∧ σ (algebraMap (ChartCoordAlgebra k r M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) ∧
    ∀ m, ∃ a : R, (a : K) = θB i m ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) a ∈ Set.range σ
  addF : ∀ i l, ∀ R ∈ Desingularization.LogRegularModels.spec (A i) ∩ Desingularization.LogRegularModels.spec (A l), ∀ hT : T ∈ R, ∀ p : Presentation k K, IsMixedPresentation (⟨M, E, X, θA i, ω i⟩ : MixedCoordinates K r) T p →
    ∃ (E' : Type u) (_ : CommRing E') (_ : Algebra (ChartCoordAlgebra k r M) E') (_ : Algebra.FormallyUnramified (ChartCoordAlgebra k r M) E')
      (tl : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}) (Ψ : E' →+* MvPowerSeries (Fin p.N) E'),
      (∀ c : k, tl (algebraMap (ChartCoordAlgebra k r M) E' (MvPolynomial.C c)) = algebraMap k (R ⧸ Ideal.span {(⟨T, hT⟩ : R)}) c) ∧
      (∀ q, ∃ a : R, (a : K) = Sum.elim X (θB l) q ∧ tl (algebraMap (ChartCoordAlgebra k r M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) ∧
      (∀ m, ∃ a : R, (a : K) = θB l m ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) a ∈ Set.range tl) ∧
      ∀ (a : R) (e : E') (ha : CoeffsIn (R : Set K) (p.τ a)), Ideal.Quotient.mk _ a = tl e →
        reduceMod R ⟨T, hT⟩ (p.τ a) ha = MvPowerSeries.map tl (Ψ e)

attribute [instance] MixedAtlasWithResidueMaps.instCommRingSheet MixedAtlasWithResidueMaps.instAlgebraChartCoordAlgebraSheet MixedAtlasWithResidueMaps.instAlgebraBaseFieldSheet MixedAtlasWithResidueMaps.tower MixedAtlasWithResidueMaps.ft MixedAtlasWithResidueMaps.unr

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
