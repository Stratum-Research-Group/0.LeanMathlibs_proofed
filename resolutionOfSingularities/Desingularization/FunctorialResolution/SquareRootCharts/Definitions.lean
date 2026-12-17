import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
namespace Desingularization.FunctorialResolution.SquareRootCharts.Definitions
universe u

section

def _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal {B : Type u} [CommRing B] [IsDomain B] (I : Ideal B) : Ideal B :=
  Ideal.span {x | ∃ a ∈ I, ∃ y : FractionRing B,
    (∀ b ∈ I, ∃ c : B, y * algebraMap B (FractionRing B) b = algebraMap B (FractionRing B) c) ∧
    algebraMap B (FractionRing B) x = algebraMap B (FractionRing B) a * y}

def _root_.Desingularization.FunctorialResolution.SquareRootCharts.TraceIdealCommutesWithFlatBaseChange : Prop :=
  ∀ (B C : Type u) [CommRing B] [CommRing C] [IsDomain B] [IsDomain C] [Algebra B C] [Module.Flat B C]
    [IsNoetherianRing B], Function.Injective (algebraMap B C) → ∀ I : Ideal B,
    _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal (I.map (algebraMap B C)) = (_root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal I).map (algebraMap B C)

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceProductCenter {A B : Type u} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] {r : ℕ} (IS : Ideal A)
    (ID : Fin r → Ideal A) (I : Ideal A) : Ideal B :=
  IS.map (algebraMap A B) * (∏ D, _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal ((ID D).map (algebraMap A B))) * _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal (I.map (algebraMap A B))

abbrev _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials (B : Type u) [CommRing B] (r : ℕ) : Type u := MvPolynomial (Fin r ⊕ Fin r) B

abbrev _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverLocalization (B : Type u) [CommRing B] (r : ℕ) : Type u :=
  Localization.Away (∏ D : Fin r, (MvPolynomial.X (Sum.inr D) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r))

abbrev _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover {B : Type u} [CommRing B] {r : ℕ} (l : Fin r → B) : Type u :=
  _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverLocalization B r ⧸ Ideal.span (Set.range fun D : Fin r =>
    algebraMap (_root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverLocalization B r)
      ((MvPolynomial.X (Sum.inl D)) ^ 2 - MvPolynomial.X (Sum.inr D) * MvPolynomial.C (l D)))

def _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCoverRegularity : Prop :=
  ∀ (B : Type u) [CommRing B] [IsLocalRing B] [IsRegularLocalRing B] {r : ℕ} (l : Fin r → B) (m : ℕ)
    (z : Fin m → B), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal B → ringKrullDim B = m →
    (∃ σ : {D : Fin r // ¬ IsUnit (l D)} → Fin m, Function.Injective σ ∧ ∀ D, l D.1 = z (σ D)) →
    ∀ (P : Ideal (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l)) [P.IsPrime],
      P.comap (algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l)) = IsLocalRing.maximalIdeal B → IsRegularLocalRing (Localization.AtPrime P)

def _root_.Desingularization.FunctorialResolution.SquareRootCharts.rootReesPiece {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {r : ℕ} (𝔠 IS : Ideal A) (ID : Fin r → Ideal A)
    (ν : ℕ × ℕ) (a : Fin r → ℕ) : Set K :=
  {x | _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IsIntegralOverIdeal (𝔠 ^ (2 * (ν.1 + ν.2)) * IS ^ (2 * ν.2) * ∏ D, ID D ^ a D) (x ^ 2)}

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.rootReesMonomial {K : Type u} [CommRing K] {r : ℕ} (ν : ℕ × ℕ) (a : Fin r → ℕ) (x : K) :
    AddMonoidAlgebra K ((ℕ × ℕ) × (Fin r → ℕ)) :=
  AddMonoidAlgebra.single (ν, a) x

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.rootReesAlgebra {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {r : ℕ} (𝔠 IS : Ideal A)
    (ID : Fin r → Ideal A) : Subalgebra A (AddMonoidAlgebra K ((ℕ × ℕ) × (Fin r → ℕ))) :=
  Algebra.adjoin A {f | ∃ ν a x, x ∈ _root_.Desingularization.FunctorialResolution.SquareRootCharts.rootReesPiece (K := K) 𝔠 IS ID ν a ∧ f = _root_.Desingularization.FunctorialResolution.SquareRootCharts.rootReesMonomial ν a x}

structure _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootReesPoint {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {r : ℕ} (𝔠 IS : Ideal A)
    (ID : Fin r → Ideal A) (Λ : Type u) [CommRing Λ] where
  ev : _root_.Desingularization.FunctorialResolution.SquareRootCharts.rootReesAlgebra (K := K) 𝔠 IS ID →+* Λ
  good : ∃ (n n' : ℕ) (k : Fin r → ℕ) (m₁ m₂ : K) (mD : Fin r → K)
    (h₁ : m₁ ∈ _root_.Desingularization.FunctorialResolution.SquareRootCharts.rootReesPiece (K := K) 𝔠 IS ID (n + 1, 0) 0) (h₂ : m₂ ∈ _root_.Desingularization.FunctorialResolution.SquareRootCharts.rootReesPiece (K := K) 𝔠 IS ID (0, n' + 1) 0)
    (hD : ∀ D, mD D ∈ _root_.Desingularization.FunctorialResolution.SquareRootCharts.rootReesPiece (K := K) 𝔠 IS ID (0, 0) (Pi.single D (2 * (k D + 1)))),
    IsUnit (ev ⟨_root_.Desingularization.FunctorialResolution.SquareRootCharts.rootReesMonomial (n + 1, 0) 0 m₁, Algebra.subset_adjoin ⟨_, _, _, h₁, rfl⟩⟩ *
      ev ⟨_root_.Desingularization.FunctorialResolution.SquareRootCharts.rootReesMonomial (0, n' + 1) 0 m₂, Algebra.subset_adjoin ⟨_, _, _, h₂, rfl⟩⟩ *
      ∏ D, ev ⟨_root_.Desingularization.FunctorialResolution.SquareRootCharts.rootReesMonomial (0, 0) (Pi.single D (2 * (k D + 1))) (mD D), Algebra.subset_adjoin ⟨_, _, _, hD D, rfl⟩⟩)

structure _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootReesChartData {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {r : ℕ} (𝔠 IS : Ideal A)
    (ID : Fin r → Ideal A) where
  n : ℕ
  n' : ℕ
  k : Fin r → ℕ
  m₁ : K
  m₂ : K
  mD : Fin r → K
  h₁ : m₁ ∈ _root_.Desingularization.FunctorialResolution.SquareRootCharts.rootReesPiece (K := K) 𝔠 IS ID (n + 1, 0) 0
  h₂ : m₂ ∈ _root_.Desingularization.FunctorialResolution.SquareRootCharts.rootReesPiece (K := K) 𝔠 IS ID (0, n' + 1) 0
  hD : ∀ D, mD D ∈ _root_.Desingularization.FunctorialResolution.SquareRootCharts.rootReesPiece (K := K) 𝔠 IS ID (0, 0) (Pi.single D (2 * (k D + 1)))

end

end Desingularization.FunctorialResolution.SquareRootCharts.Definitions
