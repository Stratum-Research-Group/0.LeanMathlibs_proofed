import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate (D : Fin r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := AddMonoidAlgebra.single (Pi.single D 1) 1

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial (D : Fin r) (c : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := AddMonoidAlgebra.single (2 • Pi.single D 1) c

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ})

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) (Dset : Finset (Fin r)) : Prop :=
  ∀ f ∈ R, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam →
    ∃ v ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ, ∃ v' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ, ∃ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ,
      v * v' = 1 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous v ∧ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r ∧
      f = (∏ D ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ^ (Int.toNat (lam D % 2))) * v * g

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) : Ideal R :=
  Ideal.span {f : R | ∃ N : ℕ, ∃ h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ, (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * h ∧ 0 < N}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasEvenDegreeAt (D : Fin r) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : Prop := ∃ n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f n ∧ Even (n D)

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Ideal R :=
  Ideal.span {x : R | (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ G}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasNormalCrossingsAtGradedPrimes (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {s : ℕ} (zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Dset : Finset (Fin r))
    (dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Prop :=
  ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P →
    IsRegularLocalRing (Localization.AtPrime P) ∧
    ∃ (d : ℕ) (y : Fin d → R), (∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y ∧
      ∃ σ : {i : Fin s // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i) ≤ P} ⊕ {D : Fin r // D ∉ Dset ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D) ≤ P} → Fin d,
        Function.Injective σ ∧
        (∀ i, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i.1)).map (algebraMap R (Localization.AtPrime P)) =
          Ideal.span {algebraMap R (Localization.AtPrime P) (y (σ (Sum.inl i)))}) ∧
        ∀ D, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D.1)).map (algebraMap R (Localization.AtPrime P)) =
          Ideal.span {algebraMap R (Localization.AtPrime P) (y (σ (Sum.inr D)))}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {s : ℕ} (zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ)
    (τ : Fin r → K) (Dset : Finset (Fin r)) (dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Prop :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R ∧ IsNoetherianRing R ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasNormalCrossingsAtGradedPrimes R zG Dset dG ∧
    (∀ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i))) ∧ (∀ D ∉ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D))) ∧
    (∀ i, zG i ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) ∧ (∀ D ∉ Dset, dG D ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) ∧
    cπ ≠ 0 ∧ AddMonoidAlgebra.single nπ cπ ∈ R ∧
    (∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P →
      ((∀ h : AddMonoidAlgebra.single nπ cπ ∈ R, (⟨_, h⟩ : R) ∈ P) ↔ ∃ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i) ≤ P)) ∧
    (∀ f ∈ R, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 → ∀ D ∉ Dset, lam D = 0) ∧
    (∀ D ∈ Dset, ∀ D₀ ∉ Dset, ∀ P ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ).minimalPrimes, ¬ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D₀) ≤ P) ∧
    (∀ D ∈ Dset, τ D ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D) ∈ R ∧ AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ R ∧
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R) ∧
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariantHasAdaptedParameters : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (s : ℕ)
    (zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K) (Dset : Finset (Fin r))
    (dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG →
    ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P →
      ∃ (d : ℕ) (y : Fin d → R), (∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y ∧
        ∃ σ : ({i : Fin s // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i) ≤ P} ⊕ {D : Fin r // D ∉ Dset ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D) ≤ P}) ⊕
            {D : Dset // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D.1 R cπ nπ ≤ P} → Fin d,
          Function.Injective σ ∧
          (∀ i, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i.1)).map (algebraMap R (Localization.AtPrime P)) =
            Ideal.span {algebraMap R (Localization.AtPrime P) (y (σ (Sum.inl (Sum.inl i))))}) ∧
          (∀ D, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D.1)).map (algebraMap R (Localization.AtPrime P)) =
            Ideal.span {algebraMap R (Localization.AtPrime P) (y (σ (Sum.inl (Sum.inr D))))}) ∧
          (∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D.1.1 (y (σ (Sum.inr D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∧
            (∀ D' : {D : Dset // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D.1 R cπ nπ ≤ P}, D' ≠ D →
              _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasEvenDegreeAt D'.1.1 (y (σ (Sum.inr D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∧
            (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D.1.1 R cπ nπ).map (algebraMap R (Localization.AtPrime P)) =
              Ideal.span {algebraMap R (Localization.AtPrime P) (y (σ (Sum.inr D)))}) ∧
          (∀ (j : {i : Fin s // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i) ≤ P} ⊕ {D : Fin r // D ∉ Dset ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D) ≤ P})
            (D : {D : Dset // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D.1 R cπ nπ ≤ P}), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasEvenDegreeAt D.1.1 (y (σ (Sum.inl j)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Ideal R :=
  Ideal.span {x : R | ∃ f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, ∃ h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r, (∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, h * (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) ∧
    (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * h}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) :
    Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
    (fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' {x : R | x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R})

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (chart : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  {x | x ∈ chart ∧ ∃ N : ℕ, ∃ y ∈ Submodule.span chart {z | z ∈ G ∧ z ∈ chart},
    x * AddMonoidAlgebra.single n c ^ N = y}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupPreservesIteratedInversionInvariant : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (s : ℕ)
    (zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K) (Dset : Finset (Fin r))
    (dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r),
    D ∈ Dset → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG →
    ∀ (c : K) (n : Fin r → ℤ), c ≠ 0 → ∀ h : AddMonoidAlgebra.single n c ∈ R,
      (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n)
          (Fin.snoc (fun i => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) c n (zG i)) {AddMonoidAlgebra.single n c})
          (cπ * c) (nπ + n) τ Dset (fun D' => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) c n (dG D')) ∧
        ∀ (P : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n)) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) P →
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ≤ P →
          ∃ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n),
            (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n)).map (algebraMap _ (Localization.AtPrime P)) =
              Ideal.span {algebraMap _ (Localization.AtPrime P) z}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  {x | x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R ∧ ∃ h : x ∈ R, (⟨x, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  {x | x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R ∧ ∃ h : x ∈ R, (⟨x, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientPreservesIteratedInversionInvariant : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (s : ℕ)
    (zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K)
    (Dset : Finset (Fin r)) (dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r),
    D ∈ Dset → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG →
    (∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ≤ P →
      ∃ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap _ (Localization.AtPrime P)) =
        Ideal.span {algebraMap _ (Localization.AtPrime P) z}) →
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (fun i => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D R (zG i)) (cπ ^ 2 * τ D ^ (-(nπ D)))
      (2 • nπ - (nπ D) • (2 • Pi.single D 1)) τ (Dset.erase D)
      (fun D' => if D' = D then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D R cπ nπ else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D R (dG D'))

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
