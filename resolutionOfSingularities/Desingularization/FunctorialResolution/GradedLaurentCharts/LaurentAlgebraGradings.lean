import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
universe u

section

open AddMonoidAlgebra

abbrev _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (K : Type u) [Field K] (r : ℕ) : Type u := AddMonoidAlgebra K (Fin r → ℤ)

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (n : Fin r → ℤ) : Prop := (f.coeff.support : Set (Fin r → ℤ)) ⊆ {n}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : Prop := ∃ n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f n

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt (D : Fin r) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : Prop := ∃ n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f n ∧ Odd (n D)

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Prop :=
  ∀ f ∈ R, ∀ n : Fin r → ℤ, (AddMonoidAlgebra.single n (f.coeff n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (P : Ideal R) : Prop :=
  ∀ f : R, f ∈ P → ∀ (n : Fin r → ℤ) (h : (AddMonoidAlgebra.single n ((f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R), (⟨_, h⟩ : R) ∈ P

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Set R := {f | _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Ideal R := Ideal.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R)

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K] (r : ℕ) (D : Fin r) :
    Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  (AddMonoidAlgebra.mapDomainAlgHom k K (Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) D).ker.subtype).range

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := R ⊓ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt {R : Type u} [CommRing R] (P : Ideal R) [P.IsPrime] {d : ℕ} (y : Fin d → R) : Prop :=
  Ideal.span (Set.range (fun j => algebraMap R (Localization.AtPrime P) (y j))) =
      IsLocalRing.maximalIdeal (Localization.AtPrime P) ∧
    ringKrullDim (Localization.AtPrime P) = d

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExtendsToGradedParameters (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {s : ℕ} (e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : Prop :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R ∧ IsNoetherianRing R ∧ (∀ i, e i ∈ R ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (e i)) ∧
    ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P →
      IsRegularLocalRing (Localization.AtPrime P) ∧
      ∃ (d : ℕ) (y : Fin d → R), (∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y ∧
        ∃ σ : {i : Fin s // ∀ h : e i ∈ R, (⟨e i, h⟩ : R) ∈ P} → Fin d, Function.Injective σ ∧
          ∀ i, (y (σ i) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = e i.1

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c : K) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := AddMonoidAlgebra.single (-n) c⁻¹

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddBlowupChart (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) :
    Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun f : R => (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R)

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousParametersExtend : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R → IsNoetherianRing R → ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P →
      IsRegularLocalRing (Localization.AtPrime P) → ∀ (s : ℕ) (e : Fin s → R), (∀ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (e i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) →
      (∃ (d : ℕ) (y : Fin d → R) (σ : Fin s → Fin d), Function.Injective σ ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y ∧ ∀ i, y (σ i) = e i) →
      ∃ (d : ℕ) (y : Fin d → R) (σ : Fin s → Fin d), Function.Injective σ ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y ∧ (∀ i, y (σ i) = e i) ∧
        ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddIdealGeneratedByOddParameters : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R → IsNoetherianRing R → ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ≤ P →
      ∀ (d : ℕ) (y : Fin d → R), (∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y →
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap R (Localization.AtPrime P)) =
          Ideal.span ((fun j => algebraMap R (Localization.AtPrime P) (y j)) '' {j | _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)})

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
