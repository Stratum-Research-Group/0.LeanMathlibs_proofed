import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.Definitions
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsSncGradedChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) {t : ℕ} (e : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : Prop :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R ∧ IsNoetherianRing R ∧ π ∈ R ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous π ∧ (∀ i, e i ∈ R ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (e i)) ∧
    ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P →
      IsRegularLocalRing (Localization.AtPrime P) ∧
      ∃ (d : ℕ) (y : Fin d → R) (S : Finset (Fin d)), (∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y ∧
        (∀ hπ : π ∈ R, Ideal.span {algebraMap R (Localization.AtPrime P) ⟨π, hπ⟩} =
          Ideal.span {algebraMap R (Localization.AtPrime P) (∏ j ∈ S, y j)}) ∧
        ∃ σ : {i : Fin t // ∀ h : e i ∈ R, (⟨e i, h⟩ : R) ∈ P} → Fin d, Function.Injective σ ∧
          (∀ i, (y (σ i) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = e i.1) ∧ ∀ i, σ i ∉ S

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (P : Ideal R) [P.IsPrime] : ℕ := by
  classical exact if h : π ∈ R then _root_.Desingularization.FunctorialResolution.SncCharts.minimalPrimeCount (Ideal.span {algebraMap R (Localization.AtPrime P) ⟨π, h⟩}) else 0

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s : ℕ) : Ideal R :=
  sInf {P : Ideal R | ∃ _ : P.IsPrime, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P ∧ s ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π P}

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s : ℕ) (c : K) (n : Fin r → ℤ) :
    Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
    (fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s : Set R))

def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.CentreBlowupLowersBranchCount : Prop :=
  ∀ (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [Algebra.FiniteType k R] (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) {t : ℕ} (e : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s : ℕ),
    2 ≤ s → _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsSncGradedChart R π e →
    (∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P → _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π P ≤ s) →
    ∀ (c : K) (n : Fin r → ℤ), c ≠ 0 → ∀ hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R,
      (⟨_, hg⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s →
      Algebra.FiniteType k (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n) ∧
      ∃ π' ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n, π' * (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ s = π ∧
        _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsSncGradedChart (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n) π' (Fin.snoc e (AddMonoidAlgebra.single n c)) ∧
        ∀ (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n)) [Q.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n) Q →
          _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n) π' Q ≤ s - 1

def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.SncChartOfBranchCountOne : Prop :=
  ∀ (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) {t : ℕ} (e : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r),
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsSncGradedChart R π e → (∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P → _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π P ≤ 1) →
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExtendsToGradedParameters R (Fin.snoc e π)

def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.CentreGeneratedByMonomials : Prop :=
  ∀ (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [IsNoetherianRing R]
    (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s : ℕ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R →
    ∃ L : List R, (∀ x ∈ L, ∃ (n : Fin r → ℤ) (c : K), c ≠ 0 ∧ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = AddMonoidAlgebra.single n c) ∧
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s = Ideal.span {x | x ∈ L}

def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.CentreBlowupChartPreservesNormality : Prop :=
  ∀ (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    [Algebra.FiniteType k R] (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) {t : ℕ} (e : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s : ℕ),
    2 ≤ s → _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsSncGradedChart R π e →
    (∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P → _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π P ≤ s) →
    ∀ (c : K) (n : Fin r → ℤ), c ≠ 0 → ∀ hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R,
      (⟨_, hg⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent R ≤ R → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n) ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n

def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentreCommutesWithMonomialInversion : Prop :=
  ∀ (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [IsNoetherianRing R]
    (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s : ℕ) (c : K) (n : Fin r → ℤ), c ≠ 0 → AddMonoidAlgebra.single n c ∈ R → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R → π ∈ R →
    ∀ (hle : R ≤ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n})),
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n})) π s = (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s).map (Subalgebra.inclusion hle)

def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentreCommutesWithRegularFlatMaps : Prop :=
  ∀ (k : Type u) [Field k] (K K' : Type u) [Field K] [Field K'] [Algebra k K] [Algebra k K'] (r : ℕ)
    (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (R'' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) (ψ : R →+* R'') (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (π'' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)
    (hπ : π ∈ R) (hπ'' : π'' ∈ R''), ψ ⟨π, hπ⟩ = ⟨π'', hπ''⟩ → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous π'' → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R'' → IsNoetherianRing R'' →
    ∀ {t : ℕ} (e₀ : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (near : Ideal R'' → Prop) (s : ℕ), _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsSncGradedChart R π e₀ →
    (∀ (P : Ideal R'') [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R'' P → near P →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (P.comap ψ) ∧
      (Localization.localRingHom (P.comap ψ) P ψ rfl).Flat ∧
      ∃ (e : ℕ) (w : Fin e → R''), Ideal.span (((Localization.localRingHom (P.comap ψ) P ψ rfl) ''
          (maximalIdeal (Localization.AtPrime (P.comap ψ)) : Set _)) ∪
          Set.range (fun i => algebraMap R'' (Localization.AtPrime P) (w i))) = maximalIdeal (Localization.AtPrime P) ∧
        ringKrullDim (Localization.AtPrime P) = ringKrullDim (Localization.AtPrime (P.comap ψ)) + e) →
    ∀ (P : Ideal R'') [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R'' P → near P →
      (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R'' π'' s).map (algebraMap R'' (Localization.AtPrime P)) =
        ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s).map ψ).map (algebraMap R'' (Localization.AtPrime P))

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
