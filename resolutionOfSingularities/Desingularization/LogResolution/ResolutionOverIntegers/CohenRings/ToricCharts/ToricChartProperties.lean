import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SubalgebraToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def ToricChartMonomialProperties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A : Subalgebra Λ K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (e : Fin r → Kˣ) (α : Fin r → ℤ), ¬ IsUnit (p : Λ) → SubalgebraToricChart p A Q e α → ∀ R ∈ spec A,
  (∀ f ∈ R, f ≠ 0 → ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h ∧ f = ∑ q ∈ s, unitMonomial e q * h q) ∧
  (∀ lam : (Fin r → ℤ) →+ ℤ, (∀ q ∈ Q, 0 ≤ lam q) → (∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → lam q = 0) →
    (∀ q ∈ Q, unitMonomial e q ∈ nonUnitsIn R → 0 < lam q) →
    ∃ v : K → WithTop ℤ, (∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g)) ∧
      (∀ f ∈ R, v f = ⊤ ↔ f = 0) ∧
      ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
        v (∑ q ∈ s, unitMonomial e q * h q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ))) ∧
  (∀ m ∈ R, m ≠ 0 → (∃ n : ℕ, unitMonomial e (n • α) / m ∈ R) → ∃ q ∈ Q, ∃ u, IsUnitIn R u ∧ m = u * unitMonomial e q) ∧
  (∀ E, IsMonoidIdeal Q E → ∀ q ∈ Q, unitMonomial e q ∈ monomialSpanOfSet R e E ↔ ∃ b ∈ Q, IsUnitIn R (unitMonomial e b) ∧ q + b ∈ E) ∧
  (∀ E E', IsMonoidIdeal Q E → IsMonoidIdeal Q E' →
    monomialSpanOfSet R e E ∩ monomialSpanOfSet R e E' = monomialSpanOfSet R e (E ∩ E') ∧
    ∀ q ∈ Q, {f | f ∈ R ∧ unitMonomial e q * f ∈ monomialSpanOfSet R e E} = monomialSpanOfSet R e {b | b ∈ Q ∧ q + b ∈ E}) ∧
  (∀ E, IsMonoidIdeal Q E → ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
    ((∑ q ∈ s, unitMonomial e q * h q) ∈ monomialSpanOfSet R e E ↔ ∀ q ∈ s, unitMonomial e q ∈ monomialSpanOfSet R e E))

def ToricChartIsLogRegular : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (π : IdealSheaf Λ K) (A : Subalgebra Λ K) {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ), ¬ IsUnit (p : Λ) → SubalgebraToricChart p A Q e α →
  (∀ R' ∈ spec A, radicalIn R' (π R') = radicalIn R' {unitMonomial e α}) →
  ∀ R' ∈ spec A, unitMonomial e α ∈ nonUnitsIn R' → ∃ C : LogCoordinates R' (π R'),
    ∀ a ∈ C.Q, ∃ q ∈ Q, ∃ u, IsUnitIn R' u ∧ unitMonomial C.e a = u * unitMonomial e q

def ToricChartBaseChange : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A : Subalgebra Λ K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (e : Fin r → Kˣ) (α : Fin r → ℤ), ¬ IsUnit (p : Λ) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → SubalgebraToricChart p A Q e α →
  ∀ (l : ℕ) (K' : Type u) [Field K'] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K'] (tt : Fin l → K'ˣ),
  AlgebraicIndependent K (fun i => (tt i : K')) → IntermediateField.adjoin K (Set.range fun i => (tt i : K')) = ⊤ →
  ∀ Q' : AddSubmonoid (Fin (r + l) → ℤ), IsToric Q' → (∀ q ∈ Q, Fin.append q 0 ∈ Q') →
  IsInterior Q' (Fin.append α 0) →
  ∀ e' : Fin (r + l) → K'ˣ, e' = Fin.append (fun i => Units.map (algebraMap K K' : K →* K') (e i)) tt →
  ∀ A' : Subalgebra Λ K', A' = Algebra.adjoin Λ ((mapToExtensionField (K' := K') A : Set K') ∪ {f | ∃ q ∈ Q', f = unitMonomial e' q}) →
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A' ∧ Nonempty (SubalgebraToricChart p A' Q' e' (Fin.append α 0)) ∧
    ∀ Q'' : AddSubmonoid (Fin (r + l) → ℤ), Q'' ≤ Q' → (∀ q ∈ Q', ∃ n : ℕ, 0 < n ∧ n • q ∈ Q'') →
      A' = normalization (Algebra.adjoin Λ ((mapToExtensionField (K' := K') A : Set K') ∪ {f | ∃ q ∈ Q'', f = unitMonomial e' q}))

def ExistsToricChartOfPrincipal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (π : IdealSheaf Λ K) (A R : Subalgebra Λ K) (Sg : Set K),
    ¬ IsUnit (p : Λ) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → R ∈ spec A → Sg.Finite → IsGeneratedOn A π Sg → (∀ R' ∈ spec A, (p : K) ∈ π R') →
    (∀ R' ∈ spec A, ∀ i, algebraMap Λ K (t i) ∈ π R') → (1 : K) ∉ π R → IsPrincipalAt π R →
  ∀ C : LogCoordinates R (π R), ∃ s ∈ A, IsUnitIn R s ∧ ∃ α : Fin C.r → ℤ,
    (∃ T : SubalgebraToricChart p (away A s) C.Q C.e α, ∀ i, ∃ j, T.y j = C.y i) ∧
    ∀ R' ∈ spec (away A s), π R' = spanIn R' {unitMonomial C.e α}

def ToricChartCriterion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (π : IdealSheaf Λ K) (A : Subalgebra Λ K) (P : Ideal A) [P.IsPrime]
    (Sg : Set K) {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ) (y : Fin c → K),
    ¬ IsUnit (p : Λ) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → Sg.Finite → IsGeneratedOn A π Sg → IsToric Q → ∀ hα : IsInterior Q α,
    ∀ (hQA : ∀ q ∈ Q, unitMonomial e q ∈ A) (hyA : ∀ i, y i ∈ A),
    π (localizationAt A P) = spanIn (localizationAt A P) {unitMonomial e α} → unitMonomial e α ∈ nonUnitsIn (localizationAt A P) → (p : K) ∈ π (localizationAt A P) →
    (∀ i, algebraMap Λ K (t i) ∈ π (localizationAt A P)) → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p (localizationAt A P) (r + c) →
    (∀ ω : Ω[(A ⧸ Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A)})⁄ℤ], ∃ g : A, g ∉ P ∧
      Ideal.Quotient.mk (Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A)}) g • ω ∈
        Submodule.span (A ⧸ Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A)})
          ({ω' | ∃ (q : Fin r → ℤ) (hq : q ∈ Q), ω' = KaehlerDifferential.D ℤ (A ⧸ Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A)})
              (Ideal.Quotient.mk _ ⟨unitMonomial e q, hQA q hq⟩)} ∪
            Set.range fun j => KaehlerDifferential.D ℤ (A ⧸ Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A)})
              (Ideal.Quotient.mk _ ⟨y j, hyA j⟩))) →
    ∃ s ∈ A, IsUnitIn (localizationAt A P) s ∧ (∃ T : SubalgebraToricChart p (away A s) Q e α, ∀ i, ∃ j, T.y j = y i) ∧
      ∀ R' ∈ spec (away A s), π R' = spanIn R' {unitMonomial e α}

def ToricChartCriterionOfFG : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (π : IdealSheaf Λ K) (A : Subalgebra Λ K) (P : Ideal A) [P.IsPrime]
    (Sg : Set K) {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ) (y : Fin c → K),
    ¬ IsUnit (p : Λ) → A.FG → IsFractionField A → Sg.Finite → IsGeneratedOn A π Sg → IsToric Q → ∀ hα : IsInterior Q α,
    ∀ (hQA : ∀ q ∈ Q, unitMonomial e q ∈ A) (hyA : ∀ i, y i ∈ A),
    π (localizationAt A P) = spanIn (localizationAt A P) {unitMonomial e α} → unitMonomial e α ∈ nonUnitsIn (localizationAt A P) → (p : K) ∈ π (localizationAt A P) →
    (∀ i, algebraMap Λ K (t i) ∈ π (localizationAt A P)) → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p (localizationAt A P) (r + c) →
    (∀ ω : Ω[(A ⧸ Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A)})⁄ℤ], ∃ g : A, g ∉ P ∧
      Ideal.Quotient.mk (Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A)}) g • ω ∈
        Submodule.span (A ⧸ Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A)})
          ({ω' | ∃ (q : Fin r → ℤ) (hq : q ∈ Q), ω' = KaehlerDifferential.D ℤ (A ⧸ Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A)})
              (Ideal.Quotient.mk _ ⟨unitMonomial e q, hQA q hq⟩)} ∪
            Set.range fun j => KaehlerDifferential.D ℤ (A ⧸ Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A)})
              (Ideal.Quotient.mk _ ⟨y j, hyA j⟩))) →
    ∃ s ∈ A, IsUnitIn (localizationAt A P) s ∧ (∃ T : SubalgebraToricChart p (away A s) Q e α, ∀ i, ∃ j, T.y j = y i) ∧
      ∀ R' ∈ spec (away A s), π R' = spanIn R' {unitMonomial e α}

def ToricChartGaussNormSupermultiplicative : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A : Subalgebra Λ K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (e : Fin r → Kˣ) (α : Fin r → ℤ), ¬ IsUnit (p : Λ) → SubalgebraToricChart p A Q e α → ∀ R ∈ spec A,
  ∀ W : (Fin r → ℤ) → ℝ, (∀ q ∈ Q, 0 < W q) → (∀ q ∈ Q, W q ≤ 1) → (∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → W q = 1) →
    (∀ a ∈ Q, ∀ b ∈ Q, W (a + b) = W a * W b) →
  ∀ (s s' s'' : Finset (Fin r → ℤ)) (h h' h'' : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h → IsReducedMonomialExpansion R e Q s' h' →
    IsReducedMonomialExpansion R e Q s'' h'' →
    (∑ q ∈ s, unitMonomial e q * h q) * (∑ q ∈ s', unitMonomial e q * h' q) = ∑ q ∈ s'', unitMonomial e q * h'' q →
    ∀ x0 ∈ s, (∀ q ∈ s, W q ≤ W x0) → ∀ y0 ∈ s', (∀ q ∈ s', W q ≤ W y0) → ∃ q ∈ s'', W x0 * W y0 ≤ W q

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
