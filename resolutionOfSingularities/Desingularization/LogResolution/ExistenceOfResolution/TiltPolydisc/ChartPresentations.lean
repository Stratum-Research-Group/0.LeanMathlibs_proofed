import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JacobianNormLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartPresentations
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUntiltChartPresentation {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K) (R : Subalgebra Λ K) {S' : Type u} [CommRing S']
    (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'))
    (A' : Subalgebra Λ K) (σ' : S' →+* A') (z : Ideal S') (δ : Fin D.n → ℕ) (f₀ : K) : Prop :=
  L.Φ = Lb.Φ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A' ∧ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A' ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K)) ∧
  Function.Surjective σ' ∧ RingHom.ker σ' = Ideal.span {C'.equation p} ∧
  (∀ (s : D.S) (x : D.R), D.ι x = Ideal.Quotient.mk _ s → ((σ' (L.Φ s) : A') : K) = (x : K)) ∧
  (∃ algΛ' : Λ →+* S', algΛ'.FiniteType ∧ L.Φ.comp D.algΛ = algΛ') ∧
  z.IsPrime ∧ (p : S') ∈ z ∧ C'.equation p ∈ z ∧ (∀ i ∈ C'.xs, C'.coord i ∈ z) ∧
  (∀ a : A', (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R ↔ ∃ s ∈ z, σ' s = a) ∧
  f₀ ∈ T ∧ (∀ l, l ∉ C'.xs → δ l = 0) ∧
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' (T : Set K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {f₀} ∧
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {f₀} = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {((σ' (∏ l, C'.coord l ^ δ l) : A') : K)} ∧
  (∀ s' : S', ∃ (m : ℕ) (u a a₁ : K), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn A' u ∧ a ∈ D.R ∧ a₁ ∈ D.R ∧
    a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.R ((Submodule.span D.R (T : Set K) ^ m : Submodule D.R K) : Set K) ∧
    a₁ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.R ((Submodule.span D.R (T : Set K) ^ m : Submodule D.R K) : Set K) ∧
    f₀ ^ m * u = a₁ ∧ f₀ ^ m * u * ((σ' s' : A') : K) = a) ∧
  (∀ i ∈ C'.xs, (Ideal.span {(p : S'), C'.coord i}).IsPrime) ∧
  (∃ (hAR : A' ≤ R) (_ : IsLocalRing R), IsRegularLocalRing R ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => (⟨((σ' (C'.coord (C'.xs.orderEmbOfFin rfl i)) : A') : K),
      hAR (σ' (C'.coord (C'.xs.orderEmbOfFin rfl i))).2⟩ : R))) ∧
  ∃ (hz : (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).IsPrime),
    letI := hz
    IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')})))) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => algebraMap _ (Localization.AtPrime
      (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')})))) (Ideal.Quotient.mk (Ideal.span {(p : S')})
        (C'.coord (C'.xs.orderEmbOfFin rfl i))))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltChartPresentation {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (Tb : Finset Kb) (Rb : Subalgebra kb Kb) {S' : Type u} [CommRing S']
    (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'))
    (A' : Subalgebra kb Kb) (σ' : S' →+* A') (z : Ideal S') (δ : Fin D.n → ℕ) (f₀ : Kb) : Prop :=
  L.Φ = Lb.Φ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A' ∧ Rb ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A' ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb)) ∧
  Function.Surjective σ' ∧ RingHom.ker σ' = Ideal.span {(p : S')} ∧
  (∀ (s : D.S) (x : D.Rb), D.ιb x = Ideal.Quotient.mk _ s → ((σ' (L.Φ s) : A') : Kb) = (x : Kb)) ∧
  (∃ algΛ' : Λ →+* S', algΛ'.FiniteType ∧ L.Φ.comp D.algΛ = algΛ') ∧
  z.IsPrime ∧ (p : S') ∈ z ∧ C'.equation p ∈ z ∧ (∀ i ∈ C'.xs, C'.coord i ∈ z) ∧
  (∀ a : A', (a : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb ↔ ∃ s ∈ z, σ' s = a) ∧
  f₀ ∈ Tb ∧ (∀ l, l ∉ C'.xs → δ l = 0) ∧
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' (Tb : Set Kb) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {f₀} ∧
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {f₀} = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {((σ' (∏ l, C'.coord l ^ δ l) : A') : Kb)} ∧
  (∀ s' : S', ∃ (m : ℕ) (u a a₁ : Kb), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn A' u ∧ a ∈ D.Rb ∧ a₁ ∈ D.Rb ∧
    a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.Rb ((Submodule.span D.Rb (Tb : Set Kb) ^ m : Submodule D.Rb Kb) : Set Kb) ∧
    a₁ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.Rb ((Submodule.span D.Rb (Tb : Set Kb) ^ m : Submodule D.Rb Kb) : Set Kb) ∧
    f₀ ^ m * u = a₁ ∧ f₀ ^ m * u * ((σ' s' : A') : Kb) = a) ∧
  (∀ i ∈ C'.xs, (Ideal.span {(p : S'), C'.coord i}).IsPrime) ∧
  (∃ (hAR : A' ≤ Rb) (_ : IsLocalRing Rb), IsRegularLocalRing Rb ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => (⟨((σ' (C'.coord (C'.xs.orderEmbOfFin rfl i)) : A') : Kb),
      hAR (σ' (C'.coord (C'.xs.orderEmbOfFin rfl i))).2⟩ : Rb))) ∧
  ∃ (hz : (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))).IsPrime),
    letI := hz
    IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => algebraMap _ (Localization.AtPrime
      (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))) (Ideal.Quotient.mk (Ideal.span {C'.equation p})
        (C'.coord (C'.xs.orderEmbOfFin rfl i))))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LiftsAgreeOnTiltOrUntiltChart (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (C_o C_s : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C'_o C'_s : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L_o : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C_o C'_o) (L_s : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C_s C'_s)
    (Del : S') (μ : Fin n → ℕ),
    L_o.Φ = L_s.Φ →
    ((C_o = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C_s ∧ C'_o = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'_s) ∨ (C_s = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C_o ∧ C'_s = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'_o)) →
    (∀ (C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C₁' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C₁ C₁'), (C₁ = C_o ∧ C₁' = C'_o ∧ HEq L₁ L_o) ∨
        (C₁ = C_s ∧ C₁' = C'_s ∧ HEq L₁ L_s) →
      ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O) (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
        (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C₁' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C₁' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
      (∀ i, J' (L₁.Φ (C₁.coord i)) = algebraMap (WittVector p O) _ (j' (L₁.Φ (C₁.coord i))) +
        algebraMap (WittVector p O) _ (j' (L₁.Φ (C₁.logCoordOrOne i))) * E i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j' Del) →
    (∀ (C₁' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'), C₁' = C'_o ∨ C₁' = C'_s → ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C₁' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C₁'.equation p)) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁'.equation p)) (j' Del) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁'.equation p)) (j' (∏ l, C₁'.coord l ^ μ l)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁'.equation p)) (j' (∏ l, C₁'.coord l ^ C₁'.α l)) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁'.equation p)) (j' (∏ l, C₁'.coord l ^ μ l)) ^ 2) →
    (∀ s' : S', ∃ (s s₁ : S) (v : S') (M : ℕ),
      L_s.Φ s₁ * v - L_s.Φ (∏ l, C_s.coord l ^ C_s.α l) ^ M ∈ Ideal.span {C'_s.equation p} ∧
      L_s.Φ s₁ * s' - L_s.Φ s ∈ Ideal.span {C'_s.equation p}) →
    ∀ (j₁ j₂ : S' →+* WittVector p O) (τ₁ τ₂ : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C'_o j₁ τ₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C'_o j₂ τ₂ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₁ (C'_o.equation p)) →
      Ideal.span {j₂ (C'_o.equation p)} = Ideal.span {j₁ (C'_o.equation p)} →
      (∀ s : S, j₁ (L_o.Φ s) - j₂ (L_o.Φ s) ∈ Ideal.span {j₁ (C'_o.equation p)}) →
      ∀ s' : S', j₁ s' - j₂ s' ∈ Ideal.span {j₁ (C'_o.equation p)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormBoundOnIntegralClosure (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (k K : Type u) [CommRing k] [Field K] [Algebra k K] (n : ℕ) (S : Type u) [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (R : Subalgebra k K) (ιR : R →+* S ⧸ Ideal.span {C.equation p}) (T : Finset K) (Ts : K → S) (m : ℕ) (a : K) (as : S)
    (hT : ∀ f ∈ T, f ∈ R), (∀ f (hf : f ∈ T), Ideal.Quotient.mk _ (Ts f) = ιR ⟨f, hT f hf⟩) →
    ∀ (ha : a ∈ R), Ideal.Quotient.mk _ as = ιR ⟨a, ha⟩ →
    a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R ((Submodule.span R (T : Set K) ^ m : Submodule R K) : Set K) →
    ∀ (j : S →+* WittVector p O) (τ₀ : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p)) →
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j as) : ℝ) ≤ (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (Ts f)) : ℝ)) ^ m

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValueLeLiftsToCenteredValuations (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (n : ℕ) (S' : Type u) [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S')
    (A' : Subalgebra Λ K) (σ' : S' →+* A') (R : Subalgebra Λ K) (a b : S'),
    Function.Surjective σ' → RingHom.ker σ' = Ideal.span {C'.equation p} → R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A' →
    (∀ i ∈ C'.xs, ((σ' (C'.coord i) : A') : K) ≠ 0) → ((σ' (∏ l, C'.coord l ^ C'.α l) : A') : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R →
    (∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C'.equation p)) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' a) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' b)) →
    ∀ w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm Λ K, w.R = ⊤ → w.IsCentredAt R → w.v ((σ' a : A') : K) ≤ w.v ((σ' b : A') : K)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValueLeLiftsToCenteredValuations (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (kb : Type u) [CommRing kb] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (Kb : Type u) [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb] (n : ℕ) (S' : Type u) [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S')
    (A' : Subalgebra kb Kb) (σ' : S' →+* A') (R : Subalgebra kb Kb) (a b : S'),
    Function.Surjective σ' → RingHom.ker σ' = Ideal.span {(p : S')} → R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A' →
    (∀ i ∈ C'.xs, ((σ' (C'.coord i) : A') : Kb) ≠ 0) → ((σ' (∏ l, C'.coord l ^ C'.α l) : A') : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R →
    (∀ τ' : S' →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' τ' → V.v (τ' a) ≤ V.v (τ' b)) →
    ∀ w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb, w.R = ⊤ → w.IsCentredAt R → w.v ((σ' a : A') : Kb) ≤ w.v ((σ' b : A') : Kb)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointAtPrime (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V →
  ∀ (n : ℕ) (S' : Type u) [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (q q₀ : Ideal S'), q.IsPrime → q₀.IsPrime → q₀ ≤ q →
    (p : S') ∈ q₀ → (∏ l, C'.coord l ^ C'.α l) ∈ q → (∀ i ∈ C'.xs, C'.coord i ∉ q₀) →
    ∃ τ' : S' →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' τ' ∧ (∀ s ∈ q₀, τ' s = 0) ∧ ∀ s, V.v (τ' s) < 1 ↔ s ∈ q

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrime (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (n : ℕ) (S' : Type u) [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (q q₀ : Ideal S'), q.IsPrime → q₀.IsPrime → q₀ ≤ q →
    C'.equation p ∈ q₀ → (p : S') ∈ q → (p : S') ∉ q₀ → (∏ l, C'.coord l ^ C'.α l) ∈ q → (∀ i ∈ C'.xs, C'.coord i ∉ q₀) →
    ∃ (j' : S' →+* WittVector p O) (τ' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C'.equation p)) ∧
      (∀ s ∈ q₀, j' s ∈ Ideal.span {j' (C'.equation p)}) ∧ ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' s) < 1 ↔ s ∈ q

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartPresentations
