import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RefinedStandardForm
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

def translatedCoordinate {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {l : IntermediateField k Ω} (S : MonomialChart w l) : Option S.Index → Ω := fun o => Option.elim o S.x0 S.parameter

noncomputable def specialization {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {ι : Type} (G : (MvPolynomial (Option ι) (valuationRing k w))[X]) (t : Option ι → Ω) :
    Polynomial Ω :=
  G.map (MvPolynomial.aeval t).toRingHom

noncomputable def centerCoordinateAt {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.Index) (z : Ω) : Ω :=
  Sum.elim (fun ii => algebraMap k Ω S.π / (z * ∏ j ∈ Finset.univ.erase ii, S.x j)) (fun _ => S.x0) i

noncomputable def update {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.Index) (z : Ω) : Option S.Index → Ω := by
  classical exact fun o => Option.elim o (centerCoordinateAt S i z) (Function.update S.parameter i z)

def grading {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.Index) (T : Ω) : Set Ω :=
  insert T (S.parameter '' {j | j ≠ i})

def valuationAt {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.Index) (z : Ω) : Ω :=
  Sum.elim (fun _ => z) (fun _ => 1) i

def HasSeparableJacobian (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] : Prop :=
  ∀ (F : IntermediateField k Ω) (P : Fin 2 → MvPolynomial (Fin 2) Ω) (z : Fin 2 → Ω),
    (∀ i d, (P i).coeff d ∈ F) → (∀ i, MvPolynomial.eval z (P i) = 0) →
    Matrix.det (Matrix.of fun i j => MvPolynomial.eval z (MvPolynomial.pderiv j (P i))) ≠ 0 →
    ∀ j, IsSeparable F (z j)

def HasFarPrimitiveElement (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (F : IntermediateField k Ω) (u v : Ω) (ρ : ℝ≥0),
    Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) →
    IsSeparable F u → IsSeparable F v → w u ≤ 1 → w v ≤ 1 → ρ ≤ 1 →
    (∀ u' v' : Ω, (∀ P : MvPolynomial (Fin 2) Ω, (∀ d, P.coeff d ∈ F) →
        MvPolynomial.eval ![u, v] P = 0 → MvPolynomial.eval ![u', v'] P = 0) →
      w (u' - u) < ρ → w (v' - v) < ρ → u' = u ∧ v' = v) →
    ∃ (q : MvPolynomial (Fin 2) (valuationRing k w)) (f : Polynomial Ω), Coefficients F f ∧
      FarFromRoots w f (MvPolynomial.aeval ![u, v] q) ρ ∧
      u ∈ F ⊔ k⟮MvPolynomial.aeval ![u, v] q⟯ ∧ v ∈ F ⊔ k⟮MvPolynomial.aeval ![u, v] q⟯

def ExchangeCondition (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (l : IntermediateField k Ω) (S : MonomialChart w l) (θ : Ω) (G : Polynomial Ω) (Gt : (MvPolynomial (Option S.Index) (valuationRing k w))[X])
    (d : S.Index → Derivation k l Ω) (i : S.Index) (a : l) (T z : Ω), S.IsStandard θ G → specialization Gt (translatedCoordinate S) = G → S.IsDual d →
    (a : Ω) ∈ S.R → z ∈ Algebra.adjoin (valuationRing k w) (grading S i T) → w (z - a) < w (S.valuation i) * w (d i a) ^ 2 →
    ∃ (w₀ θ₀ : Ω) (q : MvPolynomial (Fin 2) (valuationRing k w)) (f : Polynomial Ω),
      (specialization Gt (update S i w₀)).eval θ₀ = 0 ∧ w (θ - θ₀) < 1 ∧
      w (d i a) ≤ 1 ∧ w (S.parameter i - w₀) < w (S.valuation i) * w (d i a) ∧
      w (S.parameter i - w₀) * w (d i a) ≤ w (S.valuation i) * w (z - a) ∧
      (∀ σ : S.R →ₐ[valuationRing k w] Ω, (∀ j (g : S.R), (g : Ω) = S.parameter j → σ g = update S i w₀ (some j)) →
        (∀ g : S.R, (g : Ω) = θ → σ g = θ₀) → ∀ g : S.R, (g : Ω) = a → σ g = z) ∧
      (∀ n, f.coeff n ∈ Algebra.adjoin (valuationRing k w) (grading S i T)) ∧
      FarFromRoots w f (MvPolynomial.aeval ![w₀, θ₀] q) (w (S.valuation i) * w (d i a)) ∧
      w₀ ∈ adjoin k (insert (MvPolynomial.aeval ![w₀, θ₀] q) (grading S i T)) ∧
      θ₀ ∈ adjoin k (insert (MvPolynomial.aeval ![w₀, θ₀] q) (grading S i T))

def TaylorExpansion (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (l : IntermediateField k Ω) (S : MonomialChart w l) (θ : Ω) (G : Polynomial Ω) (Gt : (MvPolynomial (Option S.Index) (valuationRing k w))[X]) (i : S.Index)
    (w₀ θ₀ U' : Ω), AlgebraicIndependent k S.parameter → S.IsStandard θ G → specialization Gt (translatedCoordinate S) = G → S.parameter i = w₀ + valuationAt S i w₀ * U' →
    w U' < 1 → (specialization Gt (update S i w₀)).eval θ₀ = 0 → w (θ - θ₀) < 1 →
    ∃ Θ : S.R →ₐ[valuationRing k w] PowerSeries Ω,
      (∀ g n, PowerSeries.coeff n (Θ g) ∈
        center w (Algebra.adjoin (valuationRing k w) (insert θ₀ (Set.range (update S i w₀)))) ∧
        w (PowerSeries.coeff n (Θ g)) ≤ 1) ∧
      (∀ o (g : S.R), (g : Ω) = translatedCoordinate S o → PowerSeries.coeff 0 (Θ g) = update S i w₀ o) ∧
      (∀ g : S.R, (g : Ω) = θ → PowerSeries.coeff 0 (Θ g) = θ₀) ∧
      (∀ (g : S.R) (N : ℕ), ∃ r ∈ center w (Algebra.adjoin (valuationRing k w) (insert θ (insert θ₀ (insert U'
          (Set.range (update S i w₀)))))), (g : Ω) = (PowerSeries.trunc N (Θ g)).eval U' + U' ^ N * r) ∧
      (∃ r ∈ center w (Algebra.adjoin (valuationRing k w) (insert θ (insert θ₀ (insert U' (Set.range (update S i w₀)))))),
        θ - θ₀ = U' * r) ∧
      ∀ r : ℝ≥0, r < 1 → ∀ g : S.R, S.monomial g → HighestTerm w r (Θ g) 0 (w (g : Ω))

def CountDescentCondition (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (l l' K : IntermediateField k Ω) (S : MonomialChart w l) (θ : Ω) (G : Polynomial Ω) (Gt : (MvPolynomial (Option S.Index) (valuationRing k w))[X])
    (i : S.Index) (T w₀ θ₀ U' g a₁ : Ω) (q : MvPolynomial (Fin 2) (valuationRing k w)) (f : Polynomial Ω)
    (Y : Finset (Ω × Polynomial Ω)) (Ψ' : Finset (Polynomial Ω)) (N : ℕ) (ρ : ℝ≥0) (Rp : Subalgebra (valuationRing k w) Ω),
    K = l ⊔ k⟮T⟯ → Transcendental l T → w T ≤ 1 → S.IsStandard θ G → specialization Gt (translatedCoordinate S) = G →
    l' = adjoin k (insert (MvPolynomial.aeval ![w₀, θ₀] q) (grading S i T)) →
    Rp = center w (Algebra.adjoin (valuationRing k w) (insert T (insert θ (insert θ₀ (insert U' (Set.range (update S i w₀))))))) →
    S.parameter i = w₀ + valuationAt S i w₀ * U' → w U' < 1 → w (θ - θ₀) < 1 → w₀ ∈ l' → θ₀ ∈ l' →
    (∀ n, f.coeff n ∈ Algebra.adjoin (valuationRing k w) (grading S i T)) →
    FarFromRoots w f (MvPolynomial.aeval ![w₀, θ₀] q) ρ → w U' < ρ →
    (∃ r ∈ Rp, θ - θ₀ = U' * r) →
    (∀ yψ ∈ Y, yψ.1 ∈ K ∧ (∃ r ∈ Rp, yψ.1 = yψ.2.eval U' + U' ^ N * r) ∧ w U' ^ N < w (yψ.2.eval U')) →
    g ∈ K → a₁ ∈ l' → w U' < w a₁ → (∃ r ∈ Rp, g = a₁ * U' + U' ^ 2 * r) →
    (∀ yψ ∈ Y, yψ.2 ∈ Ψ') → OutsideLocusAtZero w l' U' Ψ' →
    ∀ A, S.HasDenominatorsOver A → ∀ Ψ : Finset Ω, (∀ a ∈ Ψ, a ∈ l ∧ S.monomial a) →
      ∃ C : MonomialChart w K, C.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {T}) ∧ (∀ a ∈ Ψ, C.HasCenterOn a) ∧
        (∀ yψ ∈ Y, C.monomial yψ.1) ∧ ∃ β, C.monomial β ∧ w β = w a₁ * w U' ∧ g / β ∈ C.R

def NormalizedCountCondition (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ) : Prop :=
  ∀ (l K : IntermediateField k Ω) (T a : Ω) (j d : ℕ) (κ : ℝ≥0) (ψ : Finset (Polynomial Ω)), LocalUniformizationAbove w l →
    Desingularization.SemistableReduction.RegularModels.IsValuedFunctionFieldOverGround k (restrict w l) → Transcendental l T → HasSameRationalRankAndResidueTranscendenceDegree w l (l ⊔ k⟮T⟯) → K = l ⊔ k⟮T⟯ → w T ≤ 1 → 0 < j →
    a ∈ l → w a ≤ 1 → (∀ P ∈ ψ, P ≠ 0 ∧ ∀ i, P.coeff i ∈ l ∧ w (P.coeff i) ≤ 1) →
    w (T ^ p ^ j - a) < κ ^ 2 → (∀ c ∈ l, κ ≤ w (a - c ^ p)) →
    (∀ P : Polynomial Ω, P ≠ 0 → Coefficients l P → P.natDegree < p ^ j → ∀ τ, P.eval τ = 0 →
      w (T ^ p ^ j - a) < w (T - τ) ^ p ^ j) →
    count (productOfFactors ψ) (fun τ => w (T - τ) ^ p ^ j ≤ w (T ^ p ^ j - a)) ≤ d →
    LiesBelow k Ω w l (fun U' d' => w U' < 1 ∧ p * d' ≤ d) →
    ∀ A, IsAffine w l A → ∀ Ψ : Finset Ω, (∀ a ∈ Ψ, a ∈ l ∧ a ≠ 0) →
      ∃ C : MonomialChart w K, C.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {T}) ∧ (∀ a ∈ Ψ, C.HasCenterOn a) ∧
        (∀ P ∈ ψ, C.monomial (P.eval T)) ∧ ∃ β, C.monomial β ∧ w β ≤ w (T ^ p ^ j - a) ∧ (T ^ p ^ j - a) / β ∈ C.R

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
