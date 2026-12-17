import Desingularization.SemistableReduction.SameTranscendenceDegree.RootCountAndDescentPrinciples
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

noncomputable def specializeCoeffs {ι : Type} (G : (MvPolynomial ι k)[X]) (t : ι → Ω) : Polynomial Ω :=
  G.map (MvPolynomial.aeval t).toRingHom

noncomputable def updateCoord {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.CoordinateIndex) (z : Ω) : S.CoordinateIndex → Ω := by
  classical exact Function.update S.coordinates i z

def boundaryScaleAt {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.CoordinateIndex) (z : Ω) : Ω :=
  Sum.elim (fun _ => z) (fun _ => 1) i
end

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def IsSeparableOfJacobianNeZero : Prop :=
  ∀ (F : IntermediateField k Ω) (P : Fin 2 → MvPolynomial (Fin 2) Ω) (z : Fin 2 → Ω),
    (∀ i d, (P i).coeff d ∈ F) → (∀ i, MvPolynomial.eval z (P i) = 0) →
    Matrix.det (Matrix.of fun i j => MvPolynomial.eval z (MvPolynomial.pderiv j (P i))) ≠ 0 →
    ∀ j, IsSeparable F (z j)

def ExistsFarPrimitiveElement : Prop :=
  ∀ (F : IntermediateField k Ω) (u v : Ω) (ρ : ℝ≥0) (G : MvPolynomial (Fin 2) Ω),
    IsSeparable F u → IsSeparable F v → w u ≤ 1 → w v ≤ 1 → ρ ≤ 1 →
    (∀ d, G.coeff d ∈ F ∧ w (G.coeff d) ≤ 1) → MvPolynomial.eval ![u, v] G = 0 →
    w (MvPolynomial.eval ![u, v] (MvPolynomial.pderiv 1 G)) = 1 →
    (∀ u' v' : Ω, (∀ P : MvPolynomial (Fin 2) Ω, (∀ d, P.coeff d ∈ F) →
        MvPolynomial.eval ![u, v] P = 0 → MvPolynomial.eval ![u', v'] P = 0) →
      w (u' - u) < ρ → w (v' - v) < ρ → u' = u ∧ v' = v) →
    ∃ (q : MvPolynomial (Fin 2) k) (f : Polynomial Ω), CoeffsMem F f ∧
      IsIsolatedSimpleRoot w f (MvPolynomial.aeval ![u, v] q) ρ ∧
      u ∈ F ⊔ k⟮MvPolynomial.aeval ![u, v] q⟯ ∧ v ∈ F ⊔ k⟮MvPolynomial.aeval ![u, v] q⟯

def ExistsExchangePoint : Prop :=
  ∀ (l : IntermediateField k Ω) (S : MonomialChart w l) (θ : Ω) (G : (MvPolynomial S.CoordinateIndex k)[X])
    (d : S.CoordinateIndex → Derivation k l Ω) (i : S.CoordinateIndex) (a : l) (T z : Ω), S.IsStandardEtale θ G → S.IsDualDerivationBasis d →
    (a : Ω) ∈ S.R → z ∈ Algebra.adjoin k (Set.range (updateCoord S i T)) → w (z - a) < w (d i a) ^ 2 →
    ∃ (w₀ θ₀ : Ω) (q : MvPolynomial (Fin 2) k) (f : Polynomial Ω), (specializeCoeffs G (updateCoord S i w₀)).eval θ₀ = 0 ∧ w (θ - θ₀) < 1 ∧
      w (d i a) ≤ 1 ∧ w (S.coordinates i - w₀) < w (S.logNormalizer i) * w (d i a) ∧
      w (S.coordinates i - w₀) * w (d i a) ≤ w (S.logNormalizer i) * w (z - a) ∧
      (∀ σ : S.R →ₐ[k] Ω, (∀ j (g : S.R), (g : Ω) = S.coordinates j → σ g = updateCoord S i w₀ j) →
        (∀ g : S.R, (g : Ω) = θ → σ g = θ₀) → ∀ g : S.R, (g : Ω) = a → σ g = z) ∧
      (∀ n, f.coeff n ∈ Algebra.adjoin k (Set.range (updateCoord S i T))) ∧
      IsIsolatedSimpleRoot w f (MvPolynomial.aeval ![w₀, θ₀] q) (w (S.logNormalizer i) * w (d i a)) ∧
      w₀ ∈ adjoin k (insert (MvPolynomial.aeval ![w₀, θ₀] q) (Set.range (updateCoord S i T))) ∧
      θ₀ ∈ adjoin k (insert (MvPolynomial.aeval ![w₀, θ₀] q) (Set.range (updateCoord S i T)))

def ExistsTaylorMap : Prop :=
  ∀ (l : IntermediateField k Ω) (S : MonomialChart w l) (θ : Ω) (G : (MvPolynomial S.CoordinateIndex k)[X]) (i : S.CoordinateIndex)
    (w₀ θ₀ U' : Ω), AlgebraicIndependent k S.coordinates → S.IsStandardEtale θ G → S.coordinates i = w₀ + boundaryScaleAt S i w₀ * U' →
    w U' < 1 → (specializeCoeffs G (updateCoord S i w₀)).eval θ₀ = 0 → w (θ - θ₀) < 1 →
    ∃ Θ : S.R →ₐ[k] PowerSeries Ω,
      (∀ g n, PowerSeries.coeff n (Θ g) ∈
        localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ₀ (Set.range (updateCoord S i w₀)))) ∧
        w (PowerSeries.coeff n (Θ g)) ≤ 1) ∧
      (∀ j (g : S.R), (g : Ω) = S.coordinates j → PowerSeries.coeff 0 (Θ g) = updateCoord S i w₀ j) ∧
      (∀ g : S.R, (g : Ω) = θ → PowerSeries.coeff 0 (Θ g) = θ₀) ∧
      (∀ (g : S.R) (N : ℕ), ∃ r ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (insert θ₀ (insert U'
          (Set.range (updateCoord S i w₀)))))), (g : Ω) = (PowerSeries.trunc N (Θ g)).eval U' + U' ^ N * r) ∧
      (∃ r ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (insert θ₀ (insert U' (Set.range (updateCoord S i w₀)))))),
        θ - θ₀ = (S.coordinates i - w₀) * r) ∧
      ∀ r : ℝ≥0, r < 1 → ∀ g : S.R, S.IsMonomial g → IsTopDominantIndex w r (Θ g) 0 (w (g : Ω))

def ChartUpDownSameValueGroup : Prop :=
  ∀ (l l' K : IntermediateField k Ω) (S : MonomialChart w l) (θ : Ω) (G : (MvPolynomial S.CoordinateIndex k)[X]) (i : S.CoordinateIndex)
    (T w₀ θ₀ U' g a₁ y : Ω) (q : MvPolynomial (Fin 2) k) (f ψ' : Polynomial Ω) (N : ℕ) (ρ : ℝ≥0) (Rp : Subalgebra k Ω),
    K = l ⊔ k⟮T⟯ → Transcendental l T → w T ≤ 1 → S.IsStandardEtale θ G →
    l' = adjoin k (insert (MvPolynomial.aeval ![w₀, θ₀] q) (Set.range (updateCoord S i T))) →
    Rp = localizationAtCenterSubalgebra w (Algebra.adjoin k (insert T (insert θ (insert θ₀ (insert U' (Set.range (updateCoord S i w₀))))))) →
    S.coordinates i = w₀ + boundaryScaleAt S i w₀ * U' → w U' < 1 → w (θ - θ₀) < 1 → w₀ ∈ l' → θ₀ ∈ l' →
    (∀ n, f.coeff n ∈ Algebra.adjoin k (Set.range (updateCoord S i T))) →
    IsIsolatedSimpleRoot w f (MvPolynomial.aeval ![w₀, θ₀] q) ρ → w (S.coordinates i - w₀) < ρ →
    (∃ r ∈ Rp, θ - θ₀ = (S.coordinates i - w₀) * r) →
    y ∈ K → (∃ r ∈ Rp, y = ψ'.eval U' + U' ^ N * r) → w U' ^ N < w (ψ'.eval U') →
    g ∈ K → a₁ ∈ l' → w U' < w a₁ → (∃ r ∈ Rp, g = a₁ * U' + U' ^ 2 * r) →
    ExistsGoodChart w l' U' ψ' →
    ∀ A, S.HasMonomialDenominatorsOver A → ∀ Ψ : Finset Ω, (∀ a ∈ Ψ, a ∈ l ∧ S.IsMonomial a) →
      ∃ C : MonomialChart w K, C.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {T}) ∧ (∀ a ∈ Ψ, C.IsAdaptedMonomial a) ∧ C.IsMonomial y ∧
        ∃ β, C.IsMonomial β ∧ w β = w a₁ * w U' ∧ g / β ∈ C.R

def MultipleChartOfSameValueGroupNormalized : Prop :=
  ∀ (l K : IntermediateField k Ω) (T a : Ω) (j d : ℕ) (κ : ℝ≥0) (ψ : Polynomial Ω), HasLocalMonomialization w l →
    Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w l) → Transcendental l T → SameRatRankResTrdeg w l (l ⊔ k⟮T⟯) → K = l ⊔ k⟮T⟯ → w T ≤ 1 → 0 < j →
    a ∈ l → w a ≤ 1 → ψ ≠ 0 → (∀ i, ψ.coeff i ∈ l ∧ w (ψ.coeff i) ≤ 1) →
    w (T ^ p ^ j - a) < κ ^ 2 → (∀ c ∈ l, κ ≤ w (a - c ^ p)) →
    (∀ P : Polynomial Ω, P ≠ 0 → CoeffsMem l P → P.natDegree < p ^ j → ∀ τ, P.eval τ = 0 →
      w (T ^ p ^ j - a) < w (T - τ) ^ p ^ j) →
    rootCount ψ (fun τ => w (T - τ) ^ p ^ j ≤ w (T ^ p ^ j - a)) ≤ d →
    ExistsGoodChartSmallForSameTrdeg k Ω w l (fun U' d' => w U' < 1 ∧ p * d' ≤ d) →
    ∀ A, IsAffineModel w l A → ∀ Ψ : Finset Ω, (∀ a ∈ Ψ, a ∈ l ∧ a ≠ 0) →
      ∃ C : MonomialChart w K, C.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {T}) ∧ (∀ a ∈ Ψ, C.IsAdaptedMonomial a) ∧
        C.IsMonomial (ψ.eval T) ∧ ∃ β, C.IsMonomial β ∧ w β ≤ w (T ^ p ^ j - a) ∧ (T ^ p ^ j - a) / β ∈ C.R

end Desingularization.SemistableReduction.GoodCharts
