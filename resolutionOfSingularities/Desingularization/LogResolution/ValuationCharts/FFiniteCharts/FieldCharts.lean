import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.ThickLocalUniformization.ThickPBasisRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K L : IntermediateField k Ω}

def IsThick (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) : Prop := Desingularization.LogResolution.ThickLocalUniformization.IsThick (ringExpChar Ω) (Desingularization.restrict w K)

def IsFinGenOverGround (κ : Subfield Ω) (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) : Prop := ∃ A, IsAffineModel κ w K A

def HasPDegree (K : IntermediateField k Ω) (n : ℕ) : Prop := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar Ω) K n

def ResidueIntegral (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) (R : Subalgebra k Ω) : Prop :=
  ∀ f ∈ K, w f ≤ 1 → ∃ G : Polynomial Ω, G.Monic ∧ (∀ i, G.coeff i ∈ R) ∧ w (G.eval f) < 1

def IsProductChart (C : ValuationChart w K) (a : Ω) (C' : ValuationChart w L) : Prop :=
  C.R ≤ C'.R ∧ C'.IsMonomial a ∧ (∀ i, C'.IsMonomial (C.x i)) ∧
  (∀ A, C.HasMonomialDenominators A → ∀ f ∈ C'.R, C'.HasMonomialDenIn (A ⊔ Algebra.adjoin k {a}) f) ∧
  ∃ e : Option C.CoordinateIndex ≃ C'.CoordinateIndex, ∀ d, C'.IsDualDerivations d → ∀ τ : Option C.CoordinateIndex → L,
    (∀ o, (τ o : Ω) = Option.elim o a C.coords) →
    w (Matrix.det (Matrix.of fun i j => d (e j) (τ i) / Option.elim i a C.logNormalizer)) = 1

variable {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0)
def IsCentred (C : ValuationChart w K) (P : C.R →ₐ[k] F) : Prop := ∀ f : C.R, v (P f) ≤ 1 ∧ (w f < 1 → v (P f) < 1)
def IsUniformlyClose (C : ValuationChart w K) (P Q : C.R →ₐ[k] F) : Prop := ∃ θ : ℝ≥0, θ < 1 ∧ ∀ f, v (Q f - P f) ≤ θ
def IsNear (C : ValuationChart w K) (P Q : C.R →ₐ[k] F) (δ : ℝ≥0) : Prop :=
  IsUniformlyClose v C P Q ∧ ∀ i (f n : C.R), (f : Ω) = C.coords i → (n : Ω) = C.logNormalizer i → v (Q f - P f) ≤ δ * v (P n)
end

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ChartCoordsSpanPBasis : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K),
  Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PSpansWithin (ringExpChar Ω) (C.R : Set Ω) C.coords ∧ HasPDegree K (C.r + C.c + C.s)
def CoordIdealIsPrime : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (J : Finset (Fin C.r ⊕ Fin C.c)),
  (∀ f ∈ C.R, ∀ g ∈ C.R, MemIdealSpan C.R (fun j : J => C.params j) (f * g) →
    MemIdealSpan C.R (fun j : J => C.params j) f ∨ MemIdealSpan C.R (fun j : J => C.params j) g) ∧
  ∀ i ∉ J, ¬ MemIdealSpan C.R (fun j : J => C.params j) (C.params i)
def ChartIntegrallyClosed : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K), ∀ f ∈ K, IsIntegral C.R f → f ∈ C.R
def MonomialProperties : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K),
  (∀ a : Fin C.r → ℤ, (∏ i, C.x i ^ a i) ∈ C.R → ∀ i, 0 ≤ a i) ∧
  (∀ f ∈ C.R, ∀ g ∈ C.R, C.IsMonomial (f * g) → C.IsMonomial f) ∧
  (∀ b ∈ C.R, C.IsMonomial b → ∃ N : ℕ, (∏ i, C.x i) ^ N / b ∈ C.R) ∧
  ∀ C' : ValuationChart w K, C.IsDominatedBy C' → (∀ ψ, C.IsMultipleOfFullMonomial ψ → C'.IsMultipleOfFullMonomial ψ) ∧ ∀ ψ, C.IsAdaptedMonomial ψ → C'.IsAdaptedMonomial ψ
def ExistsUniqueDualDerivations : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K), (∃ d, C.IsDualDerivations d) ∧
  ∀ d, C.IsDualDerivations d → (∀ i (f : K), (f : Ω) ∈ C.R → d i f ∈ C.R) ∧
    (∀ i (f : K), (f : Ω) ∈ C.R → d i f / C.logNormalizer i ∈ C.R) ∧ (∀ i (f : K), d i f ∈ K) ∧ (∀ d', C.IsDualDerivations d' → d' = d) ∧
    ∀ (D : Derivation k K Ω) (τ : C.CoordinateIndex → K), (∀ i, (τ i : Ω) = C.coords i) → ∀ f, D f = ∑ i, D (τ i) / C.logNormalizer i * d i f
def ChartIsRegularLocal : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K), ∃ _ : IsRegularLocalRing C.R,
  ringKrullDim C.R = (C.r + C.c : ℕ) ∧ ∀ f : C.R, f ∈ IsLocalRing.maximalIdeal C.R ↔ w f < 1
def ChartGroundedOfDenOverOrLE : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart w K),
  (∀ A, IsAffineModel κ w K A → C.HasMonomialDenominators A → C.IsCenterOfFiniteType κ) ∧ ∀ C₀ : ValuationChart w K, C₀.IsCenterOfFiniteType κ → C₀.IsDominatedBy C → C.IsCenterOfFiniteType κ

def ExistsChartOfAffine : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω) (B : Subalgebra k Ω) (r c : ℕ) (x : Fin r → Ω) (y : Fin c → Ω),
  IsAffineModel κ w K B → (∀ i, x i ∈ centerSubalgebra w B ∧ w (x i) < 1) → (∀ j, y j ∈ centerSubalgebra w B ∧ w (y j) < 1) →
  (∀ f ∈ centerSubalgebra w B, w f < 1 → MemIdealSpan (centerSubalgebra w B) (Sum.elim x y) f) → Desingularization.MultiplicativelyIndependentValues w x → r = Desingularization.rationalRank (Desingularization.restrict w K) →
  ResidueIntegral w K (centerSubalgebra w B) → ringKrullDim (centerSubalgebra w B) = (r + c : ℕ) →
  ∃ C : ValuationChart w K, C.IsCenterOfFiniteType κ ∧ C.R = centerSubalgebra w B ∧ C.HasParams x y
def ExistsChartExtSameResidue : Prop := ∀ (l K' : IntermediateField k Ω) (C : ValuationChart w l) (s : Finset Ω) (r' c' : ℕ) (x' : Fin r' → Ω)
    (y' : Fin c' → Ω) (R' : Subalgebra k Ω), K' = l ⊔ IntermediateField.adjoin k (s : Set Ω) →
  R' = centerSubalgebra w (C.R ⊔ Algebra.adjoin k (s : Set Ω)) → (∀ z ∈ s, w z ≤ 1) →
  (∀ i, x' i ∈ R' ∧ w (x' i) < 1) → (∀ j, y' j ∈ R' ∧ w (y' j) < 1) →
  (∀ z ∈ s, ∃ z₀ ∈ C.R, MemIdealSpan R' (Sum.elim x' y') (z - z₀)) → (∀ i, MemIdealSpan R' (Sum.elim x' y') (C.params i)) →
  Desingularization.MultiplicativelyIndependentValues w x' → r' = Desingularization.rationalRank (Desingularization.restrict w K') → ResidueIntegral w K' R' → HasPDegree K' (r' + c' + C.s) →
  ∃ C' : ValuationChart w K', C'.R = R' ∧ C'.HasParams x' y' ∧ C'.HasResidueCoords C.W ∧ ∀ κ, C.IsCenterOfFiniteType κ → C'.IsCenterOfFiniteType κ
def ExistsToricRefinement : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (Ψ : Finset Ω), (∀ ψ ∈ Ψ, C.IsMonomial ψ) →
  ∃ C' : ValuationChart w K, C.IsDominatedBy C' ∧ (∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ) ∧ (∀ ψ ∈ Ψ, ∀ φ ∈ Ψ, w ψ ≤ w φ → ψ / φ ∈ C'.R) ∧
    (∀ ψ ∈ Ψ, ∀ φ ∈ Ψ, C'.IsAdaptedMonomial (ψ / φ)) ∧ (∀ i, ∃ a, C'.x i = laurentMonomial C.x a) ∧ C'.HasParams C'.x C.y ∧ C'.HasResidueCoords C.W ∧
    C'.R = centerSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range C'.x))
def LocalUniformizationIffMonomialCharts : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω), (∀ A₀, IsAffineModel κ w K A₀ →
    (∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) → ∃ C : ValuationChart w K, C.HasMonomialDenominators A₀ ∧ ∀ ψ ∈ Ψ, C.IsMonomial ψ) → HasLocalMonomialization κ w K) ∧
  (HasLocalMonomialization κ w K → ∀ C₁ C₂ : ValuationChart w K, C₁.IsCenterOfFiniteType κ → C₂.IsCenterOfFiniteType κ → ∃ C : ValuationChart w K, C.IsCenterOfFiniteType κ ∧ C₁.IsDominatedBy C ∧ C₂.IsDominatedBy C)
def LocalUniformizationOverGroundIff : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω) (L : IntermediateField κ Ω), (L : Set Ω) = K →
  IsFinGenOverGround κ w K → (Desingularization.MonomialChartUniformization κ (Desingularization.restrict w L) ↔ HasLocalMonomialization κ w K)
def LocalUniformizationOfTrivialValuation : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω), IsFinGenOverGround κ w K → (∀ f ∈ K, f ≠ 0 → w f = 1) → HasLocalMonomialization κ w K

def ExistsProductChart : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (a : Ω), IsGaussVariable w K a →
  ∀ S : Finset (Option (Fin C.r) → ℤ), ∃ C' : ValuationChart w (K ⊔ k⟮a⟯), IsProductChart C a C' ∧ (∀ κ, C.IsCenterOfFiniteType κ → C'.IsCenterOfFiniteType κ) ∧
    ∀ n ∈ S, C'.IsAdaptedMonomial (laurentMonomial (fun o => Option.elim o a C.x) n)
def ExistsProductChartCofinal : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω) (a : Ω), IsGaussVariable w K a → HasLocalMonomialization κ w K →
  ∀ (C₀ : ValuationChart w K), C₀.IsCenterOfFiniteType κ → ∀ (A' : Subalgebra k Ω), IsAffineModel κ w (K ⊔ k⟮a⟯) A' →
  ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ K ⊔ k⟮a⟯ ∧ ψ ≠ 0) →
  ∃ (C : ValuationChart w K) (C' : ValuationChart w (K ⊔ k⟮a⟯)), C.IsCenterOfFiniteType κ ∧ C'.IsCenterOfFiniteType κ ∧ C₀.IsDominatedBy C ∧ IsProductChart C a C' ∧ C'.HasMonomialDenominators A' ∧ ∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ
def GaussAdjoinPreserves : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω) (a : Ω), IsFinGenOverGround κ w K → IsGaussVariable w K a →
  IsFinGenOverGround κ w (K ⊔ k⟮a⟯) ∧ (HasLocalMonomialization κ w K → HasLocalMonomialization κ w (K ⊔ k⟮a⟯)) ∧ (IsThick w K ↔ IsThick w (K ⊔ k⟮a⟯))
def ExistsChartAdjoinGaussUnits : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (N : ℕ) (a : Fin N → Ω), (∀ i, w (a i) = 1) →
  (∀ (P : MvPolynomial (Fin N) K) (d : Fin N →₀ ℕ), w (P.coeff d : K) ≤ w (MvPolynomial.eval₂ (K.val : K →+* Ω) a P)) →
  ∃ C' : ValuationChart w (K ⊔ adjoin k (Set.range a)), C'.R = centerSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range a)) ∧ C'.HasParams C.x C.y ∧
    (∀ κ, C.IsCenterOfFiniteType κ → C'.IsCenterOfFiniteType κ) ∧ ∃ e : Fin C'.s ≃ Fin C.s ⊕ Fin N, ∀ l, C'.W l = Sum.elim C.W a (e l)

def LogJacUniqueMultiplicative : Prop := ∀ (K : IntermediateField k Ω) (C C' : ValuationChart w K), C.IsDominatedBy C' → (∃ J, C.IsLogJacobian C' J) ∧
  ∀ J, C.IsLogJacobian C' J → C'.IsMonomial J ∧ J ∈ C'.R ∧ (∀ J', C.IsLogJacobian C' J' → J' = J ∨ J' = -J) ∧
    ∀ (C'' : ValuationChart w K) (J' J'' : Ω), C'.IsLogJacobian C'' J' → C.IsLogJacobian C'' J'' → J'' = J * J' ∨ J'' = -(J * J')
def ExistsMonomialLogJac : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω), HasLocalMonomialization κ w K → ∀ (C C' : ValuationChart w K), C.IsCenterOfFiniteType κ → C.IsDominatedBy C' →
  ∃ J, C.IsLogJacobian C' J ∧ C'.IsMonomial J ∧ J ∈ C'.R ∧ C.infLogJacobianNorm = w J * C'.infLogJacobianNorm
def ExpNegEpsBounds : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω), HasLocalMonomialization κ w K → ∀ C : ValuationChart w K, C.IsCenterOfFiniteType κ →
  C.infLogJacobianNorm ≤ 1 ∧ (∀ C', C.IsDominatedBy C' → C.infLogJacobianNorm ≤ C'.infLogJacobianNorm) ∧ (IsThick w K → 0 < C.infLogJacobianNorm) ∧
  (IsThick w K → ∀ θ : ℝ≥0, θ < 1 → ∃ C', C.IsDominatedBy C' ∧ θ < C'.infLogJacobianNorm)
def UniformlyCloseOfGroundClose : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart w K), C.IsCenterOfFiniteType κ →
  ∀ (F : Type u) [Field F] [Algebra k F] (v : Valuation F ℝ≥0) (P Q : C.R →ₐ[k] F), IsCentred v C P →
  (∀ f, v (Q f - P f) < 1) → (∃ θ : ℝ≥0, θ < 1 ∧ ∀ f : C.R, (f : Ω) ∈ κ → v (Q f - P f) ≤ θ) → IsUniformlyClose v C P Q
def ExistsUniquePointOfCoords : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (F : Type u) [Field F] [Algebra k F]
    (v : Valuation F ℝ≥0), Desingularization.LogResolution.ThickLocalUniformization.IsCompleteValuation v → ∀ (P : C.R →ₐ[k] F), IsCentred v C P → ∀ T : C.CoordinateIndex → F,
  (∀ i (f : C.R), (f : Ω) = C.coords i → v (T i - P f) < 1) →
  ∃! Q : C.R →ₐ[k] F, (∀ i (f : C.R), (f : Ω) = C.coords i → Q f = T i) ∧ IsUniformlyClose v C P Q
def NearPointLipschitz : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (F : Type u) [Field F] [Algebra k F]
    (v : Valuation F ℝ≥0) (P Q : C.R →ₐ[k] F) (δ : ℝ≥0), IsCentred v C P → IsNear v C P Q δ → δ ≤ 1 →
  (∀ f, v (Q f - P f) ≤ δ) ∧ ∀ f : C.R, C.IsMonomial f → v (Q f - P f) ≤ δ * v (P f)
def NearRestrictOfLE : Prop := ∀ (K : IntermediateField k Ω) (C C' : ValuationChart w K) (hle : C.R ≤ C'.R), C.IsDominatedBy C' →
  ∀ (F : Type u) [Field F] [Algebra k F] (v : Valuation F ℝ≥0) (P Q : C'.R →ₐ[k] F) (δ : ℝ≥0),
    IsCentred v C' P → IsNear v C' P Q δ → δ ≤ 1 →
    IsNear v C (P.comp (Subalgebra.inclusion hle)) (Q.comp (Subalgebra.inclusion hle)) δ
def ExistsExtendNearOfLE : Prop := ∀ (K : IntermediateField k Ω) (C C' : ValuationChart w K) (hle : C.R ≤ C'.R), C.IsDominatedBy C' →
  ∀ (J : C'.R), C.IsLogJacobian C' J → ∀ (F : Type u) [Field F] [Algebra k F] (v : Valuation F ℝ≥0), Desingularization.LogResolution.ThickLocalUniformization.IsCompleteValuation v →
  ∀ (P : C'.R →ₐ[k] F) (Q : C.R →ₐ[k] F) (δ : ℝ≥0), IsCentred v C' P → (∀ i (f : C'.R), (f : Ω) = C'.x i → P f ≠ 0) →
    IsNear v C (P.comp (Subalgebra.inclusion hle)) Q δ → δ < v (P J) ^ 2 →
    ∃ Q' : C'.R →ₐ[k] F, (∀ f : C.R, Q' ⟨f, hle f.2⟩ = Q f) ∧ IsUniformlyClose v C' P Q' ∧
      ∀ i (f n : C'.R), (f : Ω) = C'.coords i → (n : Ω) = C'.logNormalizer i → v (Q' f - P f) * v (P J) ≤ δ * v (P n)
def ExistsFieldLiftNear : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω), HasLocalMonomialization κ w K → ∀ (C : ValuationChart w K), C.IsCenterOfFiniteType κ →
  ∀ (hK : C.R ≤ K.toSubalgebra) (F : Type u) [Field F] [Algebra k F] (v : Valuation F ℝ≥0), Desingularization.LogResolution.ThickLocalUniformization.IsCompleteValuation v →
  ∀ (P : K →ₐ[k] F) (Q : C.R →ₐ[k] F) (δ : ℝ≥0), (∀ f : K, v (P f) = w f) →
    IsNear v C (P.comp (Subalgebra.inclusion hK)) Q δ → δ < C.infLogJacobianNorm ^ 2 →
    ∃ Q' : K →ₐ[k] F, (∀ f : C.R, Q' ⟨f, hK f.2⟩ = Q f) ∧ ∀ f : K, v (Q' f - P f) * C.infLogJacobianNorm ≤ δ * v (P f)

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
