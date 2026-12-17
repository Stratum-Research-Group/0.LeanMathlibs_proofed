import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameDatum
import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationIdeal
import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def NotWoundOfRemovedPos : Prop := ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ n _ j hj} s e' Y => 1 ≤ e' → j = s → j < n →
  DeckTransformProperties Y.S₀ hj → ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → ¬ Δ.IsWound

def NotWoundOfNoRemoved : Prop := ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ n _ j hj} s e' Y => e' = 0 → j = s → j < n →
  DeckTransformProperties Y.S₀ hj → ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → ¬ Δ.IsWound

theorem notWoundAtLastCoordinate_of_removed (h1 : NotWoundOfRemovedPos k p) (h2 : NotWoundOfNoRemoved k p) : NotWoundAtLastCoordinate k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y hjs hjn hD F Δ hO
  rcases Nat.eq_zero_or_pos e' with h | h
  · exact h2 K P v G η n t s e' j hj hη hF hsj Y h hjs hjn hD F Δ hO
  · exact h1 K P v G η n t s e' j hj hη hF hsj Y h hjs hjn hD F Δ hO

def PairAgreesWithWeightedTransition {N Ω : Type u} [NormedField N] [NormedField Ω] {j m : ℕ} (t : Fin j → N) (c : Fin m → ℝ)
    (mm : Matrix (Fin m) (Fin m) N) (i₁ i₂ : N →+* Ω) : Prop :=
  (∀ a, i₁ (t a) = i₂ (t a)) ∧ (∀ a l, ‖(mm.map i₁ * (mm.map i₂)⁻¹) a l‖ ≤ c a / c l) ∧
    ∀ a l, ‖(mm.map i₂ * (mm.map i₁)⁻¹) a l‖ ≤ c a / c l

def ExistsSeparableExtensionPairCondition : Prop :=
  ∀ (N : Type u) [NormedField N] [IsUltrametricDist N] [CompleteSpace N] [CharP N p] (κ : Type u) [Field κ]
    (K' : Subfield N) (F : FrobeniusFiniteFrame p K' κ) (π : Multiplicative ℝ →* K'ˣ) (c : Fin F.m → ℝ)
    (mm : Matrix (Fin F.m) (Fin F.m) K') (jt : ℕ) (t : Fin jt → K') (alp : κ →+* N) (ρ' : ℝ) (Eplus : Subfield N),
    F.ReducedIdealEq → IsWound F.Ibar →
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] (T : K' →+* H), (∀ y, ‖T y‖ = ‖y‖) → F.PreservesOrthonormal T) →
    (∀ a, ‖((π (Multiplicative.ofAdd (c a)) : K'ˣ) : K')‖ = Real.exp (c a)) →
    (∀ a l, F.M a l = ((π (Multiplicative.ofAdd (c a)))⁻¹ : K'ˣ) * mm a l) →
    (∀ a, mm a a = 1) → (∀ a l, a < l → mm a l = 0) →
    ρ' < 1 → (∀ i, alp (F.s0 i) = ((F.al (F.s0 i) : K') : N)) → (∀ x, ‖alp x - ((F.al x : K') : N)‖ ≤ ρ') →
    IsClosed (Eplus : Set N) → (∀ a, ((t a : K') : N) ∈ Eplus) → (∀ x, alp x ∈ Eplus) →
    ∃ θ : N, IsSeparable Eplus θ ∧
      ForallIsometricEmbeddingPairs (Eplus ⊔ Subfield.closure {θ}) fun _ _ i₁ i₂ =>
        PairAgreesWithWeightedTransition (fun a => ((t a : K') : N)) (fun a => Real.exp (c a)) (mm.map K'.subtype) i₁ i₂

def IsometryFixingFixesRelationCoeff : Prop := ForallDescentLevel k p .top fun {K P _ _ _ _ _ _ _ η _ _ j _} s _ Y => j = s →
  ∀ F : CoeffFrame Y.T.toGroundSetting, Y.T.toUltrametricSetting.OrthonormalOverUnitBall → ∀ (E : BigIsometricExtension k P) (g : E.Q ≃ₐ[k] E.Q),
    IsIsometryFixing (Set.range fun h : K => E.i (η h)) g → ∀ r l, g (E.i (F.a r l)) = E.i (F.a r l)

def WeightedFrameLimitExists : Prop :=
  ∀ (M : Type u) [NormedField M] [IsUltrametricDist M] (m : ℕ) (c : Fin m → ℝ) (d : Fin m → M)
    (A : ℕ → Matrix (Fin m) (Fin m) M) (ρ : ℕ → ℝ), Desingularization.AbsorbingWords.SphericallyComplete M → (∀ a, 0 < c a) → (∀ a, d a ≠ 0) →
    (∀ n, IsLowerTriangularOver ⊤ d (A n)) → Antitone ρ → (∀ n, 1 ≤ ρ n) → (∀ r, 1 < r → ∃ n, ρ n ≤ r) →
    (∀ n n' a l, n ≤ n' → ‖(A n * (A n')⁻¹) a l‖ ≤ ρ n * (c a / c l) ∧ ‖(A n' * (A n)⁻¹) a l‖ ≤ ρ n * (c a / c l)) →
    ∃ B, IsLowerTriangularOver ⊤ d B ∧ ∀ r, 1 < r → ∃ n₀, ∀ n, n₀ ≤ n → ∀ a l,
      ‖(A n * B⁻¹) a l‖ ≤ r * (c a / c l) ∧ ‖(B * (A n)⁻¹) a l‖ ≤ r * (c a / c l)

def GaussSectionOfResidueIndependent : Prop :=
  ∀ (N : Type u) [NormedField N] [IsUltrametricDist N] [CharP N p] (K₂ : Subfield N) (π : Multiplicative ℝ →* Nˣ)
    (F' : Subfield N) (r : ℕ) (x'' : Fin r → N),
    (∀ a, ‖((π a : Nˣ) : N)‖ = Real.exp (Multiplicative.toAdd a)) →
    (∀ f ∈ F', f ≠ 0 → ‖f‖ = 1) → F' ≤ K₂ → (∀ l, x'' l ∈ K₂) →
    (∀ y ∈ K₂, ∀ ε > 0, ∃ z ∈ Subfield.closure ((F' : Set N) ∪ Set.range x''), ‖y - z‖ < ε) →
    (∀ l, x'' l ≠ 0) →
    (∀ (G : MvPolynomial (Fin r) N), (∀ I, G.coeff I ∈ F') → G ≠ 0 →
      ‖MvPolynomial.eval (fun l => x'' l / ((π (Multiplicative.ofAdd (Real.log ‖x'' l‖)) : Nˣ) : N)) G‖ = 1) →
    ∀ (M : ℕ) (a : Fin M → K₂) (γ : Fin M → ℝ), Function.Injective γ →
      ‖∑ i, (a i : N) * ((π (Multiplicative.ofAdd (γ i)) : Nˣ) : N)‖ = ⨆ i, ‖(a i : N)‖ * Real.exp (γ i)

def PairAgreesWithRelationCoeffs {N Ω : Type u} [NormedField N] [NormedField Ω] {j m M1 : ℕ} (t : Fin j → N) (a : Matrix (Fin M1) (Fin m) N)
    (c : Fin m → ℝ) (mm : Matrix (Fin m) (Fin m) N) (i₁ i₂ : N →+* Ω) : Prop :=
  PairAgreesWithWeightedTransition t c mm i₁ i₂ ∧ ∀ r l, i₁ (a r l) = i₂ (a r l)

def EmbeddingPairsAgreeOnRelationCoeffs {E κ : Type u} [NormedField E] [IsUltrametricDist E] [Field κ] (F : FrobeniusFiniteFrame p E κ) : Prop :=
  ∃ R₁ ε₁ : ℝ, 1 < R₁ ∧ 0 < ε₁ ∧ ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (T₁ T₂ : E →+* H), (∀ y, ‖T₁ y‖ = ‖y‖ ∧ ‖T₂ y‖ = ‖y‖) →
    (∀ i, T₁ (F.a (F.tIdx i) ⟨0, F.m_pos⟩) = T₂ (F.a (F.tIdx i) ⟨0, F.m_pos⟩)) → F.AreLinkedOnGround T₁ T₂ →
    (∀ l l', ‖((F.M.map T₁) * (F.M.map T₂)⁻¹) l l'‖ ≤ R₁) → (∀ r l, ‖T₁ (F.a r l) - T₂ (F.a r l)‖ ≤ ε₁) →
    ∀ r l, T₁ (F.a r l) = T₂ (F.a r l)

def SeparablePairAgreementWithSection : Prop :=
  ∀ (N : Type u) [NormedField N] [IsUltrametricDist N] [CompleteSpace N] [CharP N p] (κ : Type u) [Field κ]
    (K' : Subfield N) (F : FrobeniusFiniteFrame p K' κ) (π : Multiplicative ℝ →* K'ˣ) (c : Fin F.m → ℝ)
    (mm : Matrix (Fin F.m) (Fin F.m) K') (t : Fin F.j → K') (lam : Fin F.j → K') (alp : κ →+* N) (ρ' : ℝ)
    (Eplus : Subfield N),
    IsClosed (K' : Set N) → F.ReducedIdealEqWithUnit → IsWound F.Ibar → EmbeddingPairsAgreeOnRelationCoeffs p F →
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] (T : K' →+* H), (∀ y, ‖T y‖ = ‖y‖) → F.PreservesOrthonormal T) →
    (∀ a, lam a ∈ F.P ∧ t a = lam a * F.u a) → (∀ i, ∃ a, F.a (F.tIdx i) ⟨0, F.m_pos⟩ = t a) →
    (∀ a, ‖((π (Multiplicative.ofAdd (c a)) : K'ˣ) : K')‖ = Real.exp (c a)) →
    (∀ a l, F.M a l = ((π (Multiplicative.ofAdd (c a)))⁻¹ : K'ˣ) * mm a l) →
    (∀ a, mm a a = 1) → (∀ a l, a < l → mm a l = 0) →
    ρ' < 1 → (∀ i, alp (F.s0 i) = ((F.al (F.s0 i) : K') : N)) → (∀ x, ‖alp x - ((F.al x : K') : N)‖ ≤ ρ') →
    IsClosed (Eplus : Set N) → (∀ a, ((t a : K') : N) ∈ Eplus) → (∀ x, alp x ∈ Eplus) →
    ∃ θ : N, IsSeparable Eplus θ ∧
      ForallIsometricEmbeddingPairs (Eplus ⊔ Subfield.closure {θ}) fun _ _ i₁ i₂ =>
        PairAgreesWithRelationCoeffs (fun a => ((t a : K') : N)) (F.a.map K'.subtype) (fun a => Real.exp (c a)) (mm.map K'.subtype) i₁ i₂

noncomputable def intMonomial {N : Type u} [Field N] {r : ℕ} (x : Fin r → N) (b : Fin r → ℤ) : N := ∏ l, x l ^ b l

def ExistsResidueValueBasisOfOrthogonalMonomials : Prop :=
  ∀ (K₂ : Type u) [NormedField K₂] [IsUltrametricDist K₂] [CompleteSpace K₂] [CharP K₂ p] (κ : Subfield K₂)
    (es d r : ℕ) (s : Fin es → κ) (W : Fin d → K₂) (x' : Fin r → K₂),
    (∀ x ∈ κ, x ≠ 0 → ‖x‖ = 1) → Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p s →
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim (fun i => (s i : K₂)) (Sum.elim W x')) →
    (∀ (a : (Fin es ⊕ Fin d ⊕ Fin r → Fin p) → K₂) (J : Fin es ⊕ Fin d ⊕ Fin r → Fin p),
      ‖monomial p (Sum.elim (fun i => (s i : K₂)) (Sum.elim W x')) J‖ * ‖a J‖ ^ p ≤
        ‖∑ I, monomial p (Sum.elim (fun i => (s i : K₂)) (Sum.elim W x')) I * a I ^ p‖) →
    (∀ b : Fin r → ℤ, ‖intMonomial x' b‖ = 1 → b = 0) →
    (∀ (N : ℕ) (cf : Fin N → κ) (a : Fin N → Fin d → ℕ) (b : Fin N → Fin r → ℕ), Function.Injective (fun i => (a i, b i)) →
      ‖∑ i, (cf i : K₂) * (∏ l, W l ^ a i l) * ∏ l, x' l ^ b i l‖ =
        ⨆ i, ‖(cf i : K₂)‖ * ‖∏ l, x' l ^ b i l‖) →
    ∀ B : Subfield K₂, (B : Set K₂) = closure ((Subfield.closure ((κ : Set K₂) ∪ Set.range W ∪ Set.range x')) : Set K₂) →
    FiniteDimensional B K₂ → Algebra.IsSeparable B K₂ →
    ∃ (F' : Subfield K₂) (r' : ℕ) (x'' : Fin r' → K₂), (∀ f ∈ F', f ≠ 0 → ‖f‖ = 1) ∧ (∀ a, x'' a ≠ 0) ∧
      (∀ (N : ℕ) (f : Fin N → F') (b : Fin N → Fin r' → ℤ), Function.Injective b →
        ‖∑ i, (f i : K₂) * intMonomial x'' (b i)‖ = ⨆ i, ‖(f i : K₂)‖ * ‖intMonomial x'' (b i)‖) ∧
      (∀ b : Fin r' → ℤ, ‖intMonomial x'' b‖ = 1 → b = 0) ∧
      (∀ y : K₂, y ≠ 0 → ∃ b : Fin r' → ℤ, ‖y‖ = ‖intMonomial x'' b‖) ∧
      ∀ y : K₂, ∀ ε > 0, ∃ z ∈ Subfield.closure ((F' : Set K₂) ∪ Set.range x''), ‖y - z‖ < ε

def IsGaussSection {N : Type u} [NormedField N] (M : Subfield N) (π : Multiplicative ℝ →* Nˣ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → M) (γ : Fin n → ℝ), Function.Injective γ →
    ‖∑ i, (a i : N) * ((π (Multiplicative.ofAdd (γ i)) : Nˣ) : N)‖ = ⨆ i, ‖(a i : N)‖ * Real.exp (γ i)

def ExistsGaussSectionExtension : Prop :=
  ∀ (N : Type u) [NormedField N] [IsUltrametricDist N], ∃ (NT : Type u) (_ : NormedField NT)
    (_ : IsUltrametricDist NT) (_ : CompleteSpace NT) (ι : N →+* NT) (π : Multiplicative ℝ →* NTˣ),
    (∀ x, ‖ι x‖ = ‖x‖) ∧ (∀ a, ‖((π a : NTˣ) : NT)‖ = Real.exp (Multiplicative.toAdd a)) ∧
    IsGaussSection ι.fieldRange π ∧
    ∀ y : NT, ∀ ε > 0, ∃ z ∈ ι.fieldRange ⊔ Subfield.closure (Set.range fun a => ((π a : NTˣ) : NT)), ‖y - z‖ < ε

def MemOfInvariantUnderEmbeddingPairs : Prop :=
  ∀ (N : Type u) [NormedField N] [IsUltrametricDist N] [CompleteSpace N] [CharP N p] (K₂ : Subfield N) (n : ℕ)
    (t : Fin n → K₂), IsClosed (K₂ : Set N) → Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t → Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => (t i : N)) →
    (∀ (a : (Fin n → Fin p) → N) (J : Fin n → Fin p),
      ‖monomial p (fun i => (t i : N)) J‖ * ‖a J‖ ^ p ≤ ‖∑ I, monomial p (fun i => (t i : N)) I * a I ^ p‖) →
    ∀ a : N, ForallIsometricEmbeddingPairs K₂ (fun _ _ ι₁ ι₂ => ι₁ a = ι₂ a) → a ∈ K₂

def UnitriangularApproxOfPairWeightedBounds : Prop :=
  ∀ (N : Type u) [NormedField N] [IsUltrametricDist N] [CompleteSpace N] [CharP N p] (K₂ : Subfield N) (n m : ℕ)
    (t : Fin n → K₂) (c : Fin m → ℝ) (mm : Matrix (Fin m) (Fin m) N), IsClosed (K₂ : Set N) → Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t →
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => (t i : N)) →
    (∀ (a : (Fin n → Fin p) → N) (J : Fin n → Fin p),
      ‖monomial p (fun i => (t i : N)) J‖ * ‖a J‖ ^ p ≤ ‖∑ I, monomial p (fun i => (t i : N)) I * a I ^ p‖) →
    (∀ a, 0 < c a) → (∀ a, mm a a = 1) → (∀ a l, a < l → mm a l = 0) →
    ForallIsometricEmbeddingPairs K₂ (fun _ _ ι₁ ι₂ => PairAgreesWithWeightedTransition (fun _ : Fin 0 => (0 : N)) c mm ι₁ ι₂) →
    ∀ ρ₁ : ℝ, 1 < ρ₁ → ∃ mm₁ : Matrix (Fin m) (Fin m) N, (∀ a l, mm₁ a l ∈ K₂) ∧ (∀ a, mm₁ a a = 1) ∧
      (∀ a l, a < l → mm₁ a l = 0) ∧ ∀ a l, ‖(mm₁ * mm⁻¹) a l‖ ≤ ρ₁ * (c a / c l) ∧ ‖(mm * mm₁⁻¹) a l‖ ≤ ρ₁ * (c a / c l)

def SeparableExtOfLaurentClosureIsLaurent : Prop :=
  ∀ (N : Type u) [NormedField N] [IsUltrametricDist N] [CompleteSpace N] [CharP N p]
    (K' C : Subfield N) (T : N) (es : ℕ) (tC : Fin es → C) (tK : Fin es → K'),
    IsClosed (K' : Set N) → (C : Set N) ⊆ K' → (∀ x ∈ C, x ≠ 0 → ‖x‖ = 1) →
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tC → (∀ i, (tK i : N) = tC i) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p tK →
    0 < ‖T‖ → ‖T‖ < 1 →
    (∀ (n : ℕ) (a : Fin n → K'), ‖∑ i, (a i : N) * T ^ (i : ℕ)‖ = ⨆ i, ‖(a i : N)‖ * ‖T‖ ^ (i : ℕ)) →
    (∀ y : N, ∀ ε > 0, ∃ z ∈ Subfield.closure ((K' : Set N) ∪ {T}), ‖y - z‖ < ε) →
    ∀ (E : Subfield N), (E : Set N) = closure (Subfield.closure ((C : Set N) ∪ {T}) : Set N) →
    ∀ (K1 : IntermediateField E N), IsClosed (K1 : Set N) → FiniteDimensional E K1 → Algebra.IsSeparable E K1 →
      ∃ C1 : IntermediateField C N, (C1 : Set N) ⊆ K' ∧ FiniteDimensional C C1 ∧ Algebra.IsSeparable C C1 ∧
        (K1 : Set N) = closure (Subfield.closure ((C1 : Set N) ∪ {T}) : Set N)

def IsWoundLinearSubstDiagonalIff : Prop :=
  ∀ (κ : Type u) [Field κ] (m : ℕ) (d : Fin m → κ), (∀ a, d a ≠ 0) →
    ∀ J : Set (MvPolynomial (Fin m) κ), IsWound J ↔ IsWound (linearSubst (Matrix.diagonal d) '' J)

def SeparablePairAgreementDiagonalNormalized : Prop :=
  ∀ (N : Type u) [NormedField N] [IsUltrametricDist N] [CompleteSpace N] [CharP N p] (κ : Type u) [Field κ]
    (K' : Subfield N) (F : FrobeniusFiniteFrame p K' κ) (t : Fin F.j → K') (lam : Fin F.j → K') (alp : κ →+* N) (ρ' : ℝ)
    (Eplus : Subfield N),
    IsClosed (K' : Set N) → F.ReducedIdealEqWithUnit → IsWound F.Ibar → EmbeddingPairsAgreeOnRelationCoeffs p F →
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T : K' →+* H), (∀ y, ‖T y‖ = ‖y‖) →
      F.PreservesOrthonormalWithUnit T) →
    (∀ a, lam a ∈ F.P ∧ lam a ≠ 0 ∧ t a = lam a * F.u a) → (∀ i, ∃ a, F.a (F.tIdx i) ⟨0, F.m_pos⟩ = t a) →
    ρ' < 1 → (∀ i, alp (F.s0 i) = ((F.al (F.s0 i) : K') : N)) → (∀ x, ‖alp x - ((F.al x : K') : N)‖ ≤ ρ') →
    IsClosed (Eplus : Set N) → (∀ a, ((t a : K') : N) ∈ Eplus) → (∀ x, alp x ∈ Eplus) →
    (∃ x ∈ Eplus, x ≠ 0 ∧ ‖x‖ ≠ 1) →
    ∃ θ : N, IsSeparable Eplus θ ∧
      ForallIsometricEmbeddingPairs (Eplus ⊔ Subfield.closure {θ}) fun _ _ i₁ i₂ =>
        PairAgreesWithRelationCoeffs (fun a => ((t a : K') : N)) (F.a.map K'.subtype) (fun a => ‖((F.M a a : K') : N)‖⁻¹)
          ((Matrix.of fun a l => ((F.M a a)⁻¹ * F.M a l : K')).map K'.subtype) i₁ i₂

def ExistsSeparableSubfieldPairCondition : Prop := ForallDescentLevel k p .top fun {K P _ _ _ _ _ _ G η _ t j hj} s e' Y => e' = 0 → j = s →
  DeckTransformProperties Y.S₀ hj → ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound →
    ∀ (B : Subfield Y.T.K') (tK : Fin j → Y.T.K') (aK : Matrix (Fin F.M1) (Fin F.M) Y.T.K')
      (mmK : Matrix (Fin F.M) (Fin F.M) Y.T.K'),
      (∀ a, (tK a : P) = η (t (Fin.castLE hj a))) → (∀ r l, (aK r l : P) = F.a r l) →
      (∀ a l, (mmK a l : P) = (F.A a a)⁻¹ * F.A a l) →
      (B : Set Y.T.K') = closure ((Subfield.closure ({y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
        {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}) : Set Y.T.K')) →
    ∃ (K₂ : Subfield Y.T.K') (θ : Y.T.K'), IsClosed (K₂ : Set Y.T.K') ∧ IsSeparable B θ ∧
      K₂ = B ⊔ Subfield.closure {θ} ∧
      (∀ x ∈ K₂, ∀ ε > 0, ∃ h : K, ‖(x : P) - η h‖ < ε) ∧
      (∀ x ∈ G.kap, ∃ y ∈ K₂, (y : P) = η x) ∧ (∀ a, tK a ∈ K₂) ∧
      ForallIsometricEmbeddingPairs K₂ fun _ _ i₁ i₂ => PairAgreesWithRelationCoeffs tK aK (fun a => ‖F.A a a‖⁻¹) mmK i₁ i₂

def SeparableExtOfLaurentClosureIsLaurentOfNormSurjective : Prop :=
  ∀ (N : Type u) [NormedField N] [IsUltrametricDist N] [CompleteSpace N] [CharP N p]
    (K' C : Subfield N) (T : N) (es : ℕ) (tC : Fin es → C) (tK : Fin es → K'),
    IsClosed (K' : Set N) → (∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r) → (C : Set N) ⊆ K' → (∀ x ∈ C, x ≠ 0 → ‖x‖ = 1) →
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tC → (∀ i, (tK i : N) = tC i) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p tK →
    0 < ‖T‖ → ‖T‖ < 1 →
    (∀ (n : ℕ) (a : Fin n → K'), ‖∑ i, (a i : N) * T ^ (i : ℕ)‖ = ⨆ i, ‖(a i : N)‖ * ‖T‖ ^ (i : ℕ)) →
    (∀ y : N, ∀ ε > 0, ∃ z ∈ Subfield.closure ((K' : Set N) ∪ {T}), ‖y - z‖ < ε) →
    ∀ (E : Subfield N), (E : Set N) = closure (Subfield.closure ((C : Set N) ∪ {T}) : Set N) →
    ∀ (K1 : IntermediateField E N), IsClosed (K1 : Set N) → FiniteDimensional E K1 → Algebra.IsSeparable E K1 →
      ∃ C1 : IntermediateField C N, (C1 : Set N) ⊆ K' ∧ FiniteDimensional C C1 ∧ Algebra.IsSeparable C C1 ∧
        (K1 : Set N) = closure (Subfield.closure ((C1 : Set N) ∪ {T}) : Set N)

def FrameReductionDiagonalMulEq : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] (m : ℕ) (M : Matrix (Fin m) (Fin m) E)
    (I : Set (MvPolynomial (Fin m) E)) (d : Fin m → E) (db : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField E),
    (∀ a, ‖d a‖ = 1) → (∀ a, Desingularization.NonarchimedeanAnalysis.IsReduction (C (d a) : MvPowerSeries (Fin m) E) (MvPolynomial.C (db a))) →
    frameReduction (Matrix.diagonal d * M) I = linearSubst (Matrix.diagonal fun a => (db a)⁻¹) '' frameReduction M I

def NormalizedPBasisOrthonormalInSectionClosure : Prop :=
  ∀ (NT : Type u) [NormedField NT] [IsUltrametricDist NT] [CompleteSpace NT] [CharP NT p] (N : Subfield NT)
    (π : Multiplicative ℝ →* NTˣ) (n : ℕ) (t : Fin n → N),
    IsClosed (N : Set NT) → Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t → (∀ a, (t a : NT) ≠ 0) →
    (∀ (c : (Fin n → Fin p) → N) (J : Fin n → Fin p),
      ‖monomial p (fun i => (t i : NT)) J‖ * ‖(c J : NT)‖ ^ p ≤ ‖∑ I, monomial p (fun i => (t i : NT)) I * (c I : NT) ^ p‖) →
    (∀ a, ‖((π a : NTˣ) : NT)‖ = Real.exp (Multiplicative.toAdd a)) → IsGaussSection N π →
    (∀ y : NT, ∀ ε > 0, ∃ w ∈ N ⊔ Subfield.closure (Set.range fun a => ((π a : NTˣ) : NT)), ‖y - w‖ < ε) →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun a => (t a : NT) / ((π (Multiplicative.ofAdd (Real.log ‖(t a : NT)‖)) : NTˣ) : NT))

def OrthogonalPBasisOfSphericallyCompleteImmediate : Prop :=
  ∀ (MT : Type u) [NormedField MT] [IsUltrametricDist MT] [CompleteSpace MT] [CharP MT p] (K₂ M : Subfield MT)
    (n : ℕ) (t : Fin n → K₂) (hKM : K₂ ≤ M),
    IsClosed (K₂ : Set MT) → Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t → (∀ a, (t a : MT) ≠ 0) →
    (∀ (c : (Fin n → Fin p) → K₂) (J : Fin n → Fin p),
      ‖monomial p (fun i => (t i : MT)) J‖ * ‖(c J : MT)‖ ^ p ≤ ‖∑ I, monomial p (fun i => (t i : MT)) I * (c I : MT) ^ p‖) →
    (∀ x ∈ M, x ≠ 0 → ∃ c ∈ K₂, ‖x - c‖ < ‖x‖) → Desingularization.AbsorbingWords.SphericallyComplete M →
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun a => (⟨(t a : MT), hKM (t a).2⟩ : M)) ∧
      ∀ (c : (Fin n → Fin p) → M) (J : Fin n → Fin p),
        ‖monomial p (fun i => (t i : MT)) J‖ * ‖(c J : MT)‖ ^ p ≤ ‖∑ I, monomial p (fun i => (t i : MT)) I * (c I : MT) ^ p‖

def ExistsSectionOfIsAlgClosed : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] (P₀ : Subfield P), IsAlgClosed P₀ →
    (∀ r : ℝ, 0 ≤ r → ∃ x ∈ P₀, ‖x‖ = r) →
    ∃ π : Multiplicative ℝ →* Pˣ, ∀ a, ((π a : Pˣ) : P) ∈ P₀ ∧ ‖((π a : Pˣ) : P)‖ = Real.exp (Multiplicative.toAdd a)

def DistLtOneOfAdditiveSystemCompositumClosureOfGauss : Prop :=
  ∀ (M' : Type u) [NormedField M'] [IsUltrametricDist M'] [CompleteSpace M'] [CharP M' p] (K₂ K1 M : Subfield M')
    (π : Multiplicative ℝ →* M'ˣ) (F' : Subfield M') (r : ℕ) (x'' : Fin r → M'),
    (∀ a, ‖((π a : M'ˣ) : M')‖ = Real.exp (Multiplicative.toAdd a)) → (∀ f ∈ F', f ≠ 0 → ‖f‖ = 1) →
    F' ≤ K₂ → (∀ l, x'' l ∈ K₂) → IsClosed (K₂ : Set M') →
    (∀ y ∈ K₂, ∀ ε > 0, ∃ z ∈ Subfield.closure ((F' : Set M') ∪ Set.range x''), ‖y - z‖ < ε) →
    (∀ (N : ℕ) (f : Fin N → F') (b : Fin N → Fin r → ℤ), Function.Injective b →
      ‖∑ i, (f i : M') * intMonomial x'' (b i)‖ = ⨆ i, ‖(f i : M')‖ * ‖intMonomial x'' (b i)‖) →
    (∀ b : Fin r → ℤ, ‖intMonomial x'' b‖ = 1 → b = 0) →
    K₂ ≤ M → (∀ x ∈ M, x ≠ 0 → ∃ c ∈ K₂, ‖x - c‖ < ‖x‖) → IsGaussSection M π →
    (∀ y : M', ∀ ε > 0, ∃ z ∈ M ⊔ Subfield.closure (Set.range fun a => ((π a : M'ˣ) : M')), ‖y - z‖ < ε) →
    (K1 : Set M') = closure (((K₂ ⊔ Subfield.closure (Set.range fun a => ((π a : M'ˣ) : M')) : Subfield M')) : Set M') →
    (∀ x : M', x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) → DistLtOneOfAdditiveSystem p K1

def DistToSubfieldLeSectionClosureCompositum : Prop :=
  ∀ (NT : Type u) [NormedField NT] [IsUltrametricDist NT] (N K : Subfield NT) (π : Multiplicative ℝ →* NTˣ),
    K ≤ N → (∀ a, ‖((π a : NTˣ) : NT)‖ = Real.exp (Multiplicative.toAdd a)) → IsGaussSection N π →
    ∀ a ∈ N, ∀ c ∈ closure (((K ⊔ Subfield.closure (Set.range fun a => ((π a : NTˣ) : NT)) : Subfield NT)) : Set NT), ∀ δ > 0,
      ∃ c' ∈ K, ‖a - c'‖ < ‖a - c‖ + δ

def ImmediateSectionClosureCompositum : Prop :=
  ∀ (MT : Type u) [NormedField MT] [IsUltrametricDist MT] (K₂ M : Subfield MT) (π : Multiplicative ℝ →* MTˣ),
    K₂ ≤ M → (∀ x ∈ M, x ≠ 0 → ∃ c ∈ K₂, ‖x - c‖ < ‖x‖) →
    (∀ a, ‖((π a : MTˣ) : MT)‖ = Real.exp (Multiplicative.toAdd a)) → IsGaussSection M π →
    ∀ x ∈ closure (((M ⊔ Subfield.closure (Set.range fun a => ((π a : MTˣ) : MT)) : Subfield MT)) : Set MT), x ≠ 0 →
      ∃ c ∈ closure (((K₂ ⊔ Subfield.closure (Set.range fun a => ((π a : MTˣ) : MT)) : Subfield MT)) : Set MT), ‖x - c‖ < ‖x‖

def NoLowerTriangularFrameNearOfGaussCompositumClosure : Prop := ForallDescentLevel k p .top fun {K P _ _ _ _ _ _ _ η n _ j _} s e' Y => e' = 0 → j = s → j < n →
  ∀ F : CoeffFrame Y.T.toGroundSetting, Y.T.toUltrametricSetting.OrthonormalOverUnitBall →
    ∀ (K₂ : Subfield P) (π : Multiplicative ℝ →* Pˣ) (A'' : Matrix (Fin F.M) (Fin F.M) P),
      K₂ ≤ Y.T.K' → (∀ x ∈ K₂, ∀ ε > 0, ∃ h : K, ‖x - η h‖ < ε) →
      (∀ a, ((π a : Pˣ) : P) ∈ Y.T.P₀ ∧ ‖((π a : Pˣ) : P)‖ = Real.exp (Multiplicative.toAdd a)) →
      IsGaussSection K₂ π →
      (∀ (nn : ℕ) (w : Fin nn → Fin F.M → K₂) (γ : Fin nn → ℝ), Function.Injective γ →
        ‖∑ i, ((π (Multiplicative.ofAdd (γ i)) : Pˣ) : P) * ∑ l, (w i l : P) * η (F.h l)‖ =
          ⨆ i, Real.exp (γ i) * ‖∑ l, (w i l : P) * η (F.h l)‖) →
      (∀ a l, A'' a l ∈ closure (((K₂ ⊔ Subfield.closure (Set.range fun a => ((π a : Pˣ) : P)) : Subfield P)) : Set P)) →
      (∀ a, A'' a a ≠ 0) → (∀ a l, a < l → A'' a l = 0) → IsFrameDistLE A'' F.A 1 → False

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
