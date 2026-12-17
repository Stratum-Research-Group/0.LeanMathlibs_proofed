import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.UniversalReductionProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def tauConstant {K : IntermediateField k Ω} (C : LocalUniformization.MonomialChart w K) : C.Index → Ω :=
  Sum.elim C.x (Sum.elim (fun j => 1 + C.y j) C.W)

def IsStandard {K : IntermediateField k Ω} (C : LocalUniformization.MonomialChart w K) (θ : Ω) (G : Polynomial Ω) : Prop :=
  G.Monic ∧ (∀ i, G.coeff i ∈ C.base) ∧ G.eval θ = 0 ∧ w ((derivative G).eval θ) = 1 ∧
    (C.R : Set Ω) = LocalUniformization.valuationCenter w (C.base ⊔ Algebra.adjoin (LocalUniformization.valuationRing k w) {θ})

end

section
variable (p : ℕ) {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
  {Ωf : Type u} [Field Ωf] (wf : Valuation Ωf ℝ≥0) (sh : Ωf →*₀ Ω) {kf : Subfield Ωf}

def IsNearWithinTwo (a : Ω) (z : Ωf) : Prop := w (sh z - a) ^ 2 ≤ w (p : Ω)

def IsNearWithinFour (a : Ω) (z : Ωf) : Prop := w (sh z - a) ^ 4 ≤ w (p : Ω)

structure ModelWithUniformizer (K : IntermediateField k Ω) (n : ℕ) (H : ℝ≥0) (LL Lf : IntermediateField kf Ωf) (Cf : LocalUniformization.MonomialChart wf Lf) : Prop where
  vff : IsValuedFunctionFieldOverGround k (restrict w K)
  datum : ∃ (E : ℝ≥0) (τ : Fin n → valuationRing w K) (τf : Fin n → Ωf), IsGoodBasis w E K τ ∧ IsSmall w p n E ∧ (∀ i, sh (τf i) = τ i) ∧
    TiltingDatum p w wf sh E K τf LL
  model : IsModel w wf K LL Lf
  eta : IsSmall w p n (H ^ 4) ∧ (H ^ 8) ^ 4 * w (p : Ω) < 1
  eps : H⁻¹ < Cf.expNegEpsilon
  pi : H⁻¹ < wf (algebraMap kf Ωf Cf.π)

structure StandardCoordinateModel (K K' : IntermediateField k Ω) {n : ℕ} {Lf : IntermediateField kf Ωf} (Cf : LocalUniformization.MonomialChart wf Lf)
    (e : Fin n ≃ Cf.Index) (τ₂ : Fin n → valuationRing w K) (θ : Ω) (π : k) (x0 : Ω) : Prop where
  sub : ((K ⊔ k⟮θ⟯ : IntermediateField k Ω) : Set Ω) ⊆ henselization w K
  le : K' ≤ K ⊔ k⟮θ⟯
  vff' : IsValuedFunctionFieldOverGround k (restrict w K')
  vff1 : IsValuedFunctionFieldOverGround k (restrict w (K ⊔ k⟮θ⟯))
  mem' : ∀ j, (τ₂ j : Ω) ∈ K'
  gen : K' = adjoin k (Set.range (fun j => (τ₂ j : Ω)) ∪ {θ})
  coord : x0 * ∏ i : Fin Cf.r, (τ₂ (e.symm (Sum.inl i)) : Ω) = algebraMap k Ω π
  pi : w (sh (algebraMap kf Ωf Cf.π) - algebraMap k Ω π) ≤ w (p : Ω) * w (algebraMap k Ω π)
  std : ∃ (G : Polynomial Ω) (θf : Ωf) (Gf : Polynomial Ωf), (G.Monic ∧
      (∀ i, G.coeff i ∈ Algebra.adjoin (LocalUniformization.valuationRing k w) (insert x0 (Set.range fun j => (τ₂ j : Ω)))) ∧ G.eval θ = 0 ∧
      w ((derivative G).eval θ) = 1) ∧ IsStandard wf Cf θf Gf ∧ G.natDegree = Gf.natDegree ∧
    (∀ i, IsNearWithinFour p w sh (G.coeff i) (Gf.coeff i)) ∧ IsNearWithinFour p w sh θ θf

end

def HasSharpSurjection : Prop := ExistsTiltingDatumForAll.{u} fun _ _ _ Ω _ _ _ _ _ _ sh _ => ∀ a : Ω, ∃ z, sh z = a

def HasPreparation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] (Ω : Type u) [Field Ω] [CharP Ω p] [Algebra k Ω] [IsAlgClosed Ω]
    (w : Valuation Ω ℝ≥0), Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) →
    ∀ (K : IntermediateField k Ω) (C : LocalUniformization.MonomialChart w K) (H : ℝ≥0), IsValuedFunctionFieldOverGround k (restrict w K) → IsBroad w K → 1 < H →
      H⁻¹ < C.expNegEpsilon → H⁻¹ < w (algebraMap k Ω C.π) →
      ∀ (n : ℕ) (e : Fin n ≃ C.Index) (τ₁ : Fin n → valuationRing w K), (∀ j, (τ₁ j : Ω) = tauConstant w C (e j)) →
        ∀ a : LocalUniformization.valuationRing k w, w (algebraMap k Ω a) * H ^ 3 ≤ 1 → IsLiftable w K τ₁ a

def HasCoordinates : Prop := ExistsTiltingDatumForAll.{u} fun p k _ Ω _ _ w Ωf _ wf sh kf =>
  ∀ (K : IntermediateField k Ω) (n : ℕ) (H : ℝ≥0) (LL Lf : IntermediateField kf Ωf) (Cf : LocalUniformization.MonomialChart wf Lf),
    ModelWithUniformizer p w wf sh K n H LL Lf Cf → ∀ e : Fin n ≃ Cf.Index,
      ∃ τ₂ : Fin n → valuationRing w K, ∀ j, IsNearWithinTwo p w sh (τ₂ j : Ω) (tauConstant wf Cf (e j))

def HasReduction : Prop := ExistsTiltingDatumForAll.{u} fun p k _ Ω _ _ w Ωf _ wf sh kf =>
  ∀ (K : IntermediateField k Ω) (n : ℕ) (H : ℝ≥0) (LL Lf : IntermediateField kf Ωf) (Cf : LocalUniformization.MonomialChart wf Lf),
    ModelWithUniformizer p w wf sh K n H LL Lf Cf → ∀ (e : Fin n ≃ Cf.Index) (τ₂ : Fin n → valuationRing w K),
      (∀ j, IsNearWithinTwo p w sh (τ₂ j : Ω) (tauConstant wf Cf (e j))) → IsGoodBasis w (H ^ 4) K τ₂

def HasChartReduction : Prop := ExistsTiltingDatumForAll.{u} fun p k _ Ω _ _ w Ωf _ wf sh kf =>
  ∀ (K : IntermediateField k Ω) (n : ℕ) (H : ℝ≥0) (LL Lf : IntermediateField kf Ωf) (Cf : LocalUniformization.MonomialChart wf Lf),
    ModelWithUniformizer p w wf sh K n H LL Lf Cf → ∀ (e : Fin n ≃ Cf.Index) (τ₂ : Fin n → valuationRing w K),
      (∀ j, IsNearWithinTwo p w sh (τ₂ j : Ω) (tauConstant wf Cf (e j))) → IsGoodBasis w (H ^ 4) K τ₂ →
      ∃ (θ : Ω) (K' : IntermediateField k Ω) (π : k) (x0 : Ω) (_ : LocalUniformization.MonomialChart w K'), StandardCoordinateModel p w wf sh K K' Cf e τ₂ θ π x0

def HasGoodSubfield (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K K₂ : IntermediateField k Ω) (n : ℕ) (E : ℝ≥0) (τ : Fin n → valuationRing w K) (τ' : Fin n → valuationRing w K₂), IsGoodBasis w E K τ →
    IsValuedFunctionFieldOverGround k (restrict w K₂) → (K₂ : Set Ω) ⊆ henselization w K → (∀ i, (τ' i : Ω) = τ i) → IsGoodBasis w E K₂ τ'

def AllHaveGoodSubfield : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => HasGoodSubfield k Ω w

def HasComparison : Prop := ExistsTiltingDatumForAll.{u} fun p k _ Ω _ _ w Ωf _ wf sh kf =>
  ∀ (K K' : IntermediateField k Ω) (n : ℕ) (H : ℝ≥0) (LL Lf : IntermediateField kf Ωf) (Cf : LocalUniformization.MonomialChart wf Lf)
    (e : Fin n ≃ Cf.Index) (τ₂ : Fin n → valuationRing w K) (θ : Ω) (π : k) (x0 : Ω), ModelWithUniformizer p w wf sh K n H LL Lf Cf →
    (∀ j, IsNearWithinTwo p w sh (τ₂ j : Ω) (tauConstant wf Cf (e j))) → StandardCoordinateModel p w wf sh K K' Cf e τ₂ θ π x0 →
    ∀ (τ₂f : Fin n → Ωf) (KK LL' : IntermediateField kf Ωf), (∀ i, sh (τ₂f i) = τ₂ i) →
      TiltingDatum p w wf sh (H ^ 4) K' τ₂f KK → TiltingDatum p w wf sh (H ^ 4) (K ⊔ k⟮θ⟯) τ₂f LL' → KK = LL'

def IsSufficient : Prop := ExistsTiltingDatumForAll.{u} fun p k _ Ω _ _ w Ωf _ wf sh kf =>
  ∀ (K' K₁ : IntermediateField k Ω) (n : ℕ) (E : ℝ≥0) (τ : Fin n → valuationRing w K₁) (τf : Fin n → Ωf) (KK LL' : IntermediateField kf Ωf),
    K' ≤ K₁ → IsGoodBasis w E K₁ τ → (∀ i, (τ i : Ω) ∈ K') → (∀ i, sh (τf i) = τ i) →
    TiltingDatum p w wf sh E K' τf KK → TiltingDatum p w wf sh E K₁ τf LL' → KK = LL' → (K₁ : Set Ω) ⊆ henselization w K'

def HenselizationSandwich : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w =>
  ∀ K' K₁ : IntermediateField k Ω, K' ≤ K₁ → (K₁ : Set Ω) ⊆ henselization w K' → henselization w K₁ = henselization w K'

def HenselizationInvariant : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w =>
  ∀ K' K : IntermediateField k Ω, henselization w K' = henselization w K → Algebra.trdeg k K' = Algebra.trdeg k K ∧ LocalUniformization.HasSameRationalRankAndResidueTranscendenceDegree w K' K

def ComparisonImplication : Prop := HasPreparation.{u} → NewtonLifting.lift.{u, u, u, u} → HasComparison.{u}

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications
