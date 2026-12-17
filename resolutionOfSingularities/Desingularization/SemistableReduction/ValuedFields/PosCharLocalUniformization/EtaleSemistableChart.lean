import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.MonomialChart
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationSetting
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableChartLocalUniformization
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization

noncomputable def baseAlgebra {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {K : IntermediateField k Ω} (S : MonomialChart w K) : Subalgebra (valuationRing k w) Ω :=
  Algebra.adjoin (valuationRing k w) ({S.x0} ∪ Set.range S.x ∪ Set.range S.y ∪ Set.range S.W)

def IsStandardForm {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {K : IntermediateField k Ω} (S : MonomialChart w K) (θ : Ω) (G : Polynomial Ω) : Prop :=
  G.Monic ∧ (∀ i, G.coeff i ∈ baseAlgebra S) ∧ G.eval θ = 0 ∧ w ((derivative G).eval θ) = 1 ∧
    (S.R : Set Ω) = valuationCenter w (baseAlgebra S ⊔ Algebra.adjoin (valuationRing k w) {θ})

def IsMinimalStandardForm {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {K : IntermediateField k Ω} (S : MonomialChart w K) (θ : Ω) (G : Polynomial Ω) : Prop :=
  IsStandardForm S θ G ∧ ∀ F : Polynomial Ω, (∀ i, F.coeff i ∈ baseAlgebra S) → F.eval θ = 0 →
    ∃ Q : Polynomial Ω, (∀ i, Q.coeff i ∈ baseAlgebra S) ∧ F = G * Q

def IsNormalAt {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {K : IntermediateField k Ω} (S : MonomialChart w K) : Prop :=
  ∀ a ∈ baseAlgebra S, ∀ b ∈ baseAlgebra S, b ≠ 0 → IsIntegral (baseAlgebra S) (a / b) → a / b ∈ baseAlgebra S

def IsInjectiveAt {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {K : IntermediateField k Ω} (S : MonomialChart w K) : Prop :=
  ∃ f : Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing (valuationRing k w) S.r S.c S.s ⟨S.π, S.pi_lt.le⟩ →ₐ[valuationRing k w] Ω, Function.Injective f ∧
    f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.semistableVar _ _ _ _ _ 0) = S.x0 ∧
    (∀ i : Fin S.r, f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.semistableVar _ _ _ _ _ i.succ) = S.x i) ∧
    (∀ j, f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.smallVar _ _ _ _ _ j) = S.y j) ∧ (∀ l, f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.residueVar _ _ _ _ _ l) = S.W l)

def HasSemistableChartAt {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {K : IntermediateField k Ω} (S : MonomialChart w K) : Prop :=
  ∀ r c s : ℕ, S.r = r → S.c = c → S.s = s →
    ∃ (R : Subalgebra (valuationRing k w) K) (x : Fin (r + 1) → K) (y : Fin c → K) (W : Fin s → K),
      (∀ f : K, f ∈ R ↔ (f : Ω) ∈ S.R) ∧
      Desingularization.SemistableReduction.PositiveCharUniformization.IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrict w K) ⟨S.π, S.pi_lt.le⟩ R x y W ∧
      (∀ ψ : K, S.monomial (ψ : Ω) → Desingularization.SemistableReduction.PositiveCharUniformization.IsMonomial R x ψ) ∧
      (∀ ψ : K, S.IsContainedInFull (ψ : Ω) → Desingularization.SemistableReduction.PositiveCharUniformization.IsPseudouniformizerMultiple R ψ)

def IsPreStandard (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (S : MonomialChart w K), ∃ θ G, IsStandardForm S θ G

def IsNormalChart (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (S : MonomialChart w K), IsNormalAt S

def IsMinimalChart (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (S : MonomialChart w K), IsNormalAt S → (∃ θ G, IsStandardForm S θ G) → ∃ θ G, IsMinimalStandardForm S θ G

def IsInjectiveOnChart (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (S : MonomialChart w K), IsInjectiveAt S

def HasEtaleChart (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (S : MonomialChart w K), IsInjectiveAt S → (∃ θ G, IsMinimalStandardForm S θ G) → HasSemistableChartAt S

def HasSemistableChart (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (S : MonomialChart w K), HasSemistableChartAt S

theorem exists_isEtaleSemistableChart_of_hasLocalUniformization {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (h1 : IsPreStandard k Ω w) (h2 : IsNormalChart k Ω w) (h3 : IsMinimalChart k Ω w) (h4 : IsInjectiveOnChart k Ω w) (h5 : HasEtaleChart k Ω w) :
    HasSemistableChart k Ω w := by
  intro K S
  exact h5 K S (h4 K S) (h3 K S (h2 K S) (h1 K S))

def IsAffineInChart (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (A : Subalgebra (valuationRing k w) K), A.FG → (∀ g ∈ A, restrict w K g ≤ 1) →
    IsFractionRing A K →
    ∃ A' : Subalgebra (valuationRing k w) Ω, IsAffine w K A' ∧ ∀ g : Ω, g ∈ A' ↔ ∃ f ∈ A, (f : Ω) = g

def InvariantPreservedByChart (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ K : IntermediateField k Ω, Desingularization.SemistableReduction.RegularModels.IsValuedFunctionFieldOverGround k (restrict w K) →
    ∃ r s c : ℕ, Desingularization.SemistableReduction.PositiveCharUniformization.IsRationalRank (w.comap (algebraMap k Ω)) (restrict w K) r ∧
      Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueFieldTrdeg (w.comap (algebraMap k Ω)) (restrict w K) s ∧ Desingularization.SemistableReduction.PositiveCharUniformization.HasTranscendenceBasisOfCard k K (r + s + c) ∧
      ∀ S : MonomialChart w K, S.r = r ∧ S.c = c ∧ S.s = s

theorem ne_zero_of_isMonomial {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {K : IntermediateField k Ω} (S : MonomialChart w K) {ψ : Ω} (h : S.monomial ψ) : ψ ≠ 0 := by
  obtain ⟨γ, hγ, e, -, he, a, rfl⟩ := h
  have h1 : algebraMap k Ω γ ≠ 0 := (_root_.map_ne_zero _).2 hγ
  have h2 : e ≠ 0 := fun h0 => by rw [h0, map_zero] at he; exact zero_ne_one he
  have h3 : ∏ i, S.x i ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (S.valIndep.1 i)
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

theorem hasLocalUniformizationMonomialDenominators_of_isEtaleSemistableChart {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hAff : IsAffineInChart k Ω w) (hInv : InvariantPreservedByChart k Ω w) (hCh : HasSemistableChart k Ω w) (K : IntermediateField k Ω)
    (hv : Desingularization.SemistableReduction.RegularModels.IsValuedFunctionFieldOverGround k (restrict w K)) (hE : LocalUniformizationAbove w K) :
    Desingularization.SemistableReduction.PositiveCharUniformization.HasLocalUniformizationMonomialDenominators (w.comap (algebraMap k Ω)) (restrict w K) := by
  classical
  obtain ⟨r, s, c, h1, h2, h3, hS⟩ := hInv K hv
  refine ⟨r, s, c, h1, h2, h3, fun A a1 a2 a3 Ψ hΨ => ?_⟩
  obtain ⟨A', hA', hmem⟩ := hAff K A a1 a2 a3
  obtain ⟨S, hD, hSee⟩ := hE A' hA' (Ψ.image fun f : K => (f : Ω)) (by
    intro ψ hψ
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hψ
    exact ⟨f.2, fun h0 => hΨ (by
      have : f = 0 := Subtype.ext h0
      rwa [this] at hf)⟩)
  obtain ⟨R, x, y, W, hR, hC, hM, hF⟩ := hCh K S r c s (hS S).1 (hS S).2.1 (hS S).2.2
  refine ⟨_, R, x, y, W, hC, ⟨fun f hf => (hR f).2 (hD.1 ((hmem _).2 ⟨f, hf, rfl⟩)), fun g hg => ?_⟩,
    fun ψ hψ => ?_⟩
  · obtain ⟨b', hb', hbM, hgb⟩ := hD.2 (g : Ω) ((hR g).1 hg)
    obtain ⟨b, hb, rfl⟩ := (hmem _).1 hb'
    obtain ⟨a, ha, hab⟩ := (hmem _).1 hgb
    have hb0 : b ≠ 0 := fun h0 => ne_zero_of_isMonomial S hbM (by rw [h0]; rfl)
    refine ⟨a, ha, b, hb, hM b hbM, ?_⟩
    have : g * b = a := Subtype.ext hab.symm
    exact eq_div_of_mul_eq hb0 this
  · obtain ⟨m1, m2, m3⟩ := hSee (ψ : Ω) (Finset.mem_image.2 ⟨ψ, hψ, rfl⟩)
    exact ⟨hM ψ m1, fun h => (hR ψ).2 (m2 h), fun h => hF ψ (m3 h)⟩

def LocalUniformizationForAllValuations (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ K : IntermediateField k Ω, Desingularization.SemistableReduction.RegularModels.IsValuedFunctionFieldOverGround k (restrict w K) → LocalUniformizationAbove w K

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableChartLocalUniformization
