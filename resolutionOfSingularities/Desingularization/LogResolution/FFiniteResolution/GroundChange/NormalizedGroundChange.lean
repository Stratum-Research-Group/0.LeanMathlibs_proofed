import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange

open Desingularization.LogResolution.ThickLocalUniformization

section
variable (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] (v : Valuation K ℝ≥0)

noncomputable def monomial {ι : Type} [Fintype ι] (u : ι → K) (I : ι → Fin p) : K := ∏ i, u i ^ (I i : ℕ)

def IsResiduePBasis {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → K) : Prop :=
  (∀ i, v (u i) = 1) ∧
  (∀ g : K, v g ≤ 1 → ∃ a : (ι → Fin p) → K, (∀ I, v (a I) ≤ 1) ∧ v (g - ∑ I, monomial p u I * a I ^ p) < 1) ∧
  ∀ a : (ι → Fin p) → K, (∀ I, v (a I) ≤ 1) → v (∑ I, monomial p u I * a I ^ p) < 1 → ∀ I, v (a I) < 1

def IsValueGroupModPBasis {ι : Type} [Fintype ι] (x : ι → K) : Prop :=
  (∀ i, x i ≠ 0) ∧
  (∀ g : K, g ≠ 0 → ∃ (a : ι → Fin p) (z : K), z ≠ 0 ∧ v g = (∏ i, v (x i) ^ (a i : ℕ)) * v z ^ p) ∧
  ∀ (a : ι → Fin p) (z : K), (∏ i, v (x i) ^ (a i : ℕ)) = v z ^ p → a = 0

structure IsConvergentFamily (θ : K →+* PowerSeries K) (Λ : ℝ≥0) : Prop where
  pos : 0 < Λ
  const : ∀ g, PowerSeries.coeff 0 (θ g) = g
  coeff_mul_pow_degree_lt : ∀ g, g ≠ 0 → ∀ m, 0 < m → v (PowerSeries.coeff m (θ g)) * Λ ^ m < v g
  grp : ∃ c : ℝ≥0, c < 1 ∧ ∀ g l m,
    v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ g))) - ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ g))
      * Λ ^ (m + l) ≤ c * v g
  exits : ∀ Λ₁ : ℝ≥0, Λ < Λ₁ → ∃ g, g ≠ 0 ∧ ∃ m, 0 < m ∧ v g ≤ v (PowerSeries.coeff m (θ g)) * Λ₁ ^ m

def HasPolynomialFamily : Prop :=
  ∃ (θ : K →+* PowerSeries K) (Λ : ℝ≥0), IsConvergentFamily v θ Λ ∧
    (∀ g, Filter.Tendsto (fun m => v (PowerSeries.coeff m (θ g)) * Λ ^ m) Filter.atTop (nhds 0)) ∧
    ∃ (N : ℕ) (τ : Fin N → K), IsPBasis p τ ∧ ∀ i, ∃ M, ∀ m, M < m → PowerSeries.coeff m (θ (τ i)) = 0

end

section
variable (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem inValuationClosure_trans {A B C : Set Ω} (h1 : InValuationClosure w A B) (h2 : InValuationClosure w B C) : InValuationClosure w A C := by
  intro a ha ε hε
  obtain ⟨b, hb, hab⟩ := h1 a ha ε hε
  obtain ⟨c, hc, hbc⟩ := h2 b hb ε hε
  refine ⟨c, hc, ?_⟩
  have : a - c = (a - b) + (b - c) := by ring
  rw [this]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hab hbc)

def IsNormalized (κ : Subfield Ω) (L : IntermediateField κ Ω) : Prop :=
  ∃ (a b c d M : ℕ) (sI : Fin a → κ) (W : Fin b → L) (x' : Fin c → L) (s' : Fin d → κ) (t'' : Fin M → L),
    IsPBasis p (Sum.elim (fun i => algebraMap κ L (sI i))
      (Sum.elim W (Sum.elim x' (Sum.elim (fun i => algebraMap κ L (s' i)) t'')))) ∧
    IsPBasis p (Sum.elim sI s') ∧
    IsResiduePBasis p (Desingularization.restrict w L) (Sum.elim (fun i => algebraMap κ L (sI i)) W) ∧
    IsValueGroupModPBasis p (Desingularization.restrict w L) x' ∧
    Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w L) W

def GroundChangeDirection (κ₁ : Subfield Ω) (κ₂ : Subfield Ω) (L₂ : IntermediateField κ₂ Ω) : Prop :=
  ∃ (D : Subalgebra κ₂ Ω) (A : Subring Ω) (nn : Ideal A) (φ : κ₁ →+* A ⧸ nn) (ρ : ℝ≥0),
    D.FG ∧ (∀ x ∈ D, x ∈ L₂ ∧ w x ≤ 1) ∧ (A : Set Ω) = Desingularization.LogResolution.LocalMonomialization.centerLocalization w D ∧ ρ < 1 ∧
    (∀ x ∈ nn, w (x : Ω) ≤ ρ) ∧
    ∀ (a : κ₁) (y : A), Ideal.Quotient.mk nn y = φ a → w ((y : Ω) - (a : Ω)) ≤ ρ

def IsGroundChangeSetting (κ₁ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω) (κ₂ : Subfield Ω) (L₂ : IntermediateField κ₂ Ω) : Prop :=
  (IsFFinite κ₁ p ∧ IsFFinite κ₂ p ∧ Desingularization.IsRankOneFunctionFieldValuation κ₁ (Desingularization.restrict w L₁) ∧ Desingularization.IsRankOneFunctionFieldValuation κ₂ (Desingularization.restrict w L₂) ∧
    InValuationClosure w L₁ L₂ ∧ InValuationClosure w L₂ L₁ ∧
    ∃ (N : ℕ) (τ₁ : Fin N → L₁) (τ₂ : Fin N → L₂), (∀ i, (τ₁ i : Ω) = τ₂ i ∧ w (τ₁ i : Ω) ≤ 1) ∧
      IsPBasis p τ₁ ∧ IsPBasis p τ₂) ∧
  GroundChangeDirection w κ₁ κ₂ L₂ ∧ GroundChangeDirection w κ₂ κ₁ L₁

def IsTerminalDatum (κ : Subfield Ω) (L : IntermediateField κ Ω) (κ'' : Subfield Ω) (l : IntermediateField κ'' Ω)
    (T : Ω) : Prop :=
  (∃ (ι : κ ≃+* κ'') (ρ : ℝ≥0), ρ < 1 ∧ ∀ a : κ, w ((ι a : Ω) - (a : Ω)) ≤ ρ) ∧
  Desingularization.IsRankOneFunctionFieldValuation κ'' (Desingularization.restrict w l) ∧ IsThick p (Desingularization.restrict w l) ∧ Algebra.trdeg κ'' l < Algebra.trdeg κ L ∧
  Desingularization.rationalRank (Desingularization.restrict w l) = Desingularization.rationalRank (Desingularization.restrict w L) ∧ Desingularization.residueTrdeg κ'' (Desingularization.restrict w l) = Desingularization.residueTrdeg κ (Desingularization.restrict w L) ∧
  InValuationClosure w (l ⊔ κ''⟮T⟯ : IntermediateField κ'' Ω) L ∧ InValuationClosure w L (l ⊔ κ''⟮T⟯ : IntermediateField κ'' Ω) ∧
  ∃ (N : ℕ) (t : Fin N → (l ⊔ κ''⟮T⟯ : IntermediateField κ'' Ω)), (∀ i, (t i : Ω) ∈ L) ∧ IsPBasis p t

end

variable (p : ℕ) [Fact p.Prime]

def TerminalDatumExists : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) → IsThick p (Desingularization.restrict w L) →
      IsNormalized p w κ L → Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L →
      ∃ (κ'' : Subfield Ω) (l : IntermediateField κ'' Ω) (T : Ω), IsTerminalDatum p w κ L κ'' l T

def PolynomialFamilyExists : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) → IsThick p (Desingularization.restrict w L) →
      IsNormalized p w κ L → Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L → HasPolynomialFamily p (Desingularization.restrict w L)

def SliceTheorem : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) → IsThick p (Desingularization.restrict w L) →
      IsNormalized p w κ L → Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L → HasPolynomialFamily p (Desingularization.restrict w L) →
      ∃ (κ'' : Subfield Ω) (l : IntermediateField κ'' Ω) (T : Ω), IsTerminalDatum p w κ L κ'' l T

theorem terminalDatumExists_of_sliceTheorem (hB : PolynomialFamilyExists.{u} p) (hS : SliceTheorem.{u} p) : TerminalDatumExists.{u} p := by
  intro Ω _ _ _ w hc κ L hκ hL ht hN hpos
  exact hS Ω w hc κ L hκ hL ht hN hpos (hB Ω w hc κ L hκ hL ht hN hpos)

section
variable (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def IsThickGroundChangeSetting (κ₁ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω) (κ₂ : Subfield Ω) (L₂ : IntermediateField κ₂ Ω) : Prop :=
  IsGroundChangeSetting p w κ₁ L₁ κ₂ L₂ ∧ IsThick p (Desingularization.restrict w L₁) ∧ IsThick p (Desingularization.restrict w L₂)

end

def ExistsNormalizedGroundChangeThick : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) → IsThick p (Desingularization.restrict w L) →
      Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L →
      ∃ (κ' : Subfield Ω) (L' : IntermediateField κ' Ω), IsFFinite κ' p ∧ Desingularization.IsRankOneFunctionFieldValuation κ' (Desingularization.restrict w L') ∧
        IsThick p (Desingularization.restrict w L') ∧ IsNormalized p w κ' L' ∧ Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L' ∧
        Algebra.trdeg κ' L' ≤ Algebra.trdeg κ L ∧ InValuationClosure w L L' ∧ InValuationClosure w L' L ∧ IsThickGroundChangeSetting p w κ L κ' L'

def MonomialChartUniformizationDescendsOfThickGroundChange : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ₁ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω) (κ₂ : Subfield Ω) (L₂ : IntermediateField κ₂ Ω),
      IsThickGroundChangeSetting p w κ₁ L₁ κ₂ L₂ → Desingularization.MonomialChartUniformization κ₂ (Desingularization.restrict w L₂) → Desingularization.MonomialChartUniformization κ₁ (Desingularization.restrict w L₁)

def TerminalDatumYieldsRefinedSetting : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω) (κ'' : Subfield Ω) (l : IntermediateField κ'' Ω) (T : Ω),
      IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) → IsThick p (Desingularization.restrict w L) → IsTerminalDatum p w κ L κ'' l T →
      IsFFinite κ'' p ∧ Transcendental l T ∧ IsThick p (Desingularization.restrict w (l ⊔ κ''⟮T⟯)) ∧
        Desingularization.LogResolution.LocalMonomialization.SameRatRankResTrdeg w l (l ⊔ κ''⟮T⟯) ∧ IsThickGroundChangeSetting p w κ L κ'' (l ⊔ κ''⟮T⟯)

theorem reduceTrdegOfPosCorank_of_groundChangeThick (hGroundChangeThick : ExistsNormalizedGroundChangeThick.{u} p) (hU : TerminalDatumExists.{u} p) (hT : TerminalDatumYieldsRefinedSetting.{u} p)
    (hC : MonomialChartUniformizationDescendsOfThickGroundChange.{u} p) : ForAllCompleteAlgClosed.{u} p fun Ω _ _ w => ReduceTrdegOfPosCorank p Ω w := by
  intro Ω _ _ _ w hc κ L hκ hL ht hpos
  have h1 := hGroundChangeThick Ω w hc κ L hκ hL ht hpos
  refine h1.elim fun κ' h1 => h1.elim fun L' h1 => ?_
  have h2 := hU Ω w hc κ' L' h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1
  refine h2.elim fun κ'' h2 => h2.elim fun l h2 => h2.elim fun T hD => ?_
  have h3 := hT Ω w hc κ' L' κ'' l T h1.1 h1.2.1 h1.2.2.1 hD
  refine ⟨κ'', l, T, h3.1, hD.2.1, lt_of_lt_of_le hD.2.2.2.1 h1.2.2.2.2.2.1, h3.2.1,
    inValuationClosure_trans w hD.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.1, inValuationClosure_trans w h1.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.1,
    h3.2.2.1, h3.2.2.2.1, fun h => hC Ω w hc κ L κ' L' h1.2.2.2.2.2.2.2.2 (hC Ω w hc κ' L' κ'' _ h3.2.2.2.2 h)⟩

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange
