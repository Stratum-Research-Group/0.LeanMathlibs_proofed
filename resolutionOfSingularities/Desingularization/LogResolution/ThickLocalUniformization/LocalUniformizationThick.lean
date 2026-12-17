import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LocalUniformization.ResolutionAndUniformization
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
open scoped NNReal IntermediateField
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization

def IsFFinite (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] : Prop := (frobenius k p).Finite

def IsPBasis (p : ℕ) {R : Type u} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R) : Prop :=
  ∀ f : R, ∃! a : (ι → Fin p) → R, f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p

section
variable (p : ℕ) {K : Type u} [Field K]

def IsPIndependent {m : ℕ} (b : Fin m → K) : Prop := ∀ a : Fin m → K, ∑ i, b i * a i ^ p = 0 → ∀ i, a i = 0

def IsThick (v : Valuation K ℝ≥0) : Prop :=
  ∀ (m : ℕ) (b : Fin m → K), IsPIndependent p b →
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (a : Fin m → K) (i : Fin m), c * v (a i) ^ p ≤ v (∑ j, b j * a j ^ p)

def IsCompleteValuation (w : Valuation K ℝ≥0) : Prop :=
  ∀ x : ℕ → K, (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, w (x m - x n) < ε) →
    ∃ y, ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n ≥ N, w (x n - y) < ε

def InValuationClosure (w : Valuation K ℝ≥0) (A B : Set K) : Prop := ∀ a ∈ A, ∀ ε : ℝ≥0, 0 < ε → ∃ b ∈ B, w (a - b) < ε
end

def LocalUniformizationThick (k : Type u) [Field k] (p n : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), Desingularization.IsRankOneFunctionFieldValuation k v → IsThick p v →
    Algebra.trdeg k K = n → Desingularization.MonomialChartUniformization k v

def LocalUniformizationThickOfFFinite (p : ℕ) [Fact p.Prime] (n : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFinite k p → LocalUniformizationThick k p n

section
variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def ReduceTrdegOfPosCorank : Prop :=
  ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) → IsThick p (Desingularization.restrict w L) →
    Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L →
    ∃ (κ' : Subfield Ω) (l : IntermediateField κ' Ω) (T : Ω), IsFFinite κ' p ∧ Desingularization.IsRankOneFunctionFieldValuation κ' (Desingularization.restrict w l) ∧
      Algebra.trdeg κ' l < Algebra.trdeg κ L ∧ Transcendental l T ∧
      InValuationClosure w (l ⊔ κ'⟮T⟯ : IntermediateField κ' Ω) L ∧ InValuationClosure w L (l ⊔ κ'⟮T⟯ : IntermediateField κ' Ω) ∧
      IsThick p (Desingularization.restrict w (l ⊔ κ'⟮T⟯)) ∧ Desingularization.LogResolution.LocalMonomialization.SameRatRankResTrdeg w l (l ⊔ κ'⟮T⟯) ∧
      (Desingularization.MonomialChartUniformization κ' (Desingularization.restrict w (l ⊔ κ'⟮T⟯)) → Desingularization.MonomialChartUniformization κ (Desingularization.restrict w L))

def LocalUniformizationAdjoinTranscendental : Prop :=
  ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω) (T : Ω) (n : ℕ), IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) →
    Algebra.trdeg κ l = n → Transcendental l T → IsThick p (Desingularization.restrict w (l ⊔ κ⟮T⟯)) → Desingularization.LogResolution.LocalMonomialization.SameRatRankResTrdeg w l (l ⊔ κ⟮T⟯) →
    LocalUniformizationThickOfFFinite.{u} p n → Desingularization.MonomialChartUniformization κ (Desingularization.restrict w (l ⊔ κ⟮T⟯))

def LocalUniformizationOfCorankZero : Prop :=
  ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) → ¬ Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L →
    Desingularization.MonomialChartUniformization κ (Desingularization.restrict w L)
end

def ExistsCompleteAlgClosedAmbient (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), IsFFinite k p → Desingularization.IsRankOneFunctionFieldValuation k v →
    IsThick p v →
    ∃ (Ω : Type u) (_ : Field Ω) (_ : CharP Ω p) (_ : IsAlgClosed Ω) (w : Valuation Ω ℝ≥0) (κ : Subfield Ω)
      (L : IntermediateField κ Ω), IsCompleteValuation w ∧ IsFFinite κ p ∧ Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) ∧ IsThick p (Desingularization.restrict w L) ∧
      Algebra.trdeg κ L = Algebra.trdeg k K ∧ (Desingularization.MonomialChartUniformization κ (Desingularization.restrict w L) → Desingularization.MonomialChartUniformization k v)

def ForAllCompleteAlgClosed (p : ℕ) [Fact p.Prime]
    (S : ∀ (Ω : Type u) [Field Ω] [CharP Ω p], Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w → S Ω w

def LocalUniformizationThickAllDegrees (p : ℕ) [Fact p.Prime] : Prop := ∀ n, LocalUniformizationThickOfFFinite.{u} p n

theorem localUniformizationThickAllDegrees_of_reduceTrdegOfPosCorank (p : ℕ) [Fact p.Prime] (hA : ExistsCompleteAlgClosedAmbient.{u} p) (hD : ForAllCompleteAlgClosed.{u} p fun Ω _ _ w => ReduceTrdegOfPosCorank p Ω w)
    (hM : ForAllCompleteAlgClosed.{u} p fun Ω _ _ w => LocalUniformizationAdjoinTranscendental p Ω w) (h0 : ForAllCompleteAlgClosed.{u} p fun Ω _ _ w => LocalUniformizationOfCorankZero p Ω w) :
    LocalUniformizationThickAllDegrees.{u} p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k _ _ hk K _ _ v hv ht hn
    obtain ⟨Ω, _, _, _, w, κ, L, hc, hκ, hL, htL, htr, hback⟩ := hA k K v hk hv ht
    apply hback
    by_cases hpos : Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L
    · obtain ⟨κ', l, T, hκ', hl, hlt, hT, -, -, hth, hrs, himp⟩ := hD Ω w hc κ L hκ hL htL hpos
      rw [htr, hn] at hlt
      obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (hlt.trans Cardinal.natCast_lt_aleph0)
      have hmn : m < n := by
        rw [hm] at hlt
        exact_mod_cast hlt
      exact himp (hM Ω w hc κ' l T m hκ' hl hm hT hth hrs (ih m hmn))
    · exact h0 Ω w hc κ L hκ hL hpos

end Desingularization.LogResolution.ThickLocalUniformization
