import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.TaylorStableIdeals

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def ExistsLevelContainingLogCoord : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) [CharZero g.Eb] (K : Type u) [Field K] [Algebra g.Eb K]
    (R : Subalgebra g.vE.integer K) (πR : Set K), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R → IsVertical g R → ∀ (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (f : K),
    ∃ L : FunctionFieldForm g K, f ∈ Set.range L.incl ∧ IsPointDefinedOverForm L R ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint (L.restrictSubalgebra R) ∧ (∀ i, (C.e i : K) ∈ Set.range L.incl) ∧
      (∀ i, C.y i ∈ Set.range L.incl) ∧ (∀ i, C.W i ∈ Set.range L.incl) ∧ ∀ s i, (C.t s i : g.Eb) ∈ L.E

def TaylorMapCoeffRestriction : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (r c d r' c' d' : ℕ)
    (hr : r' = r) (hc : c' = c) (hd : d' = d)
    (e : Fin r → Kˣ) (es : Fin r' → L.FormFieldˣ) (_ : ∀ i, L.incl (es i : L.FormField) = (e (Fin.cast hr i) : K))
    (y : Fin c → K) (ys : Fin c' → L.FormField) (_ : ∀ i, L.incl (ys i) = y (Fin.cast hc i))
    (W : Fin d → K) (Ws : Fin d' → L.FormField) (_ : ∀ i, L.incl (Ws i) = W (Fin.cast hd i)),
    Algebra.IsSeparable (IntermediateField.adjoin L.E (Set.range (Sum.elim (fun i => (es i : L.FormField)) (Sum.elim ys Ws)))) L.FormField →
    ∀ (τ : K →ₐ[g.Eb] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K) (τ' : L.FormField →ₐ[L.E] MvPowerSeries (Fin r' ⊕ Fin c' ⊕ Fin d') L.FormField),
    (∀ f, constantCoeff (τ f) = f) →
    (∀ i, τ (e i) = C (e i : K) * (1 + C 1 * X (Sum.inl i))) → (∀ i, τ (y i) = C (y i) + C 1 * X (Sum.inr (Sum.inl i))) →
    (∀ i, τ (W i) = C (W i) + C 1 * X (Sum.inr (Sum.inr i))) →
    (∀ f, constantCoeff (τ' f) = f) →
    (∀ i, τ' (es i) = C (es i : L.FormField) * (1 + C 1 * X (Sum.inl i))) → (∀ i, τ' (ys i) = C (ys i) + C 1 * X (Sum.inr (Sum.inl i))) →
    (∀ i, τ' (Ws i) = C (Ws i) + C 1 * X (Sum.inr (Sum.inr i))) →
    ∀ (x : L.FormField) (N : (Fin r' ⊕ Fin c' ⊕ Fin d') →₀ ℕ),
      L.incl (coeff N (τ' x)) =
        coeff (N.equivMapDomain (Equiv.sumCongr (finCongr hr) (Equiv.sumCongr (finCongr hc) (finCongr hd)))) (τ (L.incl x))

end Desingularization.SemistableReduction.LevelIdeals
