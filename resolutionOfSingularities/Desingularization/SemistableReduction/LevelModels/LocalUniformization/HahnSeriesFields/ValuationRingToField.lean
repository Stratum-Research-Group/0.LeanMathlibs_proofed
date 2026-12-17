import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SimpleRootSystem
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdjoinAsQuotientOfEvaluations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldConsequences
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
open Polynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem trdeg_adjoinParams_lt_countable_cardinal (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (hK : Algebra.EssFiniteType k K) :
    Algebra.trdeg k (adjoinParams K a) < Cardinal.aleph0 := by
  have hKfg : K.FG := essFiniteType_iff.1 hK
  have hfg : (adjoinParams K a).FG := fg_sup hKfg (fg_adjoin_of_finite (Set.finite_range a))
  have : Algebra.EssFiniteType k (adjoinParams K a) := essFiniteType_iff.2 hfg
  exact trdeg_lt_aleph0 k _

theorem algHom_eq_on_henselization_of_eq_on (L : IntermediateField k Ω) (j j' : Ω →ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (hj' : ∀ z, ‖j' z‖ = ‖z‖) (h : ∀ f ∈ L, j f = j' f) : ∀ x ∈ henselization (normValuation Ω) L, j x = j' x := by
  intro x hx
  by_contra hne
  have hpos : 0 < ‖j x - j' x‖₊ := nnnorm_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨c, hc, hc'⟩ := hx.2 _ hpos
  have hlt : ‖x - c‖₊ < ‖j x - j' x‖₊ := hc'
  have e : j x - j' x = j (x - c) - j' (x - c) := by
    rw [map_sub, map_sub, h c hc]; ring
  have hle : ‖j x - j' x‖ ≤ ‖x - c‖ := by
    rw [e]
    refine (norm_sub_le_max _ _).trans ?_
    rw [hj, hj', max_self]
  have hlt' : ‖x - c‖ < ‖j x - j' x‖ := by exact_mod_cast hlt
  linarith

noncomputable def valuationRingToField (L : IntermediateField k Ω) : (restrictValuation (normValuation Ω) L).integer →+* Ω :=
  (L.val : L →+* Ω).comp (restrictValuation (normValuation Ω) L).integer.subtype

theorem exists_map_valuationRingToField_eq (L : IntermediateField k Ω) (q : Polynomial Ω) (hq : ∀ i, q.coeff i ∈ L) (hq1 : CoeffsNormLeOne q) :
    ∃ qV : Polynomial (restrictValuation (normValuation Ω) L).integer, qV.map (valuationRingToField L) = q := by
  have hmem : q ∈ Polynomial.lifts (valuationRingToField L) := (Polynomial.lifts_iff_coeff_lifts q).2 fun n =>
    ⟨⟨⟨q.coeff n, hq n⟩, by change ‖q.coeff n‖₊ ≤ 1; exact_mod_cast hq1 n⟩, rfl⟩
  exact (Polynomial.mem_lifts q).1 hmem

theorem valuationRingToField_eval (L : IntermediateField k Ω) {qV : Polynomial (restrictValuation (normValuation Ω) L).integer} {q : Polynomial Ω}
    (h : qV.map (valuationRingToField L) = q) (r : (restrictValuation (normValuation Ω) L).integer) : valuationRingToField L (qV.eval r) = q.eval (valuationRingToField L r) := by
  rw [← h, Polynomial.eval_map, Polynomial.eval₂_hom]

theorem eval₂_restrictPoint_eq_map_eval (L : IntermediateField k Ω) {qV : Polynomial (restrictValuation (normValuation Ω) L).integer} {q : Polynomial Ω}
    (h : qV.map (valuationRingToField L) = q) (j : Ω →ₐ[k] Ω) (P : L →ₐ[k] Ω) (hjP : ∀ f : L, j f = P f) (θ : Ω) :
    Polynomial.eval₂ (restrictPoint P (restrictValuation (normValuation Ω) L).integer) (j θ) qV = j (q.eval θ) := by
  have e : restrictPoint P (restrictValuation (normValuation Ω) L).integer = (j : Ω →+* Ω).comp (valuationRingToField L) := by
    ext r; simp [restrictPoint, valuationRingToField, hjP]
  rw [e, ← h, Polynomial.eval_map]
  exact (Polynomial.hom_eval₂ qV (valuationRingToField L) (j : Ω →+* Ω) θ).symm

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction
