import Desingularization.SemistableReduction.EquivariantFamilies.SimpleRootPresentation
import Desingularization.SemistableReduction.EquivariantFamilies.SeparableRootQuotient
import Desingularization.SemistableReduction.AbhyankarInequality.HenselianValuationTheorems
import Desingularization.SemistableReduction.StableCharts.GaussExtensionCriteria
open Polynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ActionExtension
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem trdeg_adjoinTuple_finite (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (hK : Algebra.EssFiniteType k K) :
    Algebra.trdeg k (adjoinTuple K a) < Cardinal.aleph0 := by
  have hfg : K.FG := essFiniteType_iff.1 hK
  have hfg' : (adjoinTuple K a).FG := fg_sup hfg (fg_adjoin_of_finite (Set.finite_range a))
  have : Algebra.EssFiniteType k (adjoinTuple K a) := essFiniteType_iff.2 hfg'
  exact trdeg_lt_aleph0 k _

theorem apply_eq_of_mem_henselization (L : IntermediateField k Ω) (j j' : Ω →ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (hj' : ∀ z, ‖j' z‖ = ‖z‖) (h : ∀ f ∈ L, j f = j' f) : ∀ x ∈ Desingularization.henselization (normValuation Ω) L, j x = j' x := by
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

noncomputable def integerToAmbient (L : IntermediateField k Ω) : (Desingularization.restrict (normValuation Ω) L).integer →+* Ω :=
  (L.val : L →+* Ω).comp (Desingularization.restrict (normValuation Ω) L).integer.subtype

theorem exists_map_integerToAmbient_eq (L : IntermediateField k Ω) (q : Polynomial Ω) (hq : ∀ i, q.coeff i ∈ L) (hq1 : CoeffsNormLeOne q) :
    ∃ qV : Polynomial (Desingularization.restrict (normValuation Ω) L).integer, qV.map (integerToAmbient L) = q := by
  have hl : q ∈ Polynomial.lifts (integerToAmbient L) := (Polynomial.lifts_iff_coeff_lifts q).2 fun n =>
    ⟨⟨⟨q.coeff n, hq n⟩, by change ‖q.coeff n‖₊ ≤ 1; exact_mod_cast hq1 n⟩, rfl⟩
  exact (Polynomial.mem_lifts q).1 hl

theorem integerToAmbient_eval (L : IntermediateField k Ω) {qV : Polynomial (Desingularization.restrict (normValuation Ω) L).integer} {q : Polynomial Ω}
    (h : qV.map (integerToAmbient L) = q) (r : (Desingularization.restrict (normValuation Ω) L).integer) : integerToAmbient L (qV.eval r) = q.eval (integerToAmbient L r) := by
  rw [← h, Polynomial.eval_map, Polynomial.eval₂_hom]

theorem eval₂_restrictPoint_apply_eq_apply_eval (L : IntermediateField k Ω) {qV : Polynomial (Desingularization.restrict (normValuation Ω) L).integer} {q : Polynomial Ω}
    (h : qV.map (integerToAmbient L) = q) (j : Ω →ₐ[k] Ω) (P : L →ₐ[k] Ω) (hjP : ∀ f : L, j f = P f) (θ : Ω) :
    Polynomial.eval₂ (restrictPoint P (Desingularization.restrict (normValuation Ω) L).integer) (j θ) qV = j (q.eval θ) := by
  have e : restrictPoint P (Desingularization.restrict (normValuation Ω) L).integer = (j : Ω →+* Ω).comp (integerToAmbient L) := by
    ext r; simp [restrictPoint, integerToAmbient, hjP]
  rw [e, ← h, Polynomial.eval_map]
  exact (Polynomial.hom_eval₂ qV (integerToAmbient L) (j : Ω →+* Ω) θ).symm

end Desingularization.SemistableReduction.EquivariantActions.ActionExtension
