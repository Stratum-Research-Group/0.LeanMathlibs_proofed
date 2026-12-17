import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ClosureInCompletion
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_conjugate_sub_eq {F : IntermediateField k Ω} (hG : IsConjugateInvariantValuation w F) {a a' : Ω} (ha : IsIntegral F a)
    (ha' : aeval a' (minpoly F a) = 0) (c : Ω) (hc : c ∈ F) : w (a' - c) = w (a - c) := by
  have hi : IsIntegral F (a - algebraMap F Ω ⟨c, hc⟩) := ha.sub isIntegral_algebraMap
  have := hG _ (a' - algebraMap F Ω ⟨c, hc⟩) hi (by
    rw [minpoly.sub_algebraMap]
    simp [aeval_comp, ha'])
  simpa using this

theorem eq_of_aeval_minpoly_eq_zero_of_approx {F : IntermediateField k Ω} (hG : IsConjugateInvariantValuation w F) {a a' : Ω} (ha : IsIntegral F a)
    (hcl : ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ F, w (a - c) < ε) (ha' : aeval a' (minpoly F a) = 0) :
    a' = a := by
  by_contra hne
  have hpos : 0 < w (a - a') := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact sub_ne_zero.2 (Ne.symm hne)
  obtain ⟨c, hc, hlt⟩ := hcl _ hpos
  have h1 := valuation_conjugate_sub_eq hG ha ha' c hc
  have h2 : w (a - a') ≤ max (w (a - c)) (w (a' - c)) := by
    have := w.map_sub (a - c) (a' - c)
    rwa [show a - c - (a' - c) = a - a' by ring] at this
  rw [h1, max_self] at h2
  exact absurd hlt (not_lt.2 h2)

theorem mem_of_mem_henselization [IsAlgClosed Ω] {F : IntermediateField k Ω} (hG : IsConjugateInvariantValuation w F) {a : Ω}
    (ha : a ∈ henselization w F) : a ∈ F := by
  obtain ⟨hsep, hcl⟩ := ha
  have hint : IsIntegral F a := hsep.isIntegral
  set q := (minpoly F a).map (algebraMap F Ω) with hq
  have hnd : q.roots.Nodup := nodup_roots (Polynomial.Separable.map hsep)
  have hsub : q.roots ≤ {a} := by
    rw [Multiset.le_iff_subset hnd]
    intro r hr
    rw [mem_roots', IsRoot, hq, eval_map_algebraMap] at hr
    rw [Multiset.mem_singleton]
    exact eq_of_aeval_minpoly_eq_zero_of_approx hG hint hcl hr.2
  have hc := Multiset.card_le_card hsub
  rw [IsAlgClosed.card_roots_eq_natDegree, hq, natDegree_map, Multiset.card_singleton] at hc
  have hpos := minpoly.natDegree_pos hint
  have h1 : (minpoly F a).natDegree = 1 := by omega
  obtain ⟨c, hc'⟩ := (minpoly.natDegree_eq_one_iff).1 h1
  rw [← hc']; exact c.2

theorem mem_henselization_of_mem {F : IntermediateField k Ω} {a : Ω} (ha : a ∈ F) : a ∈ henselization w F := by
  refine ⟨?_, fun ε hε => ⟨a, ha, by simpa using hε⟩⟩
  have : IsSeparable F (algebraMap F Ω ⟨a, ha⟩) := isSeparable_algebraMap _
  simpa using this

theorem isConjugateInvariantValuation_of_le_of_isIntegral {F L : IntermediateField k Ω} (hG : IsConjugateInvariantValuation w F) (hFL : F ≤ L)
    (hL : ∀ a ∈ L, IsIntegral F a) : IsConjugateInvariantValuation w L := by
  intro a b ha hb
  let _ : Algebra F L := (IntermediateField.inclusion hFL).toAlgebra
  have : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral F L := ⟨fun x =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom F L Ω) (algebraMap L Ω).injective).1 (hL x x.2)⟩
  have haF : IsIntegral F a := isIntegral_trans a ha
  apply hG a b haF
  obtain ⟨q, hq⟩ := minpoly.dvd_map_of_isScalarTower F L a
  have : aeval b ((minpoly F a).map (algebraMap F L)) = 0 := by rw [hq, map_mul, hb, zero_mul]
  rwa [Polynomial.aeval_map_algebraMap] at this

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ClosureInCompletion
