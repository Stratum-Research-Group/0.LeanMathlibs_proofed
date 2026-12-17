import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.CompletionResidueField
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.FrobeniusSpan
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedCharts
open Polynomial Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem norm_le_one_of_orthogonalBasis {Kc K1 : Subfield Kb} {r : ℕ} {β : Fin r → Kb} (hob : baseIntegers Kc K1 β) (i : Fin r) :
    β i ∈ valuationSubring K1 := mem_valuationRing_extension.2 (hob.1 i)

noncomputable def reduction {Kc K1 : Subfield Kb} {r : ℕ} {β : Fin r → Kb} (hob : baseIntegers Kc K1 β) :
    Fin r → residueField K1 := fun i => residue K1 ⟨β i, norm_le_one_of_orthogonalBasis hob i⟩

theorem residue_mem_completion {Kc K1 : Subfield Kb} (h : Kc ≤ K1) (x : valuationSubring K1) (hx : (x : Kb) ∈ Kc) :
    residue K1 x ∈ completionResidueField Kc K1 h := ⟨x, hx, rfl⟩

theorem span_residue_basis {Kc K1 : Subfield Kb} (h : Kc ≤ K1) {r : ℕ} {β : Fin r → Kb} (hob : baseIntegers Kc K1 β)
    (y : residueField K1) : y ∈ Submodule.span (completionResidueField Kc K1 h) (Set.range (reduction hob)) := by
  obtain ⟨x, rfl⟩ := residue_surjective K1 y
  obtain ⟨c, hcK, hxc⟩ := hob.2.2 x (mem_valuationRing_extension.1 x.2).1
  have hc1 : ∀ i, ‖c i‖ ≤ 1 := fun i => (hob.2.1 c hcK i).trans (hxc ▸ (mem_valuationRing_extension.1 x.2).2)
  have hcO : ∀ i, c i ∈ valuationSubring K1 := fun i => mem_valuationRing_extension.2 ⟨h (hcK i), hc1 i⟩
  have hx : x = ∑ i, (⟨β i, norm_le_one_of_orthogonalBasis hob i⟩ : valuationSubring K1) * ⟨c i, hcO i⟩ := by
    apply Subtype.ext; push_cast; exact hxc
  rw [hx, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have := Submodule.smul_mem (Submodule.span (completionResidueField Kc K1 h) (Set.range (reduction hob)))
    (⟨_, residue_mem_completion h ⟨c i, hcO i⟩ (hcK i)⟩ : completionResidueField Kc K1 h) (Submodule.subset_span ⟨i, rfl⟩)
  convert this using 1
  rw [map_mul, mul_comm]; rfl

theorem linearIndependent_residue_basis {Kc K1 : Subfield Kb} (h : Kc ≤ K1) {r : ℕ} {β : Fin r → Kb} (hob : baseIntegers Kc K1 β) :
    LinearIndependent (completionResidueField Kc K1 h) (reduction hob) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  by_contra hj
  have hl : ∀ i, ∃ x : valuationSubring K1, (x : Kb) ∈ Kc ∧ residue K1 x = g i := fun i => (g i).2
  choose x hxK hxg using hl
  have hS : residue K1 (∑ i, (⟨β i, norm_le_one_of_orthogonalBasis hob i⟩ : valuationSubring K1) * x i) = 0 := by
    rw [map_sum, ← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hxg i, mul_comm]; rfl
  rw [residue_eq_zero] at hS
  push_cast at hS
  have h1 := hob.2.1 (fun i => (x i : Kb)) hxK j
  have hxj : ¬ ‖(x j : Kb)‖ < 1 := by
    rw [← residue_eq_zero, hxg j]; exact fun h0 => hj (Subtype.ext h0)
  exact hxj (lt_of_le_of_lt h1 hS)

theorem finiteDimensional_residueField {Kc K1 : Subfield Kb} (h : Kc ≤ K1) {r : ℕ} {β : Fin r → Kb} (hob : baseIntegers Kc K1 β) :
    FiniteDimensional (completionResidueField Kc K1 h) (residueField K1) ∧ Module.finrank (completionResidueField Kc K1 h) (residueField K1) = r := by
  have hsp : ⊤ ≤ Submodule.span (completionResidueField Kc K1 h) (Set.range (reduction hob)) := fun y _ => span_residue_basis h hob y
  set B := Module.Basis.mk (linearIndependent_residue_basis h hob) hsp
  exact ⟨Module.Finite.of_basis B, by rw [Module.finrank_eq_card_basis B, Fintype.card_fin]⟩

theorem charP_residueField (p : ℕ) [Fact p.Prime] [CharP Kb p] (K1 : Subfield Kb) : CharP (residueField K1) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  have : (p : valuationSubring K1) = 0 := Subtype.ext (by push_cast; exact CharP.cast_eq_zero Kb p)
  rw [← map_natCast (residue K1), this, map_zero]

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension
