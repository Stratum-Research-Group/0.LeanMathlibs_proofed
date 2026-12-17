import Desingularization.LogResolution.SphericallyCompleteFields.NormedResidueField
import Desingularization.WeightedSupNorm.SpanPowersSeparable
import Desingularization.CompleteValuedFields.NonarchimedeanPBasisDefs
open Polynomial Filter Topology

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem mem_valuationSubring_of_isIntegralOrthonormalBasis {Kc K1 : Subfield Kb} {r : ℕ} {β : Fin r → Kb} (hob : IsIntegralOrthonormalBasis Kc K1 β) (i : Fin r) :
    β i ∈ valuationSubring K1 := mem_valuationSubring.2 (hob.1 i)

noncomputable def basisResidues {Kc K1 : Subfield Kb} {r : ℕ} {β : Fin r → Kb} (hob : IsIntegralOrthonormalBasis Kc K1 β) :
    Fin r → residueField K1 := fun i => residue K1 ⟨β i, mem_valuationSubring_of_isIntegralOrthonormalBasis hob i⟩

theorem residue_mem_residueSubfield {Kc K1 : Subfield Kb} (h : Kc ≤ K1) (x : valuationSubring K1) (hx : (x : Kb) ∈ Kc) :
    residue K1 x ∈ residueSubfield Kc K1 h := ⟨x, hx, rfl⟩

theorem mem_span_basisResidues {Kc K1 : Subfield Kb} (h : Kc ≤ K1) {r : ℕ} {β : Fin r → Kb} (hob : IsIntegralOrthonormalBasis Kc K1 β)
    (y : residueField K1) : y ∈ Submodule.span (residueSubfield Kc K1 h) (Set.range (basisResidues hob)) := by
  obtain ⟨x, rfl⟩ := residue_surjective K1 y
  obtain ⟨c, hcK, hxc⟩ := hob.2.2 x (mem_valuationSubring.1 x.2).1
  have hc1 : ∀ i, ‖c i‖ ≤ 1 := fun i => (hob.2.1 c hcK i).trans (hxc ▸ (mem_valuationSubring.1 x.2).2)
  have hcO : ∀ i, c i ∈ valuationSubring K1 := fun i => mem_valuationSubring.2 ⟨h (hcK i), hc1 i⟩
  have hx : x = ∑ i, (⟨β i, mem_valuationSubring_of_isIntegralOrthonormalBasis hob i⟩ : valuationSubring K1) * ⟨c i, hcO i⟩ := by
    apply Subtype.ext; push_cast; exact hxc
  rw [hx, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have := Submodule.smul_mem (Submodule.span (residueSubfield Kc K1 h) (Set.range (basisResidues hob)))
    (⟨_, residue_mem_residueSubfield h ⟨c i, hcO i⟩ (hcK i)⟩ : residueSubfield Kc K1 h) (Submodule.subset_span ⟨i, rfl⟩)
  convert this using 1
  rw [map_mul, mul_comm]; rfl

theorem linearIndependent_basisResidues {Kc K1 : Subfield Kb} (h : Kc ≤ K1) {r : ℕ} {β : Fin r → Kb} (hob : IsIntegralOrthonormalBasis Kc K1 β) :
    LinearIndependent (residueSubfield Kc K1 h) (basisResidues hob) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  by_contra hj
  have hl : ∀ i, ∃ x : valuationSubring K1, (x : Kb) ∈ Kc ∧ residue K1 x = g i := fun i => (g i).2
  choose x hxK hxg using hl
  have hS : residue K1 (∑ i, (⟨β i, mem_valuationSubring_of_isIntegralOrthonormalBasis hob i⟩ : valuationSubring K1) * x i) = 0 := by
    rw [map_sum, ← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hxg i, mul_comm]; rfl
  rw [residue_eq_zero_iff] at hS
  push_cast at hS
  have h1 := hob.2.1 (fun i => (x i : Kb)) hxK j
  have hxj : ¬ ‖(x j : Kb)‖ < 1 := by
    rw [← residue_eq_zero_iff, hxg j]; exact fun h0 => hj (Subtype.ext h0)
  exact hxj (lt_of_le_of_lt h1 hS)

theorem finrank_residueField_eq {Kc K1 : Subfield Kb} (h : Kc ≤ K1) {r : ℕ} {β : Fin r → Kb} (hob : IsIntegralOrthonormalBasis Kc K1 β) :
    FiniteDimensional (residueSubfield Kc K1 h) (residueField K1) ∧ Module.finrank (residueSubfield Kc K1 h) (residueField K1) = r := by
  have hsp : ⊤ ≤ Submodule.span (residueSubfield Kc K1 h) (Set.range (basisResidues hob)) := fun y _ => mem_span_basisResidues h hob y
  set B := Module.Basis.mk (linearIndependent_basisResidues h hob) hsp
  exact ⟨Module.Finite.of_basis B, by rw [Module.finrank_eq_card_basis B, Fintype.card_fin]⟩

theorem charP_residueField (p : ℕ) [Fact p.Prime] [CharP Kb p] (K1 : Subfield Kb) : CharP (residueField K1) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  have : (p : valuationSubring K1) = 0 := Subtype.ext (by push_cast; exact CharP.cast_eq_zero Kb p)
  rw [← map_natCast (residue K1), this, map_zero]

end Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis
