import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FormEtaleAndValuationExtension
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FreeBasisExtension
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LinearDisjointSymm
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseChangeSubalgebraRepresentation
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LinearlyDisjointSquare
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

namespace EtaleDescent
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem algebraMap_mem_of_valuation_le_one (A : Subalgebra g.vE.integer K) {c : g.Eb} (hc : g.vE c ≤ 1) : algebraMap g.Eb K c ∈ A :=
  A.algebraMap_mem (⟨c, hc⟩ : g.vE.integer)

theorem exists_linearIndep_expansion_of_isChartDefinedOver (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (s : Finset A) :
    ∃ (m : ℕ) (e : Fin (m + 1) → g.Eb) (u : A → Fin (m + 1) → L.comapSubalgebra A), e 0 = 1 ∧ (∀ j, g.vE (e j) ≤ 1) ∧ Desingularization.SemistableReduction.LevelSubrings.LinearIndepOverSubfield L.toDiscretelyValuedSubfield e ∧
      ∀ a ∈ s, (a : K) = ∑ j, algebraMap g.Eb K (e j) * L.incl (u a j) := by
  classical
  choose N c b hcb hrep using fun a : A => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sum_repr_of_mem_baseChangeSubalgebra L (L.comapSubalgebra A) (a : K) (hch ▸ a.2)
  let T : Finset g.Eb := s.biUnion fun a => Finset.univ.image (c a)
  have hT : ∀ x ∈ T, g.vE x ≤ 1 := by
    intro x hx
    obtain ⟨a, -, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
    exact (hcb a q).1
  obtain ⟨m, e, α, he0, he, hind, hα, hsum⟩ := Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne kk g L.toDiscretelyValuedSubfield T.card (fun i => (T.equivFin.symm i : g.Eb))
    (fun i => hT _ (T.equivFin.symm i).2)
  let α₁ : g.Eb → Fin (m + 1) → g.Eb := fun x j => if h : x ∈ T then α (T.equivFin ⟨x, h⟩) j else 0
  have hα₁ : ∀ x j, α₁ x j ∈ L.E ∧ g.vE (α₁ x j) ≤ 1 := by
    intro x j
    by_cases h : x ∈ T
    · simp only [α₁, dif_pos h]; exact hα _ j
    · simp only [α₁, dif_neg h]; exact ⟨L.E.zero_mem, by simp⟩
  have hα₂ : ∀ x ∈ T, x = ∑ j, α₁ x j * e j := by
    intro x h
    simp only [α₁, dif_pos h]
    rw [← hsum]; simp
  choose α' hα' using fun x j => L.base (α₁ x j) (hα₁ x j).1
  have hu : ∀ a j, L.incl (∑ q, α' (c a q) j * b a q) = ∑ q, algebraMap g.Eb K (α₁ (c a q) j) * L.incl (b a q) := by
    intro a j; simp only [map_sum, map_mul, hα']
  refine ⟨m, e, fun a j => ⟨∑ q, α' (c a q) j * b a q, ?_⟩, he0, he, hind, fun a ha => ?_⟩
  · show L.incl _ ∈ A
    rw [hu]
    exact A.sum_mem fun q _ => A.mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.algebraMap_mem_of_valuation_le_one A (hα₁ _ j).2) (hcb a q).2
  · simp only [hu, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => rw [hrep a]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq : c a q ∈ T := Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩
    conv_lhs => rw [hα₂ _ hq, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring

end EtaleDescent

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
