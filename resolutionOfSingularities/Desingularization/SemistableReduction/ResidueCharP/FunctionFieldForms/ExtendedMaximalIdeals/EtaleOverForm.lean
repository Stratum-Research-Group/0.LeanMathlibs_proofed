import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ValuationExtensionForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegersSplit
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LinearIndependenceOverFieldForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.UniformizerFormFactorization
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LinearlyDisjointEtale
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

namespace EtaleDescent
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem algebraMap_mem_of_valuation_le_one (A : Subalgebra g.vE.integer K) {c : g.Eb} (hc : g.vE c ≤ 1) : algebraMap g.Eb K c ∈ A :=
  A.algebraMap_mem (⟨c, hc⟩ : g.vE.integer)

theorem exists_linearIndep_expansion_of_isChartDefinedOverForm (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hch : IsChartDefinedOverForm L A) (s : Finset A) :
    ∃ (m : ℕ) (e : Fin (m + 1) → g.Eb) (u : A → Fin (m + 1) → L.restrictSubalgebra A), e 0 = 1 ∧ (∀ j, g.vE (e j) ≤ 1) ∧ LinearIndepOverLevelField L.toDiscreteSubfieldOver e ∧
      ∀ a ∈ s, (a : K) = ∑ j, algebraMap g.Eb K (e j) * L.incl (u a j) := by
  classical
  choose N c b hcb hrep using fun a : A => exists_eq_sum_of_mem_baseChangeSubalgebra L (L.restrictSubalgebra A) (a : K) (hch ▸ a.2)
  let T : Finset g.Eb := s.biUnion fun a => Finset.univ.image (c a)
  have hT : ∀ x ∈ T, g.vE x ≤ 1 := by
    intro x hx
    obtain ⟨a, -, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
    exact (hcb a q).1
  obtain ⟨m, e, α, he0, he, hind, hα, hsum⟩ := integersSplitOverLevelIntegers kk g L.toDiscreteSubfieldOver T.card (fun i => (T.equivFin.symm i : g.Eb))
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
  choose α' hα' using fun x j => L.exists_inclusion_eq_algebraMap_of_mem_subfield (α₁ x j) (hα₁ x j).1
  have hu : ∀ a j, L.incl (∑ q, α' (c a q) j * b a q) = ∑ q, algebraMap g.Eb K (α₁ (c a q) j) * L.incl (b a q) := by
    intro a j; simp only [map_sum, map_mul, hα']
  refine ⟨m, e, fun a j => ⟨∑ q, α' (c a q) j * b a q, ?_⟩, he0, he, hind, fun a ha => ?_⟩
  · show L.incl _ ∈ A
    rw [hu]
    exact A.sum_mem fun q _ => A.mul_mem (algebraMap_mem_of_valuation_le_one A (hα₁ _ j).2) (hcb a q).2
  · simp only [hu, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => rw [hrep a]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq : c a q ∈ T := Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩
    conv_lhs => rw [hα₂ _ hq, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring

end EtaleDescent

theorem etaleIffFormEtale : EtaleIffFormEtale.{u} := by
  intro kk _ g K _ _ L A B h h' hA hB
  refine EtaleDescent.ringHom_etale_iff_etale_of_linearlyDisjoint (L.restrictSubalgebraHom A) (Subalgebra.inclusion h').toRingHom (Subalgebra.inclusion h).toRingHom (L.restrictSubalgebraHom B)
    (by ext x; rfl) (Subalgebra.inclusion_injective h') ?_ ?_
  · intro s
    obtain ⟨m, e, u, he0, he, hind, hrep⟩ := EtaleDescent.exists_linearIndep_expansion_of_isChartDefinedOverForm L A hA s
    refine ⟨m, fun j => ⟨algebraMap g.Eb K (e j), EtaleDescent.algebraMap_mem_of_valuation_le_one A (he j)⟩, u, Subtype.ext (by simp [he0]), fun a ha => ?_,
      fun w hw j => ?_⟩
    · apply Subtype.ext
      rw [hrep a ha]
      have : ∀ z : Fin (m + 1) → A, ((∑ j, z j : A) : K) = ∑ j, (z j : K) := fun z => map_sum A.val z _
      rw [this]
      refine Finset.sum_congr rfl fun j _ => ?_
      show _ = L.incl (u a j) * algebraMap g.Eb K (e j)
      rw [mul_comm]
    · have h1 := congrArg B.val hw
      rw [map_sum, map_zero] at h1
      exact Subtype.ext (linearIndepOverFieldFormOfLevelField kk g K L (m + 1) e (fun j => (w j : L.FormField)) hind h1 j)
  · intro b
    obtain ⟨n, c, y, hcy, hrep⟩ := exists_eq_sum_of_mem_baseChangeSubalgebra L (L.restrictSubalgebra B) (b : K) (hB ▸ b.2)
    refine ⟨n, fun i => ⟨algebraMap g.Eb K (c i), EtaleDescent.algebraMap_mem_of_valuation_le_one A (hcy i).1⟩, fun i => ⟨y i, (hcy i).2⟩, Subtype.ext ?_⟩
    rw [hrep]
    have : ∀ z : Fin n → B, ((∑ j, z j : B) : K) = ∑ j, (z j : K) := fun z => map_sum B.val z _
    rw [this]
    rfl

end Desingularization.SemistableReduction.LevelIdeals
