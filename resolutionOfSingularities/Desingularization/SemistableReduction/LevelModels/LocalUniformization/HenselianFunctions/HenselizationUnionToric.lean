import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricRefinementOfChartExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.LocalUniformizationReductions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra
namespace HenselizationUnionToric

def HenselizationUnionToric (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (N : ℕ) (a : Fin N → Ω), C.c = 0 → IsGaussTuple w K.val a 1 →
    ∀ f ∈ henselization w (K ⊔ adjoin k (Set.range a)), w f ≤ 1 →
      ∃ C' : ValuationChart w K, IsToricRefinement C C' ∧ f ∈ localHenselization w (C'.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a))

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem mem_henselization_of_mem {F : IntermediateField k Ω} {f : Ω} (hf : f ∈ F) : f ∈ henselization w F :=
  ⟨isSeparable_algebraMap (F := F) (⟨f, hf⟩ : F), fun ε hε => ⟨f, hf, by simpa using hε⟩⟩

theorem exists_isToricRefinement_forall_ring_le (hT : ExistsToricRefinement k Ω w) (C : ValuationChart w K) {ι : Type*} [Fintype ι] (Cs : ι → ValuationChart w K)
    (h : ∀ i, IsToricRefinement C (Cs i)) : ∃ C' : ValuationChart w K, IsToricRefinement C C' ∧ ∀ i, (Cs i).R ≤ C'.R := by
  classical
  let Ψ : Finset Ω := Finset.univ.biUnion fun i => insert (Cs i).x0 (Finset.univ.image (Cs i).x)
  have hmx : ∀ i j, C.IsMonomial ((Cs i).x j) := fun i j => by
    obtain ⟨γ, b, hγ, hb⟩ := (h i).2.1 j
    rw [hb]
    exact (C.isMonomial_algebraMap hγ).mul (C.isMonomial_laurentMonomial b)
  have hmx0 : ∀ i, C.IsMonomial (Cs i).x0 := fun i => by
    have h0 : ∏ j, (Cs i).x j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (Cs i).boundaryCoord_ne_zero j
    have hx0 : (Cs i).x0 = algebraMap k Ω (Cs i).π / ∏ j, (Cs i).x j := by
      rw [eq_div_iff h0]
      exact (Cs i).prod_eq
    rw [hx0]
    exact (C.isMonomial_algebraMap (Cs i).pi_ne).div (ValuationChart.IsMonomial.prod (C := C) _ fun j _ => hmx i j)
  have hΨ : ∀ ψ ∈ Ψ, C.IsMonomial ψ := by
    intro ψ hψ
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hψ
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hmx0 i
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
      exact hmx i j
  obtain ⟨C', hTC', hsees, -⟩ := exists_isToricRefinement_isAdaptedMonomial hT C Ψ hΨ
  refine ⟨C', hTC', fun i => ?_⟩
  rw [(h i).2.2.2.2.1, ← C'.centerSubalgebra_ring]
  refine centerSubalgebra_mono (sup_le hTC'.1.ring_le (Algebra.adjoin_le ?_))
  rintro _ (rfl | ⟨j, rfl⟩)
  · have hm : (Cs i).x0 ∈ Ψ := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    exact (hsees _ hm).2.1 (Cs i).x0_mem.2.le
  · have hm : (Cs i).x j ∈ Ψ := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)⟩
    exact (hsees _ hm).2.1 ((Cs i).x_mem j).2.le

end HenselizationUnionToric
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
