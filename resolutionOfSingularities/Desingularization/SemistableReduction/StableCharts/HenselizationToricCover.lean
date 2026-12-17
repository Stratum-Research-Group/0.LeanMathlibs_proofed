import Desingularization.SemistableReduction.StableCharts.StableToricRefinementBallBound
import Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationProperties
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.LocalMonomialization.IntegerSubalgebra Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement
namespace HenselizationToricCover

def HenselizationAdjoinCoveredByToricRefinements (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (N : ℕ) (a : Fin N → Ω), C.c = 0 → IsGaussTuple w K.val a 1 →
    ∀ f ∈ Desingularization.henselization w (K ⊔ adjoin k (Set.range a)), w f ≤ 1 →
      ∃ C' : MonomialChart w K, IsToricRefinement C C' ∧ f ∈ localHenselization w (C'.R ⊔ Algebra.adjoin k (Set.range a))

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem mem_henselization_self {F : IntermediateField k Ω} {f : Ω} (hf : f ∈ F) : f ∈ Desingularization.henselization w F :=
  ⟨isSeparable_algebraMap (F := F) (⟨f, hf⟩ : F), fun ε hε => ⟨f, hf, by simpa using hε⟩⟩

theorem exists_common_isToricRefinement (hT : ExistsToricRefinement k Ω w) (C : MonomialChart w K) {ι : Type*} [Fintype ι] (Cs : ι → MonomialChart w K)
    (h : ∀ i, IsToricRefinement C (Cs i)) : ∃ C' : MonomialChart w K, IsToricRefinement C C' ∧ ∀ i, (Cs i).R ≤ C'.R := by
  classical
  let Ψ : Finset Ω := Finset.univ.biUnion fun i => Finset.univ.image (Cs i).x
  have hΨ : ∀ ψ ∈ Ψ, C.IsMonomial ψ := by
    intro ψ hψ
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hψ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨b, hb⟩ := (h i).2.1 j
    rw [hb]
    exact C.isMonomial_laurentMonomial b
  obtain ⟨C', hLE, hsees, -, hx, hxy, hW, hR⟩ := hT K C Ψ hΨ
  refine ⟨C', ⟨hLE, hx, hxy, hW, hR⟩, fun i => ?_⟩
  rw [(h i).2.2.2.2, ← C'.localizationAtCenterSubalgebra_localRing]
  refine localizationAtCenterSubalgebra_mono (sup_le hLE.localRing_le (Algebra.adjoin_le ?_))
  rintro _ ⟨j, rfl⟩
  have hm : (Cs i).x j ∈ Ψ := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩⟩
  exact (hsees _ hm).2.1 ((Cs i).x_mem j).2.le

end HenselizationToricCover
end Desingularization.SemistableReduction.FormalFlows
