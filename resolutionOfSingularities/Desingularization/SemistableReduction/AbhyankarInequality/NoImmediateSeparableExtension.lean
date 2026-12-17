import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.PDepth
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.ImmediateExtensions.SeparableClosureTerms

theorem noImmediateSeparableExt_of_noImmediateArtinSchreierExt {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [hpf : Fact p.Prime] [CharP k p] (hw : IsTrivialOnBase k Ω w)
    (hHIso : HenselizationIsConjugateIsometric k Ω w) (hIsoUp : ConjugateIsometricHenselianAndGoesUp k Ω w) (hTermApprox : BestApproxInTermSpan k Ω w)
    (hNoImmediateArtinSchreier : NoImmediateArtinSchreierExt k Ω w p) (hPGrp : LocalMonomialization.ArtinSchreierSubextensionExists k Ω w p) : NoImmediateSeparableExt k Ω w := by
  intro κ₀ F L r x hx hκ₀ hF hFL hLead hsep
  classical
  have hFsub : ((κ₀ ⊔ adjoin k (Set.range x) : IntermediateField k Ω) : Set Ω) ⊆ F := by
    rw [hF]; exact HenselizationClosureDistance.self_subset_henselization w _
  have hκF : κ₀ ≤ F := fun a ha => hFsub (le_sup_left (b := adjoin k (Set.range x)) ha)
  have hxF : ∀ i, x i ∈ F := fun i =>
    hFsub (le_sup_right (a := κ₀) (subset_adjoin k (Set.range x) ⟨i, rfl⟩))
  have hT₀F : monomialTerms κ₀ x ⊆ F := by
    rintro t ⟨c, hc, -, a, rfl⟩; exact mul_mem (hκF hc) (prod_mem fun i _ => zpow_mem (hxF i) _)
  have hint : ∀ t ∈ primeToPRootTerms κ₀ p x, IsIntegral F t := fun t ht => isIntegral_of_mem_primeToPRootTerms hκF hxF ht
  have hIsoF : IsConjugateIsometric w F := hHIso _ F hF
  let E : IntermediateField k Ω := HenselizationClosureDistance.henselization w (adjoin k (primeToPRootTerms κ₀ p x))
  have hE : (E : Set Ω) = Desingularization.henselization w (adjoin k (primeToPRootTerms κ₀ p x)) := rfl
  have hESubSupAdjoin : (E : Set Ω) ⊆ ((F ⊔ adjoin k (primeToPRootTerms κ₀ p x) : IntermediateField k Ω) : Set Ω) :=
    henselization_subset_sup_adjoin hIsoF hIsoUp hint
  have hRootsSubE : primeToPRootTerms κ₀ p x ⊆ E := fun t ht =>
    HenselizationClosureDistance.self_subset_henselization w (adjoin k (primeToPRootTerms κ₀ p x)) (subset_adjoin k _ ht)
  have hkE : separableClosureField κ₀ ≤ E := by
    intro c hc
    by_cases hc0 : c = 0
    · rw [hc0]; exact zero_mem _
    · exact hRootsSubE (mem_primeToPRootTerms_of_mem_separableClosureField hpf.out.ne_one hc hc0)
  have hSupLeAdjoinRootTerms : κ₀ ⊔ adjoin k (Set.range x) ≤ adjoin k (primeToPRootTerms κ₀ p x) := by
    refine sup_le (fun c hc => ?_) (adjoin_le_iff.2 ?_)
    · by_cases hc0 : c = 0
      · rw [hc0]; exact zero_mem _
      · exact subset_adjoin k _ (mem_primeToPRootTerms_of_mem_separableClosureField hpf.out.ne_one (le_separableClosureField κ₀ hc) hc0)
    · rintro _ ⟨i, rfl⟩; exact subset_adjoin k _ (apply_mem_primeToPRootTerms hpf.out.ne_one i)
  have hFE : F ≤ E := by
    intro a ha
    have ha' : a ∈ (F : Set Ω) := ha
    rw [hF] at ha'
    exact HenselizationClosureDistance.henselization_subset_henselization w (adjoin k (primeToPRootTerms κ₀ p x))
      (fun b hb => HenselizationClosureDistance.self_subset_henselization w _ (hSupLeAdjoinRootTerms hb)) ha'
  have hIsoE : IsConjugateIsometric w E := hHIso _ E hE
  have hLA : L ⊔ E ≤ L ⊔ adjoin k (primeToPRootTerms κ₀ p x) :=
    sup_le le_sup_left fun a ha =>
      (sup_le (hFL.trans le_sup_left) le_sup_right :
        F ⊔ adjoin k (primeToPRootTerms κ₀ p x) ≤ L ⊔ adjoin k (primeToPRootTerms κ₀ p x)) (hESubSupAdjoin ha)
  have hLeadL' : HasLeadingTerms w (primeToPRootTerms κ₀ p x) (L ⊔ E) := fun a ha ha0 =>
    exists_mem_primeToPRootTerms_valuation_sub_lt hκ₀ hx hFL hT₀F hLead hTermApprox hint a (hLA ha) ha0
  have hLeadE : ∀ a ∈ E, a ≠ 0 → ∃ t ∈ primeToPRootTerms κ₀ p x, w (a - t) < w a := fun a ha =>
    hLeadL' a (le_sup_right (a := L) ha)
  by_contra hne
  obtain ⟨a, haL, haF⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hFL (Ne.symm hne))
  have haE : a ∉ E := fun h =>
    haF (mem_of_mem_sup_adjoin_primeToPRootTerms hκ₀ hx hFL hT₀F hLead hTermApprox hint haL (hESubSupAdjoin h))
  have hEne : E ≠ L ⊔ E := fun h => haE (by rw [h]; exact le_sup_left (b := E) haL)
  have hsepL' : ∀ b ∈ L ⊔ E, IsSeparable E b := by
    have hle : L ⊔ E ≤ (separableClosure E Ω).restrictScalars k :=
      sup_le (fun b hb => (mem_separableClosure_iff).2 (TypeFourPoint.isSeparable_mono hFE (hsep b hb)))
        (fun b hb => (mem_separableClosure_iff).2 (HenselizationClosureDistance.isSeparable_of_mem E hb))
    exact fun b hb => (mem_separableClosure_iff).1 (hle hb)
  have hnat : ∀ n : ℕ, w (n : Ω) ≤ 1 := by
    intro n
    have e : (n : Ω) = algebraMap k Ω (n : k) := by simp
    by_cases h : (n : k) = 0
    · rw [e, h, map_zero, map_zero]; exact zero_le
    · rw [e, hw _ h]
  obtain ⟨y, hyL', hyE, hyAS⟩ := hPGrp E (L ⊔ E) hIsoE le_sup_right hsepL' hEne
    (exists_valuation_pow_eq_of_not_dvd hLeadE hRootsSubE) (exists_mem_near_simple_root_of_leading_terms hκ₀ hx hLeadE hkE hnat)
  exact hyE (hNoImmediateArtinSchreier (separableClosureField κ₀) E (L ⊔ E) (primeToPRootTerms κ₀ p x) (pDepth w κ₀ p x) (isTermSystem_primeToPRootTerms hκ₀ hx) hE
    (fun c hc => exists_pow_sub_self_eq_of_mem_separableClosureField c hc) (fun t ht h1 => pDepth_lt_pDepth_pow hκ₀ hx ht h1) le_sup_right hLeadL' y hyL' hyAS)

end Desingularization.SemistableReduction.ImmediateExtensions
