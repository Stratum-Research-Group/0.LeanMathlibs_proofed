import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AbhyankarInequality.PDepth
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.Henselization.PrimeToPRoots

theorem monomialHenselizationNoImmediateSeparable_of_isTrivialOn {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [hpf : Fact p.Prime] [CharP k p] (hw : IsTrivialOn k Ω w)
    (hHIso : HenselizationHasIsometricConjugates k Ω w) (hIsoUp : IsometricConjugatesHenselianUp k Ω w) (hTermApprox : TermSpanBestApproximation k Ω w)
    (hNoImmediateArtinSchreier : NoImmediateArtinSchreierExtension k Ω w p) (hPGrp : LocalMonomialization.ContainsArtinSchreierExtension k Ω w p) : MonomialHenselizationNoImmediateSeparable k Ω w := by
  intro κ₀ F L r x hx hκ₀ hF hFL hLead hsep
  classical
  have hFsub : ((κ₀ ⊔ adjoin k (Set.range x) : IntermediateField k Ω) : Set Ω) ⊆ F := by
    rw [hF]; exact HenselizationField.self_subset_henselization w _
  have hκF : κ₀ ≤ F := fun a ha => hFsub (le_sup_left (b := adjoin k (Set.range x)) ha)
  have hxF : ∀ i, x i ∈ F := fun i =>
    hFsub (le_sup_right (a := κ₀) (subset_adjoin k (Set.range x) ⟨i, rfl⟩))
  have hT₀F : monomialTerms κ₀ x ⊆ F := by
    rintro t ⟨c, hc, -, a, rfl⟩; exact mul_mem (hκF hc) (prod_mem fun i _ => zpow_mem (hxF i) _)
  have hint : ∀ t ∈ primeToPRootsOfTerms κ₀ p x, IsIntegral F t := fun t ht => isIntegral_of_mem_primeToPRootsOfTerms hκF hxF ht
  have hIsoF : HasIsometricConjugates w F := hHIso _ F hF
  let E : IntermediateField k Ω := HenselizationField.henselizationField w (adjoin k (primeToPRootsOfTerms κ₀ p x))
  have hE : (E : Set Ω) = Desingularization.henselization w (adjoin k (primeToPRootsOfTerms κ₀ p x)) := rfl
  have hESubSupAdjoin : (E : Set Ω) ⊆ ((F ⊔ adjoin k (primeToPRootsOfTerms κ₀ p x) : IntermediateField k Ω) : Set Ω) :=
    henselization_subset_sup_adjoin hIsoF hIsoUp hint
  have hRootsSubE : primeToPRootsOfTerms κ₀ p x ⊆ E := fun t ht =>
    HenselizationField.self_subset_henselization w (adjoin k (primeToPRootsOfTerms κ₀ p x)) (subset_adjoin k _ ht)
  have hkE : separableClosureRestrictScalars κ₀ ≤ E := by
    intro c hc
    by_cases hc0 : c = 0
    · rw [hc0]; exact zero_mem _
    · exact hRootsSubE (mem_primeToPRootsOfTerms_of_mem_separableClosure hpf.out.ne_one hc hc0)
  have hSupLeAdjoinRootTerms : κ₀ ⊔ adjoin k (Set.range x) ≤ adjoin k (primeToPRootsOfTerms κ₀ p x) := by
    refine sup_le (fun c hc => ?_) (adjoin_le_iff.2 ?_)
    · by_cases hc0 : c = 0
      · rw [hc0]; exact zero_mem _
      · exact subset_adjoin k _ (mem_primeToPRootsOfTerms_of_mem_separableClosure hpf.out.ne_one (le_separableClosureRestrictScalars κ₀ hc) hc0)
    · rintro _ ⟨i, rfl⟩; exact subset_adjoin k _ (apply_mem_primeToPRootsOfTerms hpf.out.ne_one i)
  have hFE : F ≤ E := by
    intro a ha
    have ha' : a ∈ (F : Set Ω) := ha
    rw [hF] at ha'
    exact HenselizationField.henselization_subset_of_subset w (adjoin k (primeToPRootsOfTerms κ₀ p x))
      (fun b hb => HenselizationField.self_subset_henselization w _ (hSupLeAdjoinRootTerms hb)) ha'
  have hIsoE : HasIsometricConjugates w E := hHIso _ E hE
  have hLA : L ⊔ E ≤ L ⊔ adjoin k (primeToPRootsOfTerms κ₀ p x) :=
    sup_le le_sup_left fun a ha =>
      (sup_le (hFL.trans le_sup_left) le_sup_right :
        F ⊔ adjoin k (primeToPRootsOfTerms κ₀ p x) ≤ L ⊔ adjoin k (primeToPRootsOfTerms κ₀ p x)) (hESubSupAdjoin ha)
  have hLeadL' : HasLeadingTerms w (primeToPRootsOfTerms κ₀ p x) (L ⊔ E) := fun a ha ha0 =>
    exists_valuation_sub_lt_of_mem_sup_adjoin hκ₀ hx hFL hT₀F hLead hTermApprox hint a (hLA ha) ha0
  have hLeadE : ∀ a ∈ E, a ≠ 0 → ∃ t ∈ primeToPRootsOfTerms κ₀ p x, w (a - t) < w a := fun a ha =>
    hLeadL' a (le_sup_right (a := L) ha)
  by_contra hne
  obtain ⟨a, haL, haF⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hFL (Ne.symm hne))
  have haE : a ∉ E := fun h =>
    haF (mem_of_mem_sup_adjoin hκ₀ hx hFL hT₀F hLead hTermApprox hint haL (hESubSupAdjoin h))
  have hEne : E ≠ L ⊔ E := fun h => haE (by rw [h]; exact le_sup_left (b := E) haL)
  have hsepL' : ∀ b ∈ L ⊔ E, IsSeparable E b := by
    have hle : L ⊔ E ≤ (separableClosure E Ω).restrictScalars k :=
      sup_le (fun b hb => (mem_separableClosure_iff).2 (SeparableClosureField.isSeparable_of_le hFE (hsep b hb)))
        (fun b hb => (mem_separableClosure_iff).2 (HenselizationField.isSeparable_of_mem E hb))
    exact fun b hb => (mem_separableClosure_iff).1 (hle hb)
  have hnat : ∀ n : ℕ, w (n : Ω) ≤ 1 := by
    intro n
    have e : (n : Ω) = algebraMap k Ω (n : k) := by simp
    by_cases h : (n : k) = 0
    · rw [e, h, map_zero, map_zero]; exact zero_le
    · rw [e, hw _ h]
  obtain ⟨y, hyL', hyE, hyAS⟩ := hPGrp E (L ⊔ E) hIsoE le_sup_right hsepL' hEne
    (exists_valuation_pow_eq_of_not_dvd hLeadE hRootsSubE) (exists_near_of_simple_root_of_leading_terms hκ₀ hx hLeadE hkE hnat)
  exact hyE (hNoImmediateArtinSchreier (separableClosureRestrictScalars κ₀) E (L ⊔ E) (primeToPRootsOfTerms κ₀ p x) (pDepth w κ₀ p x) (isTermSystem_primeToPRootsOfTerms hκ₀ hx) hE
    (fun c hc => exists_pow_sub_eq_of_mem_separableClosureRestrictScalars c hc) (fun t ht h1 => pDepth_lt_pDepth_pow hκ₀ hx ht h1) le_sup_right hLeadL' y hyL' hyAS)

end Desingularization.LogResolution.Henselization
