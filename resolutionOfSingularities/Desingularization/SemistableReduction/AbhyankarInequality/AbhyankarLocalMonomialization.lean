import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.LeadingTerms
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions
open Desingularization.SemistableReduction.LocalMonomialization

theorem localMonomializationMonomialValuation_of_isTrivialOnBase {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : IsTrivialOnBase k Ω w) (hLocalUniformizationTrivial : Charts.LocalUniformizationOfTrivial k Ω w)
    (hGaussExt : LocalMonomialization.LocalMonomializationGaussExtension k Ω w) : LocalMonomializationMonomialValuation k Ω w :=
  fun κ₀ r x hx hκ hfin => (AbhyankarMonomialValue.essFiniteType_hasLocalMonomialization_sup_adjoin hLocalUniformizationTrivial hGaussExt κ₀ hκ hfin r x hx).2.1

theorem abhyankarLocalMonomialization_of_isTrivialOnBase {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p] (hw : IsTrivialOnBase k Ω w)
    (hHBasic : HenselizationIsImmediateIdempotent k Ω w) (hCorankZeroCoeffFieldBasis : CorankZeroCoeffFieldValueBasis k Ω w) (hNoImmediateSeparable : NoImmediateSeparableExt k Ω w) (hNoImmediatePurelyInseparable : NoImmediatePurelyInseparableExt k Ω w p)
    (hLocalUniformizationTrivial : Charts.LocalUniformizationOfTrivial k Ω w) (hGaussExt : LocalMonomialization.LocalMonomializationGaussExtension k Ω w) (hLocalUniformizationOfHenselization : Charts.LocalUniformizationOfHenselizationEq k Ω w) :
    LocalMonomialization.AbhyankarLocalMonomialization k Ω w := by
  intro K hK hc
  obtain ⟨r, s, x, W, θ, hxK, hVI, hWK, hθ, -, hκ, hLead, hInt⟩ := hCorankZeroCoeffFieldBasis K hK hc
  set κ₀ : IntermediateField k Ω := adjoin k (insert θ (Set.range W)) with hκ₀
  have hκfin : Algebra.EssFiniteType k κ₀ := by
    rw [IntermediateField.essFiniteType_iff]
    classical
    exact ⟨insert θ (Finset.univ.image W), by simp [κ₀]⟩
  have hK₀MonomialValuation := localMonomializationMonomialValuation_of_isTrivialOnBase hw hLocalUniformizationTrivial hGaussExt κ₀ r x hVI hκ hκfin
  have hK0fin := (AbhyankarMonomialValue.essFiniteType_hasLocalMonomialization_sup_adjoin hLocalUniformizationTrivial hGaussExt κ₀ hκ hκfin r x hVI).1
  set K₀ : IntermediateField k Ω := κ₀ ⊔ adjoin k (Set.range x) with hK₀
  refine hLocalUniformizationOfHenselization K₀ K hK0fin hK.1 ?_ hK₀MonomialValuation
  obtain ⟨⟨L, hL⟩, hKL, hmonoK, hEK⟩ := hHBasic K
  obtain ⟨⟨F, hF⟩, hK0F, -, -⟩ := hHBasic K₀
  have hK0L' : K₀ ≤ L := by
    apply sup_le
    · rw [adjoin_le_iff]
      rintro y (rfl | ⟨l, rfl⟩)
      · show y ∈ (L : Set Ω); rw [hL]; exact hθ
      · show W l ∈ (L : Set Ω); rw [hL]; exact hKL (hWK l)
    · rw [adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      show x i ∈ (L : Set Ω); rw [hL]; exact hKL (hxK i)
  have hK0L : (K₀ : Set Ω) ⊆ Desingularization.henselization w K := by
    intro y hy; rw [← hL]; exact hK0L' hy
  have hFL : F ≤ L := by
    intro y hy
    have : y ∈ (F : Set Ω) := hy
    rw [hF] at this
    show y ∈ (L : Set Ω); rw [hL]; exact hmonoK K₀ hK0L this
  have hLeadL : HasLeadingTerms w (monomialTerms κ₀ x) L := AbhyankarMonomialValue.hasLeadingTerms_of_isImmediate hLead (hEK L hL).1
  set Ls : IntermediateField k Ω := (separableClosure F Ω).restrictScalars k ⊓ L with hLs
  have hFLs : F ≤ Ls := by
    refine le_inf (fun y hy => ?_) hFL
    rw [mem_restrictScalars k, mem_separableClosure_iff]
    exact isSeparable_algebraMap (F := F) (K := Ω) ⟨y, hy⟩
  have hLsF : Ls = F := hNoImmediateSeparable κ₀ F Ls r x hVI hκ hF hFLs
    (fun a ha h0 => hLeadL a (inf_le_right (a := (separableClosure F Ω).restrictScalars k) ha) h0)
    (fun a ha => mem_separableClosure_iff.1
      ((mem_restrictScalars k).1 (inf_le_left (b := L) ha)))
  have hins := hNoImmediatePurelyInseparable κ₀ F L r x hVI hκ hF hFL hLeadL
  have hA0 : adjoin k (Set.range x ∪ Set.range W) ≤ F := by
    intro y hy
    have h1 : adjoin k (Set.range x ∪ Set.range W) ≤ K₀ := by
      rw [adjoin_le_iff]
      rintro z (⟨i, rfl⟩ | ⟨l, rfl⟩)
      · exact (le_sup_right : adjoin k (Set.range x) ≤ K₀) (subset_adjoin k _ ⟨i, rfl⟩)
      · exact (le_sup_left : κ₀ ≤ K₀) (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨l, rfl⟩))
    have : y ∈ (F : Set Ω) := by rw [hF]; exact hK0F (h1 hy)
    exact this
  have hLF : L ≤ F := by
    intro a ha
    have ha' : a ∈ Desingularization.henselization w K := by rw [← hL]; exact ha
    have hint : IsIntegral F a :=
      AbhyankarMonomialValue.isIntegral_of_isIntegral_tower K F _ hA0 hInt a ha'.1.isIntegral
    obtain ⟨n, hn⟩ := AbhyankarMonomialValue.exists_isSeparable_pow_pow p F a hint
    have hmem : a ^ p ^ n ∈ Ls := by
      refine ⟨?_, pow_mem ha _⟩
      rw [SetLike.mem_coe, mem_restrictScalars, mem_separableClosure_iff]
      exact hn
    rw [hLsF] at hmem
    exact AbhyankarMonomialValue.mem_of_pow_pow_mem p F L hins n a ha hmem
  rw [← hF, ← hL, le_antisymm hFL hLF]

end Desingularization.SemistableReduction.ImmediateExtensions
