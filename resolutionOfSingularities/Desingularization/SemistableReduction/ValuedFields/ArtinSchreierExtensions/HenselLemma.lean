import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselRootRadius
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselRoot

theorem krasner_approximation {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : trivialValuation k Ω w)
    (hHBasic : HenselizationUniversalProperty k Ω w) (hHIso : HenselizationHasIsomorphicValueGroup k Ω w) (hIsoUp : IsomorphismLifts k Ω w) :
    KrasnerApproximation k Ω w := by
  intro l E c ε hE hsep hε
  classical
  have hIsoE := hHIso l E hE
  have hlE : ∀ x ∈ l, x ∈ E := fun x hx => by
    show x ∈ (E : Set Ω); rw [hE]; exact (hHBasic l).2.1 hx
  have hcint : IsIntegral E c := hsep.isIntegral
  set f := (minpoly E c).map (algebraMap E Ω) with hf
  have hf0 : f ≠ 0 := ((minpoly.monic hcint).map _).ne_zero
  set S := f.roots.toFinset.erase c with hS
  obtain ⟨r, hr0, hrε, hr⟩ := exists_radius S (fun a => w (c - a))
    (fun a ha => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2
      (sub_ne_zero.2 (Finset.ne_of_mem_erase ha).symm))) ε hε
  obtain ⟨f₁, hm, hnd, hcoef, c', hc'0, hcw⟩ := exists_root_close l E hE c hcint r hr0
  have hcoefE : ∀ i, f₁.coeff i ∈ E := fun i => hlE _ (hcoef i)
  have hc'E : IsIntegral E c' := isIntegral_of_monic E f₁ hcoefE hm hc'0
  have hc'l : IsIntegral l c' := isIntegral_of_monic l f₁ hcoef hm hc'0
  have hsupc' : E ⊔ k⟮c'⟯ = restrictScalars k E⟮c'⟯ :=
    (restrictScalars_adjoin_eq_sup (K := E) (S := ({c'} : Set Ω))).symm
  have hsupc : E ⊔ k⟮c⟯ = restrictScalars k E⟮c⟯ :=
    (restrictScalars_adjoin_eq_sup (K := E) (S := ({c} : Set Ω))).symm
  have hIsoL : HasIsomorphicValueGroup w (E ⊔ k⟮c'⟯) := (hIsoUp E hIsoE).2 _ le_sup_left fun a ha => by
    rw [hsupc', mem_restrictScalars] at ha
    have := adjoin.finiteDimensional hc'E
    exact (isIntegral_iff (x := (⟨a, ha⟩ : E⟮c'⟯))).1 (IsIntegral.of_finite E _)
  have hcL : c ∈ E ⊔ k⟮c'⟯ := mem_adjoin_of_dist_lt (w := w) E (E ⊔ k⟮c'⟯) c c' le_sup_left hIsoL hsep
    ((le_sup_right : k⟮c'⟯ ≤ E ⊔ k⟮c'⟯) (mem_adjoin_simple_self k c')) (fun a' ha' hne => by
      have hmem : a' ∈ S := Finset.mem_erase.2 ⟨hne, Multiset.mem_toFinset.2
        ((mem_roots hf0).2 (by rw [IsRoot, hf, eval_map, ← aeval_def]; exact ha'))⟩
      exact hcw.trans_le (hr a' hmem))
  rw [hsupc', mem_restrictScalars] at hcL
  have hAB : E⟮c⟯ ≤ E⟮c'⟯ := adjoin_simple_le_iff.2 hcL
  have hME : (minpoly E c').map (algebraMap E Ω) ∣ f₁ := minpoly_dvd E f₁ hcoefE hc'0
  have hdeg' : (minpoly E c').natDegree ≤ (minpoly E c).natDegree := by
    rw [← hnd, ← natDegree_map (f := algebraMap E Ω)]; exact natDegree_le_of_dvd hME hm.ne_zero
  have := adjoin.finiteDimensional hc'E
  have heq : E⟮c⟯ = E⟮c'⟯ :=
    eq_of_le_of_finrank_le hAB (by rw [adjoin.finrank hc'E, adjoin.finrank hcint]; exact hdeg')
  have hn' : (minpoly E c').natDegree = (minpoly E c).natDegree := by
    rw [← adjoin.finrank hc'E, ← adjoin.finrank hcint, heq]
  have hc'A : c' ∈ E⟮c⟯ := heq ▸ mem_adjoin_simple_self E c'
  have hsepc' : IsSeparable E c' := by
    have := (isSeparable_adjoin_simple_iff_isSeparable E Ω (x := c)).2 hsep
    have := Algebra.IsSeparable.isSeparable E (⟨c', hc'A⟩ : E⟮c⟯)
    rwa [IsSeparable, IntermediateField.minpoly_eq] at this
  set Mℓ := (minpoly l c').map (algebraMap l Ω) with hMℓdef
  set ME := (minpoly E c').map (algebraMap E Ω) with hMEdef
  have hMEm : ME.Monic := (minpoly.monic hc'E).map _
  have hMℓm : Mℓ.Monic := (minpoly.monic hc'l).map _
  have hMℓ : Mℓ ∣ f₁ := minpoly_dvd l f₁ hcoef hc'0
  have hMEℓ : ME ∣ Mℓ := minpoly_dvd E Mℓ
    (fun i => by rw [hMℓdef, coeff_map]; exact hlE _ (SetLike.coe_mem _))
    (by rw [hMℓdef, eval_map, ← aeval_def, minpoly.aeval])
  have hMEn : ME.natDegree = (minpoly E c).natDegree := by rw [hMEdef, natDegree_map, hn']
  have hMeq : Mℓ = ME := eq_of_monic_of_dvd_of_natDegree_le hMEm hMℓm hMEℓ
    (by rw [hMEn, ← hnd]; exact natDegree_le_of_dvd hMℓ hm.ne_zero)
  refine ⟨c', by rw [Valuation.map_sub_swap]; exact hcw.trans_le hrε, ?_,
    by rw [hsupc', hsupc, heq], hMeq⟩
  have : Mℓ.Separable := hMeq ▸ (show (minpoly E c').Separable from hsepc').map
  exact (separable_map _).1 this

theorem krasner_lemma {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : trivialValuation k Ω w) : KrasnerLemma k Ω w :=
  mem_adjoin_of_dist_lt

theorem hensel_lemma {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : trivialValuation k Ω w)
    (hHBasic : HenselizationUniversalProperty k Ω w) (hNP : NewtonPolygon Ω w) (hHIso : HenselizationHasIsomorphicValueGroup k Ω w) : HenselLemma k Ω w :=
  ⟨fun F G θ₀ hG hθ₀ hw0 hlt => exists_root_mem_henselization_of_lt_derivative_sq hHBasic hNP hHIso F G θ₀ hG hθ₀ hw0 hlt,
    fun G θ θ' hG hθ h0 h0' hlt => hensel_root_unique G θ θ' hG hθ h0 h0' hlt⟩

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
