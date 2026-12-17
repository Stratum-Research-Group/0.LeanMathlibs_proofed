import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.InductiveReduction
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.ModelExistenceReductions
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BinomialValuationBounds.Basic
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GlobalSemistableModel.Gluing
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion Desingularization.SemistableReduction.RegularModels.ChartExpansion.AffineChartGluing Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} {ϑ : ℝ≥0}

theorem semistableModel_extend_of_cover [hp : Fact p.Prime] (hDomainCondition : DomainCondition k Ω w) (hExistsRegularModel : Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps.ExistsRegularModel k Ω w p ϑ) (h34 : ExistsSmoothModel k Ω w p ϑ)
    (hH : ExistsModelOverHenselization k Ω w p ϑ) (hC : IsConstantReducible k Ω w p ϑ) (hD : DescendsAlongFiniteExtension k Ω w) (hP : DecreasesInvariant k Ω w)
    {l : IntermediateField k Ω} {U : Ω} {ψ : Finset (Polynomial Ω)} (hE : LocalUniformizationType k Ω w l) (hst : Desingularization.SemistableReduction.RegularModels.ChartExpansion.StandardForm w l U)
    (hψ : LeadingTermNeZero ψ) (hcf : CoefficientFamily l ψ)
    (ih1 : ∀ (l' : IntermediateField k Ω) (U' : Ω) (ψ' : Finset (Polynomial Ω)),
      Algebra.trdeg k l' = Algebra.trdeg k l → Desingularization.SemistableReduction.RegularModels.ChartExpansion.StandardForm w l' U' → LeadingTermNeZero ψ' → CoefficientFamily l' ψ' →
      rank w l' U' ψ' < rank w l U ψ → OutsideLocus w l' U' ψ')
    (ih2 : ∀ (l' : IntermediateField k Ω) (U' : Ω) (ψ' : Finset (Polynomial Ω)),
      Algebra.trdeg k l' = Algebra.trdeg k l → Desingularization.SemistableReduction.RegularModels.ChartExpansion.StandardForm w l' U' → LeadingTermNeZero ψ' → CoefficientFamily l' ψ' →
      rank w l' U' ψ' = rank w l U ψ → separableDegree w l' (productOfFactors ψ') < separableDegree w l (productOfFactors ψ) → OutsideLocus w l' U' ψ') :
    OutsideLocus w l U ψ := by
  classical
  have hE' : LocalUniformizationAbove w l := hE l hst.1 rfl
  obtain ⟨hU1, hρU, hρeq⟩ := dist_le_one hst
  have hρ1 : dist w U l ≤ 1 := hρU.trans hU1
  have h2p : 2 ≤ p := hp.out.two_le
  by_cases h0 : rank w l U ψ = 0
  · have hpot : listPotential w l U ψ = 0 := by unfold rank at h0; omega
    have hne : w U ≠ 1 := by intro h; unfold rank at h0; rw [if_pos h] at h0; omega
    have hlt : w U < 1 := lt_of_le_of_ne hU1 hne
    exact (hH l U ψ).1 hlt (hDomainCondition l U ψ hE' hst hψ hcf hlt hpot)
  obtain ⟨τ, hτi, hτ⟩ : ∃ τ, IsIntegral l τ ∧ w (U - τ) ≤ dist w U l := by
    by_cases hp0 : listPotential w l U ψ = 0
    · have h1 : w U = 1 := by
        by_contra hne; unfold rank at h0; rw [if_neg hne] at h0; omega
      exact ⟨0, isIntegral_zero, by rw [sub_zero, h1, hρeq h1]⟩
    · unfold listPotential potential at hp0
      obtain ⟨τ, hτ⟩ := Multiset.card_pos_iff_exists_mem.1 (Nat.pos_of_ne_zero hp0)
      rw [Multiset.mem_filter] at hτ
      refine ⟨τ, isIntegral_of_root (coeffVal_prodList hcf) (prodList_ne_zero hψ) ((mem_roots (prodList_ne_zero hψ)).1 hτ.1),
        le_dist U fun c hc => (hτ.2 c hc).le⟩
  obtain ⟨τ', hτ'i, hτ'⟩ := (hP l U hst).1 τ hτi hτ
  obtain ⟨j, c, a, f, hfc, hfar, hcl, hc0, hcρ, hconv, had, hhf⟩ := hC l U τ' hst.1 hst.2.1 hτ'i hτ'
  have hcw : w c ≤ 1 := by
    rcases hconv with rfl | ⟨h, -⟩
    · simp
    · rw [h]; exact hU1
  have hf0 : f ≠ 0 := by rintro rfl; exact hfar.2.1 (by simp)
  have hai : IsIntegral l a := isIntegral_of_root hfc hf0 hfar.1
  obtain ⟨htr', hvff', hdist', hsta', hpots⟩ := (hP l U hst).2 a hai
  have hal' : a ∈ l ⊔ k⟮a⟯ := had.1
  have hE2 : LocalUniformizationType k Ω w (l ⊔ k⟮a⟯) := residually_transcendental_of_trdeg hE htr'
  have hE2' : LocalUniformizationAbove w (l ⊔ k⟮a⟯) := hE2 _ hvff' rfl
  have hcf' : CoefficientFamily (l ⊔ k⟮a⟯) ψ := coeffValList_mono le_sup_left hcf
  have hor : w U < 1 ∨ (w U = 1 ∧ dist w U l = 1 ∧ c = 0) := by
    rcases lt_or_eq_of_le hU1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hρeq h, hcρ ((hρeq h).trans h.symm)⟩
  obtain ⟨hpotle, hpoteq, hsd⟩ := hpots ψ hψ hcf
  have fin : OutsideAffineLocus w (l ⊔ k⟮a⟯) U ψ ((U - c) ^ p ^ j - a) (dist w U l ^ p ^ j) → OutsideLocus w l U ψ := fun hA =>
    hD l U c a (p ^ j) (dist w U l ^ p ^ j) f ψ hE' hst hcf hfc hcl hcw (pow_le_one₀ zero_le hρ1) hfar had.2.2.2.1
      ((hH _ U ψ).2.1 c a j _ hρ1 had hor hA)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · obtain rfl : c = 0 := hc0 rfl
    have hlt : w (U - a) < dist w U l := by simpa using had.2.2.2.1
    have hUa1 : w (U - a) < 1 := hlt.trans_le hρ1
    have hst2 := hsta' hUa1
    have hcf2 : CoefficientFamily (l ⊔ k⟮a⟯) (taylorCoefficients a ψ) := coefficientFamily_taylorCoefficients hcf' hal'
    have hψ2 : LeadingTermNeZero (taylorCoefficients a ψ) := leadingTermNeZero_taylorCoefficients hψ
    have hr2 : rank w (l ⊔ k⟮a⟯) (U - a) (taylorCoefficients a ψ) = 2 * listPotential w (l ⊔ k⟮a⟯) U ψ := by
      simp [rank, hUa1.ne, hpoteq]
    have hout : OutsideLocus w (l ⊔ k⟮a⟯) (U - a) (taylorCoefficients a ψ) := by
      rcases lt_or_eq_of_le (show rank w _ (U - a) (taylorCoefficients a ψ) ≤ rank w l U ψ by
          rw [hr2]; unfold rank; omega) with h | h
      · exact ih1 _ _ _ htr' hst2 hψ2 hcf2 h
      · refine ih2 _ _ _ htr' hst2 hψ2 hcf2 h (hsd hlt hhf ?_)
        rw [hr2] at h
        unfold rank at h h0
        have hU : w U ≠ 1 := by intro h1; rw [if_pos h1] at h; omega
        rw [if_neg hU] at h h0; omega
    have h0' : OutsideLocusAtZero w (l ⊔ k⟮a⟯) (U - a) (taylorCoefficients a ψ) := fun K hK A hA Ψ hΨ =>
      (hout 0 ⟨fun i => by simp, by simp⟩ K hK A hA Ψ hΨ).imp fun _ h => ⟨h.1, trivial⟩
    apply fin
    have := (hH _ U ψ).2.2 a _ hal' hlt hρU hU1 h0'
    simpa using this
  · have hle : dist w U l ≤ dist w U (l ⊔ k⟮a⟯) :=
      le_dist U fun b hb => by
        have h1 := had.2.2.2.2 0 hj c (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness.bound_mono w hp.out (Nat.zero_le j) (dist_le U hcl) (had.2.2.1 hj))
          (b - c) (sub_mem hb had.2.1)
        have e : (U - c) ^ p ^ 0 - (b - c) = U - b := by rw [pow_zero, pow_one]; ring
        rw [e] at h1
        simpa using h1
    obtain ⟨hstl', hdeq⟩ := hdist' hle
    have had' : affineData w p ϑ (l ⊔ k⟮a⟯) U c a j (dist w U (l ⊔ k⟮a⟯)) := by rw [hdeq]; exact had
    apply fin
    rw [← hdeq]
    by_cases hcase : ∃ c ∈ l ⊔ k⟮a⟯, ∀ b ∈ l ⊔ k⟮a⟯, w b ≠ w (U - c)
    · have hU : w U < 1 := by
        rcases hor with h | ⟨h, -⟩
        · exact h
        obtain ⟨c, hc, hb⟩ := hcase
        obtain ⟨b, hb', hbe⟩ := norms_of_eq_one hstl' h c hc
        exact absurd hbe (hb b hb')
      refine hExistsRegularModel _ U c a j ψ hE2' hstl' hψ hcf' hj had' hconv hcase ?_
      intro l'' U' ψ' htr'' hst'' hψ'' hcf'' hQ
      refine ih1 l'' U' ψ' (htr''.trans htr') hst'' hψ'' hcf'' ?_
      have hm : 2 * listPotential w l'' U' ψ' ≤ p * listPotential w l'' U' ψ' := Nat.mul_le_mul_right _ h2p
      have hi : (if w U' = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      unfold rank at h0 ⊢
      rw [if_neg hU.ne] at h0 ⊢
      omega
    · push Not at hcase
      refine h34 _ U c a j ψ hE2' hstl' hψ hcf' hj had' hconv hcase ?_
      intro l'' U' ψ' htr'' hst'' hψ'' hcf'' hQ
      refine ih1 l'' U' ψ' (htr''.trans htr') hst'' hψ'' hcf'' ?_
      have hm : 2 * listPotential w l'' U' ψ' ≤ p * listPotential w l'' U' ψ' := Nat.mul_le_mul_right _ h2p
      unfold rank at h0 ⊢
      rw [if_neg hQ.1.ne]
      omega

theorem exists_semistableModel_of_locally [Fact p.Prime] (hDomainCondition : DomainCondition k Ω w) (hExistsRegularModel : Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps.ExistsRegularModel k Ω w p ϑ) (h34 : ExistsSmoothModel k Ω w p ϑ)
    (hH : ExistsModelOverHenselization k Ω w p ϑ) (hC : IsConstantReducible k Ω w p ϑ) (hD : DescendsAlongFiniteExtension k Ω w) (hP : DecreasesInvariant k Ω w) :
    ∀ (n m : ℕ) (l : IntermediateField k Ω) (U : Ω) (ψ : Finset (Polynomial Ω)), LocalUniformizationType k Ω w l → Desingularization.SemistableReduction.RegularModels.ChartExpansion.StandardForm w l U →
      LeadingTermNeZero ψ → CoefficientFamily l ψ → rank w l U ψ = n → separableDegree w l (productOfFactors ψ) = m → OutsideLocus w l U ψ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro l U ψ hE hst hψ hcf hn hm
  subst hn hm
  refine semistableModel_extend_of_cover hDomainCondition hExistsRegularModel h34 hH hC hD hP hE hst hψ hcf ?_ ?_
  · intro l' U' ψ' htr hst' hψ' hcf' hlt
    exact ihn _ hlt _ l' U' ψ' (residually_transcendental_of_trdeg hE htr) hst' hψ' hcf' rfl rfl
  · intro l' U' ψ' htr hst' hψ' hcf' heq hlt
    exact ihm _ hlt l' U' ψ' (residually_transcendental_of_trdeg hE htr) hst' hψ' hcf' heq rfl

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GlobalSemistableModel.Gluing

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GlobalSemistableModel

theorem exists_semistableModel_of_forall_local : ReductionImplications.ReductionSteps.GluesLocalModelsForAll.{u} := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hDomainCondition hExistsRegularModel h34 hH hC hD hP l U ψ hE hst hψ hcf =>
  Gluing.exists_semistableModel_of_locally hDomainCondition hExistsRegularModel h34 hH hC hD hP _ _ l U ψ hE hst hψ hcf rfl rfl

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GlobalSemistableModel
