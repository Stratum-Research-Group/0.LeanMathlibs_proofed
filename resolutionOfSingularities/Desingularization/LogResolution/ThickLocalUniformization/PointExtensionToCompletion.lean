import Desingularization.LogResolution.ThickLocalUniformization.ValuationLocalRing
import Desingularization.LogResolution.ThickLocalUniformization.NoetherianRepresentingSubring
import Desingularization.LogResolution.ThickLocalUniformization.HenselFunctionIdentityPrinciple
open IsLocalRing
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.henselValues
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {κ : Subfield Ω} {R : Subring Ω}

noncomputable def extendPointToCompletion (hN : IsNoetherianRing R) (π : R →+* Ω) (hπ : IsAdmissible (normLtOneIdeal R) π) : AdicCompletion (normLtOneIdeal R) R →+* Ω :=
  ExtensionToCompletion.extendToCompletion _ π hπ (IsNoetherian.noetherian _)

theorem isCompletionExtension_extendPointToCompletion (hN : IsNoetherianRing R) (π : R →+* Ω) (hπ : IsAdmissible (normLtOneIdeal R) π) : IsCompletionExtension (normLtOneIdeal R) π (extendPointToCompletion hN π hπ) :=
  ExtensionToCompletion.isCompletionExtension_extendToCompletion _ π hπ _

theorem extendPointToCompletion_algebraMap (hN : IsNoetherianRing R) (π : R →+* Ω) (hπ : IsAdmissible (normLtOneIdeal R) π) (r : R) :
    extendPointToCompletion hN π hπ (algebraMap R _ r) = π r := RingHom.congr_fun (isCompletionExtension_extendPointToCompletion hN π hπ).1 r

theorem completionImage_eq_range (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (hN : IsNoetherianRing R) :
    completionImage R = ((extendPointToCompletion hN R.subtype (isAdmissible_normLtOneIdeal_subtype hR)).range : Set Ω) := by
  ext x
  exact ⟨fun ⟨π', h1, h2⟩ => by rwa [ExtensionToCompletion.eq_extendToCompletion_of_isCompletionExtension _ _ (isAdmissible_normLtOneIdeal_subtype hR) (IsNoetherian.noetherian _) π' h1] at h2,
    fun h => ⟨_, isCompletionExtension_extendPointToCompletion hN _ _, h⟩⟩

omit [CompleteSpace Ω] in
theorem isNoetherianRing_and_chevalley_of_isThickPBasisRing {p : ℕ} [Fact p.Prime] (K : Subfield Ω) [CharP K p] (v : Valuation K ℝ≥0) (hv : ∀ f : K, ‖(f : Ω)‖₊ = v f)
    (R₀ : Subring K) {D : ℕ} (t : Fin D → K) (hT : IsThickPBasisRing p v R₀ t) (hR : R = R₀.map K.subtype) (hl : ∀ x ∈ R, ‖x‖ ≤ 1) :
    IsNoetherianRing R ∧ ∀ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ a : R, ‖(a : Ω)‖ < ε → a ∈ normLtOneIdeal R ^ N := by
  subst hR
  let E : R₀ ≃+* R₀.map K.subtype := R₀.equivMapOfInjective K.subtype Subtype.val_injective
  haveI := hT.noeth
  refine ⟨isNoetherianRing_of_ringEquiv R₀ E, fun N => ?_⟩
  let m : Ideal R₀ := (normLtOneIdeal (R₀.map K.subtype)).comap E
  have hm : ∀ r : R₀, r ∈ m ↔ v (r : K) < 1 := fun r => by
    rw [← hv]; exact (mem_normLtOneIdeal_iff hl (E r)).trans (by exact_mod_cast Iff.rfl)
  obtain ⟨ε, hε, hch⟩ := AdmissibleGaussIdeals.exists_pos_forall_valuation_lt_mem_pow hT m hm N
  refine ⟨ε, by exact_mod_cast hε, fun a ha => ?_⟩
  obtain ⟨r, rfl⟩ := E.surjective a
  have h4 := Ideal.mem_map_of_mem E (hch r (by rw [← hv]; exact_mod_cast ha))
  rwa [Ideal.map_pow, Ideal.map_comap_of_surjective E E.surjective] at h4

omit [CompleteSpace Ω] in
theorem isChartRing_of_isNoetherianRing (hκ : κ.toSubring ≤ R) (hl : IsValuationLocal R) (hN : IsNoetherianRing R)
    (he : letI := algebraOfLE hκ; Algebra.EssFiniteType κ R)
    (hch : ∀ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ a : R, ‖(a : Ω)‖ < ε → a ∈ normLtOneIdeal R ^ N) : IsChartRing κ R := by
  refine ⟨hκ, hl, hN, he, fun π' hπ' => AdmissibleGaussIdeals.injective_of_isCompletionExtension _ (IsNoetherian.noetherian _) _ π' hπ' fun x θ h0 h1 hb hc N => ?_⟩
  obtain ⟨ε, hε, hch⟩ := hch N
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h1
  have h2 := hch (x (max n N)) (((hb (max n N)).trans (pow_le_pow_of_le_one h0 h1.le (le_max_left n N))).trans_lt hn)
  have := add_mem (hc N (max n N) (le_max_right _ _)) h2
  rwa [sub_add_cancel] at this

variable [IsAlgClosed Ω]

theorem henselProperty_normLtOneIdeal (hC : IsChartRing κ R) {n : ℕ} (f : Fin n → (R →+* Ω) → Ω)
    (hf : letI := algebraOfLE hC.hκ; ∀ i, IsHenselFunction κ (normLtOneIdeal R) (f i)) : letI := algebraOfLE hC.hκ
    ∃ (B : Subring (AdicCompletion (normLtOneIdeal R) R)) (hB : ∀ r : R, algebraMap R _ r ∈ B),
      (∀ i, ∃ b ∈ B, Represents (normLtOneIdeal R) (f i) b) ∧ (∀ b ∈ B, ∃ g : (R →+* Ω) → Ω, IsHenselFunction κ (normLtOneIdeal R) g ∧ Represents (normLtOneIdeal R) g b) ∧
      (∀ b c : B, (b : AdicCompletion (normLtOneIdeal R) R) ∣ c → b ∣ c) ∧ ∀ (k : ℕ) (b : B), ∃ r : R,
        b - (algebraMap R _).codRestrict B hB r ∈ ((normLtOneIdeal R).map ((algebraMap R _).codRestrict B hB)) ^ k := by
  letI := algebraOfLE hC.hκ
  haveI := isLocalRing_of_isValuationLocal hC.loc; haveI := hC.noeth; haveI := hC.eft
  have hm := maximalIdeal_eq_normLtOneIdeal hC.loc
  revert hf
  rw [← hm]
  intro hf
  obtain ⟨B, hB, -, -, -, h1, h2, h3, h4⟩ := existsNoetherianRepresentingSubring κ R Ω (existsUniqueSolution_forall κ R Ω _) (henselValues.closedUnderRingOperations κ _) n f hf
  exact ⟨B, hB, h1, h2, h3, h4⟩

theorem henselValues_subset_completionImage (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (hN : IsNoetherianRing R) : henselValues κ R ⊆ completionImage R := by
  rintro _ ⟨h, f, a, hf, rfl⟩
  letI := algebraOfLE h
  obtain ⟨c, hc⟩ := existsAdicCompletionRepresentative_forall κ R Ω _ hN f ⟨a, hf⟩
  exact ⟨_, isCompletionExtension_extendPointToCompletion hN _ (isAdmissible_normLtOneIdeal_subtype hR), c, (hc _ (isAdmissible_normLtOneIdeal_subtype hR) _ (isCompletionExtension_extendPointToCompletion hN _ _)).symm⟩

theorem div_mem_henselValues_of_mem_completionImage (hC : IsChartRing κ R) {f b : Ω} (hf : f ∈ henselValues κ R) (hb : b ∈ henselValues κ R) (hq : f / b ∈ completionImage R) : f / b ∈ henselValues κ R := by
  letI := algebraOfLE hC.hκ
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [div_zero]; exact (subring κ R hC.hκ).zero_mem
  obtain ⟨_, F, a, hF, rfl⟩ := hf
  obtain ⟨_, G, a', hG, rfl⟩ := hb
  obtain ⟨π', hπ', c, hc⟩ := hq
  have hA := isAdmissible_normLtOneIdeal_subtype hC.loc.le
  obtain ⟨B, hB, h1, h2, h3, -⟩ := henselProperty_normLtOneIdeal hC ![F, G] fun i => by fin_cases i; exacts [⟨a, hF⟩, ⟨a', hG⟩]
  obtain ⟨x, hx, hx'⟩ := h1 0
  obtain ⟨y, hy, hy'⟩ := h1 1
  have e1 : F R.subtype = π' x := hx' _ hA _ hπ'
  have e2 : G R.subtype = π' y := hy' _ hA _ hπ'
  have e3 : x = y * c := hC.inj π' hπ' (by rw [map_mul, hc, ← e1, ← e2, mul_div_cancel₀ _ hb0])
  obtain ⟨d, hd⟩ := h3 ⟨y, hy⟩ ⟨x, hx⟩ ⟨c, e3⟩
  obtain ⟨g, ⟨a₁, hg⟩, hg'⟩ := h2 d d.2
  refine ⟨hC.hκ, g, a₁, hg, ?_⟩
  have e4 : x = y * d := congrArg Subtype.val hd
  rw [hg' _ hA _ hπ', e1, e4, map_mul, ← e2, mul_div_cancel_left₀ _ hb0]

theorem exists_isPoint_extension_of_subset_completionImage (hC : IsChartRing κ R) {S : Subring Ω} (hS : (S : Set Ω) ⊆ completionImage R) (π : R →+* Ω) (hπ : IsPoint R π) :
    ∃ π' : S →+* Ω, IsPoint S π' ∧ ∀ (z : S) c, extendPointToCompletion hC.noeth _ (isAdmissible_normLtOneIdeal_subtype hC.loc.le) c = z →
      π' z = extendPointToCompletion hC.noeth π ((isAdmissible_normLtOneIdeal_iff_isPoint hC.loc.le π).2 hπ) c := by
  haveI := hC.noeth
  have hA := (isAdmissible_normLtOneIdeal_iff_isPoint hC.loc.le π).2 hπ
  let ι := extendPointToCompletion hC.noeth _ (isAdmissible_normLtOneIdeal_subtype hC.loc.le)
  have hι : Function.Injective ι := hC.inj _ (isCompletionExtension_extendPointToCompletion _ _ _)
  let E := RingEquiv.ofBijective ι.rangeRestrict ⟨fun a b h => hι (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  have hle : S ≤ ι.range := fun x hx => by have := hS hx; rwa [completionImage_eq_range hC.loc.le hC.noeth] at this
  let π' : S →+* Ω := (extendPointToCompletion hC.noeth π hA).comp (E.symm.toRingHom.comp (Subring.inclusion hle))
  have key : ∀ (z : S) c, ι c = z → π' z = extendPointToCompletion hC.noeth π hA c := fun z c hc => by
    have : Subring.inclusion hle z = E c := Subtype.ext hc.symm
    simp [π', this]
  refine ⟨π', fun z => ?_, key⟩
  obtain ⟨c, hc⟩ := hle z.2
  rw [key z c hc]
  refine ⟨(isCompletionExtension_extendPointToCompletion hC.noeth π hA).2.1 c, fun hz => (isCompletionExtension_extendPointToCompletion hC.noeth π hA).2.2 c ?_⟩
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ c
  have h1 := ExtensionToCompletion.mk_sub_algebraMap_mem_map_pow _ (IsNoetherian.noetherian (normLtOneIdeal R)) s 1
  rw [pow_one] at h1
  have h2 := (isCompletionExtension_extendPointToCompletion hC.noeth _ (isAdmissible_normLtOneIdeal_subtype hC.loc.le)).2.2 _ h1
  rw [map_sub, extendPointToCompletion_algebraMap] at h2
  have h3 : s 1 ∈ normLtOneIdeal R := (mem_normLtOneIdeal_iff hC.loc.le _).2 (by
    have : ((s 1 : R) : Ω) = z - (ι (AdicCompletion.mk _ _ s) - R.subtype (s 1)) := by rw [hc]; simp
    rw [this]; exact (norm_sub_le_max _ _).trans_lt (max_lt hz h2))
  have := add_mem h1 (Ideal.mem_map_of_mem _ h3)
  rwa [sub_add_cancel] at this

section
variable (hC : IsChartRing κ R)

theorem apply_comp_inclusion_eq_of_isPresentedFunctionWithResidue {f : (R →+* Ω) → Ω} {a : R} (hf : letI := algebraOfLE hC.hκ; IsPresentedFunctionWithResidue κ (normLtOneIdeal R) f a)
    (π' : subring κ R hC.hκ →+* Ω) (hπ' : IsPoint _ π') (z : subring κ R hC.hκ) (hz : (z : Ω) = f R.subtype) :
    f (π'.comp (Subring.inclusion (le_subring hC.hκ))) = π' z := by
  letI := algebraOfLE hC.hκ
  haveI := hC.noeth
  set π := π'.comp (Subring.inclusion (le_subring hC.hκ))
  have hA : IsAdmissible (normLtOneIdeal R) π := (isAdmissible_normLtOneIdeal_iff_isPoint hC.loc.le π).2 fun r => hπ' _
  have hI := isAdmissible_normLtOneIdeal_subtype hC.loc.le
  obtain ⟨B, hB, h1, h2, -, h4⟩ := henselProperty_normLtOneIdeal hC ![f] fun i => by fin_cases i; exact ⟨a, hf⟩
  obtain ⟨x, hx, hx'⟩ := h1 0
  let ι := extendPointToCompletion hC.noeth _ hI
  let j : B →+* subring κ R hC.hκ := (ι.comp B.subtype).codRestrict _ fun b => by
    obtain ⟨g, ⟨a₁, hg⟩, hg'⟩ := h2 b b.2
    exact ⟨hC.hκ, g, a₁, hg, (hg' _ hI ι (isCompletionExtension_extendPointToCompletion hC.noeth _ hI)).symm⟩
  let ρ₁ : B →+* Ω := π'.comp j
  let ρ₂ : B →+* Ω := (extendPointToCompletion hC.noeth π hA).comp B.subtype
  let α : R →+* B := (algebraMap R _).codRestrict B hB
  have e1 : ∀ r, ρ₁ (α r) = π r := fun r => congrArg π' (Subtype.ext (extendPointToCompletion_algebraMap hC.noeth _ hI r))
  have e2 : ∀ r, ρ₂ (α r) = π r := fun r => extendPointToCompletion_algebraMap hC.noeth _ hA r
  have adm : ∀ ρ : B →+* Ω, (∀ b, ‖ρ b‖ ≤ 1) → (∀ r, ρ (α r) = π r) → IsAdmissible ((normLtOneIdeal R).map α) ρ := fun ρ hb hr =>
    ⟨hb, fun b hb' => by
      obtain ⟨θ, h0, h1, hθ⟩ := ExtensionToCompletion.exists_norm_le_pow_of_mem_pow _ (IsNoetherian.noetherian (normLtOneIdeal R)) π hA
      have : (normLtOneIdeal R).map α ≤ ExtensionToCompletion.normLeIdeal ρ hb θ h0 := Ideal.map_le_iff_le_comap.2 fun r hr' => by
        show ‖ρ (α r)‖ ≤ θ
        rw [hr]; simpa using hθ 1 r (by simpa using hr')
      exact lt_of_le_of_lt (this hb') h1⟩
  have hfg : ((normLtOneIdeal R).map α).FG := Ideal.FG.map (IsNoetherian.noetherian (normLtOneIdeal R)) _
  obtain ⟨θ₁, p0, p1, hb1⟩ := ExtensionToCompletion.exists_norm_le_pow_of_mem_pow _ hfg ρ₁ (adm ρ₁ (fun b => (hπ' _).1) e1)
  obtain ⟨θ₂, q0, q1, hb2⟩ := ExtensionToCompletion.exists_norm_le_pow_of_mem_pow _ hfg ρ₂ (adm ρ₂ (fun b => (isCompletionExtension_extendPointToCompletion hC.noeth π hA).2.1 _) e2)
  have heq : ρ₂ ⟨x, hx⟩ = ρ₁ ⟨x, hx⟩ := by
    refine sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _)))
    refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_of_le_left p0) (max_lt p1 q1)) fun n => ?_
    obtain ⟨r, hr⟩ := h4 n ⟨x, hx⟩
    have : ρ₂ ⟨x, hx⟩ - ρ₁ ⟨x, hx⟩ = ρ₂ (⟨x, hx⟩ - α r) - ρ₁ (⟨x, hx⟩ - α r) := by
      simp only [ρ₂.map_sub, ρ₁.map_sub, e1, e2]
      ring
    rw [this]
    exact (norm_sub_le_max _ _).trans (max_le ((hb2 n _ hr).trans (pow_le_pow_left₀ q0 (le_max_right _ _) n))
      ((hb1 n _ hr).trans (pow_le_pow_left₀ p0 (le_max_left _ _) n)))
  have hj : j ⟨x, hx⟩ = z := Subtype.ext (by rw [hz]; exact (hx' _ hI ι (isCompletionExtension_extendPointToCompletion hC.noeth _ hI)).symm)
  rw [← hj]
  exact (hx' _ hA _ (isCompletionExtension_extendPointToCompletion hC.noeth π hA)).trans heq

theorem existsUnique_isPoint_extension (π : R →+* Ω) (hπ : IsPoint R π) :
    ∃! π' : subring κ R hC.hκ →+* Ω, IsPoint _ π' ∧ π'.comp (Subring.inclusion (le_subring hC.hκ)) = π := by
  obtain ⟨π', h1, h2⟩ := exists_isPoint_extension_of_subset_completionImage hC (S := subring κ R hC.hκ) (henselValues_subset_completionImage hC.loc.le hC.noeth) π hπ
  have h3 : π'.comp (Subring.inclusion (le_subring hC.hκ)) = π := RingHom.ext fun r =>
    (h2 (Subring.inclusion (le_subring hC.hκ) r) (algebraMap R _ r) (extendPointToCompletion_algebraMap hC.noeth _ _ r)).trans (extendPointToCompletion_algebraMap hC.noeth _ _ r)
  refine ⟨π', ⟨h1, h3⟩, fun ρ ⟨k1, k2⟩ => RingHom.ext fun z => ?_⟩
  obtain ⟨_, f, a, hf, hz⟩ := z.2
  rw [← apply_comp_inclusion_eq_of_isPresentedFunctionWithResidue hC hf ρ k1 z hz, ← apply_comp_inclusion_eq_of_isPresentedFunctionWithResidue hC hf π' h1 z hz, k2, h3]
end

theorem norm_sub_lt_one_of_isPoint (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (h : κ.toSubring ≤ R) (π' ρ' : subring κ R h →+* Ω) (hπ : IsPoint _ π') (hρ : IsPoint _ ρ')
    (hc : ∀ f : R, ‖ρ' ⟨f, le_subring h f.2⟩ - π' ⟨f, le_subring h f.2⟩‖ < 1) (z) : ‖ρ' z - π' z‖ < 1 := by
  obtain ⟨-, a, ha, h1⟩ := norm_le_one_and_exists_close_of_mem hR z.2
  have : ρ' z - π' z = (ρ' (z - ⟨a, le_subring h ha⟩) - π' (z - ⟨a, le_subring h ha⟩)) +
      (ρ' ⟨a, le_subring h ha⟩ - π' ⟨a, le_subring h ha⟩) := by simp only [map_sub]; ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt ((norm_sub_le_max _ _).trans_lt (max_lt ((hρ _).2 h1) ((hπ _).2 h1))) (hc ⟨a, ha⟩))

end Desingularization.LogResolution.ThickLocalUniformization.henselValues
