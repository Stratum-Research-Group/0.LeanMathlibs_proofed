import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ArtinReesIdeals
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialBlowupIdealConditions
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
variable {A R : Subalgebra vk.integer K}

theorem span_sup_eq_sup_span (h : A ≤ R) (P Q : Submodule A K) : Submodule.span R ((P ⊔ Q : Submodule A K) : Set K) = Submodule.span R (P : Set K) ⊔ Submodule.span R (Q : Set K) := by
  apply le_antisymm
  · refine Submodule.span_le.2 fun y hy => ?_
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hy
    exact Submodule.add_mem _ (Submodule.mem_sup_left (subset_span hp)) (Submodule.mem_sup_right (subset_span hq))
  · exact sup_le (Submodule.span_mono fun y hy => Submodule.mem_sup_left hy) (Submodule.span_mono fun y hy => Submodule.mem_sup_right hy)

theorem span_prod_eq_prod_span (h : A ≤ R) {ι : Type} (s : Finset ι) (P : ι → Submodule A K) : Submodule.span R ((∏ i ∈ s, P i : Submodule A K) : Set K) = ∏ i ∈ s, Submodule.span R (P i : Set K) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := span_coe_pow h (1 : Submodule A K) 0
    simpa only [Finset.prod_empty, pow_zero] using this
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, span_coe_mul h, ih]

theorem exists_pow_mul_mem_span_of_isNoetherianRing [IsNoetherianRing A] {SJ SB : Set K} (hSJ : SJ ⊆ A) (hSBf : SB.Finite) (𝔄 : Submodule A K)
    (kill : ∀ R ∈ spec A, (1 : K) ∈ Submodule.span R SJ → ∀ f ∈ SB, f ∈ Submodule.span R (𝔄 : Set K)) :
    ∃ c : ℕ, ∀ R ∈ spec A, ∀ a ∈ Submodule.span R SJ, ∀ f ∈ Submodule.span R SB, a ^ c * f ∈ Submodule.span R (𝔄 : Set K) := by
  classical
  have hrad : comapIdeal (Submodule.span A SJ) ≤ (𝔄.colon (Submodule.span A SB)).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun p ⟨hQp, hp⟩ => ?_
    by_contra hle
    obtain ⟨a, ha, hap⟩ := Set.not_subset.1 hle
    have hRs : localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
    have hAR : A ≤ localizationAt A p := le_of_mem_spec hRs
    have hau : IsUnitIn (localizationAt A p) (a : K) := isUnitIn_localizationAt hap
    have h1 : (1 : K) ∈ Submodule.span (localizationAt A p) SJ := by
      have := mul_mem_span hau.2.2 (mem_span_of_le hAR (show (a : K) ∈ Submodule.span A SJ from ha))
      rwa [inv_mul_cancel₀ hau.2.1] at this
    have key : ∀ t ∈ SB, ∃ b : A, b ∉ p ∧ (b : K) * t ∈ 𝔄 := by
      intro t ht
      obtain ⟨b, hbA, hbu, hb⟩ := (mem_span_iff_of_isLocalizationOf (isLocalizationOf_localizationAt hp)).1 (kill _ hRs h1 t ht)
      refine ⟨⟨b, hbA⟩, fun hbp => (mem_iff_not_isUnitIn_localizationAt hp ⟨b, hbA⟩).1 hbp hbu, ?_⟩
      have hb2 : b * t ∈ Submodule.span A (𝔄 : Set K) := hb
      rwa [Submodule.span_eq] at hb2
    choose! bf hbf using key
    have hbp : ∀ s : Finset K, (∀ t ∈ s, t ∈ SB) → (∏ t ∈ s, bf t) ∉ p := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; rw [Finset.prod_empty]; exact fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)
      | insert t s hts ih =>
        intro hs
        rw [Finset.prod_insert hts]
        intro hm
        rcases hp.mem_or_mem hm with h | h
        · exact (hbf t (hs t (Finset.mem_insert_self _ _))).1 h
        · exact ih (fun t' ht' => hs t' (Finset.mem_insert_of_mem ht')) h
    apply hbp hSBf.toFinset (fun t ht => hSBf.mem_toFinset.1 ht)
    apply hQp
    rw [Submodule.mem_colon]
    intro f hf
    induction hf using Submodule.span_induction with
    | mem t ht =>
      have ht' := hSBf.mem_toFinset.2 ht
      rw [← Finset.mul_prod_erase _ _ ht', mul_comm, mul_smul]
      refine Submodule.smul_mem _ _ ?_
      have := (hbf t ht).2
      rwa [← smul_eq_mul, ← Subalgebra.smul_def] at this
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
  obtain ⟨c, hc⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  refine ⟨c, fun R hR a ha f hf => ?_⟩
  have hloc := (mem_spec_iff.1 hR).2
  obtain ⟨b, hbA, hbu, hb⟩ := (mem_span_iff_of_isLocalizationOf hloc).1 ha
  obtain ⟨b', hb'A, hb'u, hb'⟩ := (mem_span_iff_of_isLocalizationOf hloc).1 hf
  have hbaA : b * a ∈ A := mem_subalgebra_of_mem_span_of_subset hSJ hb
  have h1 : (⟨b * a, hbaA⟩ : A) ^ c ∈ 𝔄.colon (Submodule.span A SB) := hc (Ideal.pow_mem_pow (show (⟨b * a, hbaA⟩ : A) ∈ comapIdeal (Submodule.span A SJ) from hb) c)
  have h2 := (Submodule.mem_colon.1 h1) _ hb'
  have h3 : (b * a) ^ c * (b' * f) ∈ 𝔄 := by
    have e : ((⟨b * a, hbaA⟩ : A) ^ c) • (b' * f) = (b * a) ^ c * (b' * f) := by rw [Subalgebra.smul_def, smul_eq_mul]; rfl
    rwa [e] at h2
  have e : a ^ c * f = ((b ^ c)⁻¹ * b'⁻¹) * ((b * a) ^ c * (b' * f)) := by
    have := hbu.2.1; have := hb'u.2.1
    rw [mul_pow]; field_simp
  rw [e]
  exact mul_mem_span (mul_mem (isUnitIn_pow hbu c).2.2 hb'u.2.2) (subset_span h3)

theorem exists_pow_mul_mem_of_isSeparatedVariety (hNo : ∀ A : Subalgebra vk.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → IsNoetherianRing A) {Y : ModelSpace vk K} (hY : IsSeparatedVariety Y)
    {J 𝔅 : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf Y J) (h𝔅 : IsCoherentIdealSheaf Y 𝔅) (𝔗 : ∀ R : Subalgebra vk.integer K, Submodule R K)
    (hext : ∀ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → spec A ⊆ Y → ∃ 𝔄 : Submodule A K, ∀ R ∈ spec A, 𝔗 R = Submodule.span R (𝔄 : Set K))
    (kill : ∀ R ∈ Y, (1 : K) ∈ J R → ∀ f ∈ 𝔅 R, f ∈ 𝔗 R) :
    ∃ c : ℕ, ∀ R ∈ Y, ∀ a ∈ J R, ∀ f ∈ 𝔅 R, a ^ c * f ∈ 𝔗 R := by
  obtain ⟨⟨s, hsf, -, hch, hYeq⟩, -⟩ := hY
  have hsub : ∀ A ∈ s, spec A ⊆ Y := fun A hA R hR => by rw [hYeq]; exact Set.mem_biUnion hA hR
  have ex : ∀ A ∈ s, ∃ c : ℕ, ∀ c' ≥ c, ∀ R ∈ spec A, ∀ a ∈ J R, ∀ f ∈ 𝔅 R, a ^ c' * f ∈ 𝔗 R := by
    intro A hA
    obtain ⟨SJ, -, hSJA, -, hSJ⟩ := hJ A (hch A hA) (hsub A hA)
    obtain ⟨SB, hSBf, -, -, hSB⟩ := h𝔅 A (hch A hA) (hsub A hA)
    obtain ⟨𝔄, h𝔄⟩ := hext A (hch A hA) (hsub A hA)
    haveI := hNo A (hch A hA)
    obtain ⟨c, hc⟩ := exists_pow_mul_mem_span_of_isNoetherianRing hSJA hSBf 𝔄 fun R hR h1 f hf => by
      rw [← h𝔄 R hR]
      exact kill R (hsub A hA hR) (by rw [hSJ R hR]; exact h1) f (by rw [hSB R hR]; exact subset_span hf)
    refine ⟨c, fun c' hc' R hR a ha f hf => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hc'
    have haR : a ∈ R := by
      rw [hSJ R hR] at ha
      exact mem_subalgebra_of_mem_span_of_subset (fun x hx => le_of_mem_spec hR (hSJA hx)) ha
    rw [hSJ R hR] at ha
    rw [hSB R hR] at hf
    have := hc R hR a ha f hf
    rw [← h𝔄 R hR] at this
    have e : a ^ (c + m) * f = (⟨a ^ m, pow_mem haR m⟩ : R) • (a ^ c * f) := by
      rw [Subalgebra.smul_def, smul_eq_mul, pow_add]; ring
    rw [e]
    exact Submodule.smul_mem _ _ this
  classical
  choose! cA hcA using ex
  refine ⟨hsf.toFinset.sup cA, fun R hR a ha f hf => ?_⟩
  rw [hYeq] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact hcA A hA _ (Finset.le_sup (hsf.mem_toFinset.2 hA)) R hRA a ha f hf
end

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
