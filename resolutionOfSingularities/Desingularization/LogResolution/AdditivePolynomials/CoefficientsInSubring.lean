import Desingularization.LogResolution.AdditivePolynomials.ExpansionCoeffCardinality
universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

section
variable {κ : Type u} [Field κ] {m : ℕ}

def HasCoeffsIn (F : Subfield κ) (q : MvPolynomial (Fin m) κ) : Prop := ∀ I, q.coeff I ∈ F

lemma hasCoeffsIn_iff_mem_range_map (F : Subfield κ) (q : MvPolynomial (Fin m) κ) :
    HasCoeffsIn F q ↔ q ∈ Set.range (MvPolynomial.map F.subtype) := by
  rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
  constructor
  · intro h c hc
    obtain ⟨I, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, h I⟩, rfl⟩
  · intro h I
    by_cases hI : q.coeff I = 0
    · rw [hI]
      exact F.zero_mem
    · obtain ⟨c, hc⟩ :=
        h (MvPolynomial.mem_coeffs_iff.2 ⟨I, MvPolynomial.mem_support_iff.2 hI, rfl⟩)
      rw [← hc]
      exact c.2

lemma hasCoeffsIn_bind₁ {F : Subfield κ} {H : Fin m → MvPolynomial (Fin m) κ} (hH : ∀ l, HasCoeffsIn F (H l))
    {q : MvPolynomial (Fin m) κ} (hq : HasCoeffsIn F q) : HasCoeffsIn F (MvPolynomial.bind₁ H q) := by
  rw [hasCoeffsIn_iff_mem_range_map] at hq ⊢
  obtain ⟨q', rfl⟩ := hq
  choose H' hH' using fun l => (hasCoeffsIn_iff_mem_range_map F (H l)).1 (hH l)
  refine ⟨MvPolynomial.bind₁ H' q', ?_⟩
  rw [MvPolynomial.map_bind₁,
    show (fun i => MvPolynomial.map F.subtype (H' i)) = H from funext hH']

lemma hasCoeffsIn_map {F : Subfield κ} (σ : κ →+* κ) (hσ : ∀ x ∈ F, σ x ∈ F) {q : MvPolynomial (Fin m) κ}
    (hq : HasCoeffsIn F q) : HasCoeffsIn F (MvPolynomial.map σ q) := fun I => by
  rw [MvPolynomial.coeff_map]
  exact hσ _ (hq I)

lemma apply_eval_eq_eval_map (σ : κ →+* κ) (u : Fin m → κ) (q : MvPolynomial (Fin m) κ) :
    σ (MvPolynomial.eval u q) = MvPolynomial.eval (fun i => σ (u i)) (MvPolynomial.map σ q) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
  rfl

lemma eval_bind₁ (H : Fin m → MvPolynomial (Fin m) κ) (u : Fin m → κ) (q : MvPolynomial (Fin m) κ) :
    MvPolynomial.eval u (MvPolynomial.bind₁ H q) = MvPolynomial.eval (fun i => MvPolynomial.eval u (H i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.bind₁_X_right]

lemma IsGeneric.map_ringEquiv_symm {F : Subfield κ} {t : Fin m → κ} (ht : IsGeneric F t) (σ : κ ≃+* κ)
    (hσ : ∀ x ∈ F, σ x ∈ F) : IsGeneric F (fun i => σ.symm (t i)) := by
  intro q hq h0
  have h1 := apply_eval_eq_eval_map (σ : κ →+* κ) (fun i => σ.symm (t i)) q
  rw [h0, map_zero] at h1
  simp only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at h1
  replace h1 := h1.symm
  have h2 := ht _ (hasCoeffsIn_map (σ : κ →+* κ) hσ hq) h1
  exact MvPolynomial.map_injective (σ : κ →+* κ) σ.injective (by rw [h2, map_zero])

end

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion
