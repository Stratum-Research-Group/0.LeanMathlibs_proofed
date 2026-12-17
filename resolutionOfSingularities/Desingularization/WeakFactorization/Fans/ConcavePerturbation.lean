import Desingularization.WeakFactorization.Fans.RegularCones
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem perturbation_linear_on_cones {S : SimplicialFan (m + 1)} {Δ₀ : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ} (hp : IsProjectiveToricCobordism S Δ₀ F)
    (h : (Fin (m + 1) → ℤ) → ℚ) (δ : ℚ) :
    ∀ σ ∈ S.cones, ∃ ℓ, LinearOnCone (fun x => F x + δ * piecewiseLinearExtension S h x) σ ℓ := by
  intro σ hσ
  obtain ⟨ℓF, hF⟩ := hp.linear_on_cones σ hσ
  obtain ⟨ℓh, -, hh⟩ := exists_linear_piecewiseLinearExtension S h hσ
  refine ⟨ℓF + δ • ℓh, ?_⟩
  unfold LinearOnCone
  intro x hx
  show F x + δ * piecewiseLinearExtension S h x = _
  rw [hF x hx, hh x hx]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]

theorem exists_perturbation_concave_at_cone {S : SimplicialFan (m + 1)} {Δ₀ : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ} (hp : IsProjectiveToricCobordism S Δ₀ F)
    (h : (Fin (m + 1) → ℤ) → ℚ) {σ₀ : Finset (Fin m → ℤ)} (hσ₀ : σ₀ ∈ Δ₀.cones)
    {σ : Finset (Fin (m + 1) → ℤ)} (hσ : σ ∈ S.cones) (hsub : projRat '' rationalCone σ ⊆ rationalCone σ₀)
    (hcard : σ.card = σ₀.card + 1) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ ℓ' : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ S.support,
      projRat x ∈ rationalCone σ₀ → F x + δ * piecewiseLinearExtension S h x ≤ ℓ' x ∧ (F x + δ * piecewiseLinearExtension S h x = ℓ' x ↔ x ∈ rationalCone σ) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := hp.supporting_linear σ₀ hσ₀ σ hσ hsub hcard
  obtain ⟨g, -, hg⟩ := exists_linear_piecewiseLinearExtension S h hσ
  set G := piecewiseLinearExtension S h with hG
  set R := S.cones.biUnion id with hR
  let P : (Fin (m + 1) → ℤ) → ℚ → Prop := fun v δ =>
    projRat (toRatVec v) ∈ rationalCone σ₀ → v ∉ σ →
      0 < ℓ (toRatVec v) - F (toRatVec v) ∧
        δ * (G (toRatVec v) - g (toRatVec v)) < ℓ (toRatVec v) - F (toRatVec v)
  have hmono : ∀ (v : Fin (m + 1) → ℤ) (δ δ' : ℚ), 0 < δ' → δ' ≤ δ → P v δ → P v δ' := by
    intro v δ δ' hδ' hle hP h1 h2
    obtain ⟨ha, hb⟩ := hP h1 h2
    refine ⟨ha, ?_⟩
    rcases le_or_gt (G (toRatVec v) - g (toRatVec v)) 0 with hb0 | hb0
    · have := mul_nonpos_of_nonneg_of_nonpos hδ'.le hb0
      linarith
    · have := mul_le_mul_of_nonneg_right hle hb0.le
      linarith
  have hex : ∀ v ∈ R, ∃ δ > 0, P v δ := by
    intro v hv
    obtain ⟨τ, hτ, hvτ⟩ := Finset.mem_biUnion.mp hv
    have hsupp : toRatVec v ∈ S.support := mem_support_iff.mpr ⟨τ, hτ, toRatVec_mem_cone hvτ⟩
    by_cases hcond : projRat (toRatVec v) ∈ rationalCone σ₀ ∧ v ∉ σ
    · obtain ⟨h1, h2⟩ := hcond
      have hle := (hℓ _ hsupp h1).1
      have hne : F (toRatVec v) ≠ ℓ (toRatVec v) := fun heq =>
        toRatVec_not_mem_cone S hσ hτ hvτ h2 ((hℓ _ hsupp h1).2.mp heq)
      have ha : 0 < ℓ (toRatVec v) - F (toRatVec v) := sub_pos.mpr (lt_of_le_of_ne hle hne)
      set a := ℓ (toRatVec v) - F (toRatVec v) with ha_def
      set b := G (toRatVec v) - g (toRatVec v) with hb_def
      have hb1 : 0 < |b| + 1 := by positivity
      refine ⟨a / (|b| + 1), div_pos ha hb1, fun _ _ => ⟨ha, ?_⟩⟩
      calc a / (|b| + 1) * b ≤ a / (|b| + 1) * |b| :=
            mul_le_mul_of_nonneg_left (le_abs_self b) (div_pos ha hb1).le
        _ < a / (|b| + 1) * (|b| + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos ha hb1)
        _ = a := div_mul_cancel₀ a hb1.ne'
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hcond⟩
  obtain ⟨δ₀, hδ₀, hδ₀P⟩ := finset_exists_uniform_pos R P hmono hex
  refine ⟨δ₀, hδ₀, fun δ hδ hδle => ⟨ℓ + δ • g, fun x hx hpx => ?_⟩⟩
  have hPδ : ∀ v ∈ R, P v δ := fun v hv => hmono v δ₀ δ hδ hδle (hδ₀P v hv)
  obtain ⟨τ, hτ, hxτ⟩ := mem_support_iff.mp hx
  obtain ⟨ℓF, hF⟩ := hp.linear_on_cones τ hτ
  have hover := hp.lies_over τ hτ
  obtain ⟨c, hc0, hxc⟩ := hxτ
  have hxc' : x = ∑ v ∈ τ, c v • toRatVec v := hxc
  have hFx : F x = ∑ v ∈ τ, c v * F (toRatVec v) := by
    rw [hF x ⟨c, hc0, hxc⟩, hxc', map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [map_smul, smul_eq_mul, hF _ (toRatVec_mem_cone hv)]
  have hGx : G x = ∑ v ∈ τ, c v * G (toRatVec v) := by
    rw [hG, piecewiseLinearExtension_eq_sum S h hτ hc0 hxc']
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [piecewiseLinearExtension_ray S h hτ hv]
  have hlin : ∀ L : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ, L x = ∑ v ∈ τ, c v * L (toRatVec v) := by
    intro L
    rw [hxc', map_sum]
    simp only [map_smul, smul_eq_mul]
  set d : (Fin (m + 1) → ℤ) → ℚ := fun v =>
    (ℓ (toRatVec v) - F (toRatVec v)) - δ * (G (toRatVec v) - g (toRatVec v)) with hd
  have hdiff : (ℓ + δ • g) x - (F x + δ * G x) = ∑ v ∈ τ, c v * d v := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hlin ℓ, hlin g, hFx, hGx, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [hd]
    ring
  have hterm : ∀ v ∈ τ, 0 ≤ c v * d v ∧ (0 < c v → v ∉ σ → 0 < d v) := by
    intro v hv
    rcases (hc0 v).lt_or_eq with hpos | hzero
    · have hproj := projRat_ray_mem_cone_of_pos_coeff hover hc0 hxc' hσ₀ hpx hv hpos
      have hvR : v ∈ R := Finset.mem_biUnion.mpr ⟨τ, hτ, hv⟩
      by_cases hvσ : v ∈ σ
      · have hsupp : toRatVec v ∈ S.support := mem_support_iff.mpr ⟨τ, hτ, toRatVec_mem_cone hv⟩
        have h1 : F (toRatVec v) = ℓ (toRatVec v) := (hℓ _ hsupp hproj).2.mpr (toRatVec_mem_cone hvσ)
        have h2 : G (toRatVec v) = g (toRatVec v) := hg _ (toRatVec_mem_cone hvσ)
        refine ⟨?_, fun _ h => absurd hvσ h⟩
        have : d v = 0 := by simp only [hd, h1, h2, sub_self, mul_zero]
        rw [this, mul_zero]
      · obtain ⟨ha, hb⟩ := hPδ v hvR hproj hvσ
        have hdv : 0 < d v := by simp only [hd]; linarith
        exact ⟨mul_nonneg (hc0 v) hdv.le, fun _ _ => hdv⟩
    · refine ⟨by rw [← hzero, zero_mul], fun h => absurd hzero h.ne⟩
  have hsum_nonneg : 0 ≤ ∑ v ∈ τ, c v * d v := Finset.sum_nonneg fun v hv => (hterm v hv).1
  refine ⟨by linarith, ⟨fun heq => ?_, fun hxσ => ?_⟩⟩
  · have hzero : ∑ v ∈ τ, c v * d v = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun v hv => (hterm v hv).1).mp hzero
    have hcz : ∀ v ∈ τ, v ∉ σ → c v = 0 := by
      intro v hv hvσ
      by_contra hne
      have hpos : 0 < c v := lt_of_le_of_ne (hc0 v) (Ne.symm hne)
      have hdv := (hterm v hv).2 hpos hvσ
      have hprod : 0 < c v * d v := mul_pos hpos hdv
      have := hall v hv
      linarith
    refine cone_mono (Finset.inter_subset_right : τ ∩ σ ⊆ σ) ⟨c, hc0, ?_⟩
    rw [hxc]
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro v hv hvn
    have hvσ : v ∉ σ := fun hmem => hvn (Finset.mem_inter.mpr ⟨hv, hmem⟩)
    rw [hcz v hv hvσ, zero_smul]
  · have h1 : F x = ℓ x := (hℓ x hx hpx).2.mpr hxσ
    have h2 : G x = g x := hg x hxσ
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1, h2]

end Desingularization.WeakFactorization.Fans
