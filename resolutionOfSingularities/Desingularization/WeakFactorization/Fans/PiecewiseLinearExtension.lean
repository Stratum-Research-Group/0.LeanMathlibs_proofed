import Desingularization.WeakFactorization.Fans.SegmentSupport
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

section
variable {d : ℕ}

theorem exists_linearMap_of_linearIndependent {σ : Finset (Fin d → ℤ)}
    (hli : LinearIndependent ℚ (fun v : (σ : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ)))
    (h : (Fin d → ℤ) → ℚ) : ∃ ℓ : (Fin d → ℚ) →ₗ[ℚ] ℚ, ∀ v ∈ σ, ℓ (toRatVec v) = h v := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    ((Finsupp.linearCombination ℚ (fun v : (σ : Set (Fin d → ℤ)) => h v)) ∘ₗ hli.repr)
  refine ⟨g, fun v hv => ?_⟩
  have hmem : toRatVec v ∈ Submodule.span ℚ
      (Set.range (fun v : (σ : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ))) :=
    Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩
  have key := LinearMap.congr_fun hg ⟨toRatVec v, hmem⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at key
  rw [key, hli.repr_eq_single ⟨v, hv⟩ _ rfl]
  simp

theorem sum_ite_mem_of_subset {M : Type*} [AddCommMonoid M] {ρ τ : Finset (Fin d → ℤ)} (hτ : τ ⊆ ρ)
    (g : (Fin d → ℤ) → M) : ∑ v ∈ ρ, (if v ∈ τ then g v else 0) = ∑ v ∈ τ, g v := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hτ]

theorem sum_coeff_mul_eq_of_face (S : SimplicialFan d) {ρ τ : Finset (Fin d → ℤ)} (hρ : ρ ∈ S.cones) (hτ : τ ⊆ ρ)
    {x : Fin d → ℚ} {c e : (Fin d → ℤ) → ℚ} (hc : x = ∑ v ∈ ρ, c v • toRatVec v) (he : x = ∑ v ∈ τ, e v • toRatVec v)
    (h : (Fin d → ℤ) → ℚ) : ∑ v ∈ ρ, c v * h v = ∑ v ∈ τ, e v * h v := by
  have hsame : ∑ v ∈ ρ, c v • toRatVec v = ∑ v ∈ ρ, (if v ∈ τ then e v else 0) • toRatVec v := by
    rw [← hc, he]
    simp only [ite_smul, zero_smul]
    rw [sum_ite_mem_of_subset hτ]
  have hce := coeff_eq_of_linearIndependent (f := toRatVec) (S.linearIndependent ρ hρ) c _ hsame
  rw [Finset.sum_congr rfl (fun v hv => by rw [hce v hv])]
  simp only [ite_mul, zero_mul]
  exact sum_ite_mem_of_subset hτ _

noncomputable def piecewiseLinearExtension (S : SimplicialFan d) (h : (Fin d → ℤ) → ℚ) (x : Fin d → ℚ) : ℚ :=
  if hx : ∃ σ ∈ S.cones, ∃ c : (Fin d → ℤ) → ℚ, (∀ v, 0 ≤ c v) ∧ x = ∑ v ∈ σ, c v • toRatVec v then
    ∑ v ∈ hx.choose, hx.choose_spec.2.choose v * h v else 0

theorem mem_rationalCone_of_eq {σ : Finset (Fin d → ℤ)} {c : (Fin d → ℤ) → ℚ} (hc : ∀ v, 0 ≤ c v)
    {x : Fin d → ℚ} (hx : x = ∑ v ∈ σ, c v • toRatVec v) : x ∈ rationalCone σ := by
  exact ⟨c, hc, hx⟩

theorem piecewiseLinearExtension_eq_sum (S : SimplicialFan d) (h : (Fin d → ℤ) → ℚ) {σ : Finset (Fin d → ℤ)} (hσ : σ ∈ S.cones)
    {c : (Fin d → ℤ) → ℚ} (hc : ∀ v, 0 ≤ c v) {x : Fin d → ℚ} (hx : x = ∑ v ∈ σ, c v • toRatVec v) :
    piecewiseLinearExtension S h x = ∑ v ∈ σ, c v * h v := by
  have hex : ∃ σ ∈ S.cones, ∃ c : (Fin d → ℤ) → ℚ, (∀ v, 0 ≤ c v) ∧ x = ∑ v ∈ σ, c v • toRatVec v :=
    ⟨σ, hσ, c, hc, hx⟩
  unfold piecewiseLinearExtension
  rw [dif_pos hex]
  have h1 := hex.choose_spec.1
  have h2 := hex.choose_spec.2.choose_spec
  generalize hex.choose_spec.2.choose = c' at h2 ⊢
  generalize hex.choose = σ' at h1 h2 ⊢
  obtain ⟨hc'0, hx'⟩ := h2
  have hxσ : x ∈ rationalCone σ := mem_rationalCone_of_eq hc hx
  have hxσ' : x ∈ rationalCone σ' := mem_rationalCone_of_eq hc'0 hx'
  have hint : x ∈ rationalCone (σ ∩ σ') := by
    rw [← S.cone_inter σ hσ σ' h1]
    exact ⟨hxσ, hxσ'⟩
  obtain ⟨e, -, he⟩ := hint
  have he' : x = ∑ v ∈ σ ∩ σ', e v • toRatVec v := he
  rw [sum_coeff_mul_eq_of_face S h1 Finset.inter_subset_right hx' he' h,
    sum_coeff_mul_eq_of_face S hσ Finset.inter_subset_left hx he' h]

theorem piecewiseLinearExtension_eq_linear (S : SimplicialFan d) (h : (Fin d → ℤ) → ℚ) {σ : Finset (Fin d → ℤ)} (hσ : σ ∈ S.cones)
    {ℓ : (Fin d → ℚ) →ₗ[ℚ] ℚ} (hℓ : ∀ v ∈ σ, ℓ (toRatVec v) = h v) (x : Fin d → ℚ) (hx : x ∈ rationalCone σ) :
    piecewiseLinearExtension S h x = ℓ x := by
  obtain ⟨c, hc, hxc⟩ := hx
  have hxc' : x = ∑ v ∈ σ, c v • toRatVec v := hxc
  rw [piecewiseLinearExtension_eq_sum S h hσ hc hxc', hxc', map_sum]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [map_smul, smul_eq_mul, hℓ v hv]

theorem exists_linear_piecewiseLinearExtension (S : SimplicialFan d) (h : (Fin d → ℤ) → ℚ) {σ : Finset (Fin d → ℤ)} (hσ : σ ∈ S.cones) :
    ∃ ℓ : (Fin d → ℚ) →ₗ[ℚ] ℚ, (∀ v ∈ σ, ℓ (toRatVec v) = h v) ∧ ∀ x ∈ rationalCone σ, piecewiseLinearExtension S h x = ℓ x := by
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_of_linearIndependent (S.linearIndependent σ hσ) h
  exact ⟨ℓ, hℓ, fun x hx => piecewiseLinearExtension_eq_linear S h hσ hℓ x hx⟩

theorem piecewiseLinearExtension_ray (S : SimplicialFan d) (h : (Fin d → ℤ) → ℚ) {σ : Finset (Fin d → ℤ)} (hσ : σ ∈ S.cones)
    {v : Fin d → ℤ} (hv : v ∈ σ) : piecewiseLinearExtension S h (toRatVec v) = h v := by
  have hsum : toRatVec v = ∑ w ∈ σ, (if w = v then (1 : ℚ) else 0) • toRatVec w := by
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', hv, if_true]
  rw [piecewiseLinearExtension_eq_sum S h hσ (fun w => by split_ifs <;> norm_num) hsum]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hv, if_true]

theorem toRatVec_ne_zero_of_isPrimitive {v : Fin d → ℤ} (hp : IsPrimitive v) : toRatVec v ≠ 0 := by
  intro h0
  have hz : Finset.univ.gcd v = 0 := Finset.gcd_eq_zero_iff.mpr (fun i _ => by
    have := congrFun h0 i
    simpa [toRatVec] using this)
  unfold IsPrimitive at hp
  rw [hp] at hz
  exact one_ne_zero hz

theorem toRatVec_not_mem_cone (S : SimplicialFan d) {σ τ : Finset (Fin d → ℤ)} (hσ : σ ∈ S.cones) (hτ : τ ∈ S.cones)
    {w : Fin d → ℤ} (hw : w ∈ τ) (hwσ : w ∉ σ) : toRatVec w ∉ rationalCone σ := by
  intro hmem
  have hτmem : toRatVec w ∈ rationalCone τ := toRatVec_mem_cone hw
  have hint : toRatVec w ∈ rationalCone (σ ∩ τ) := by
    rw [← S.cone_inter σ hσ τ hτ]
    exact ⟨hmem, hτmem⟩
  obtain ⟨e, -, he⟩ := hint
  have he' : toRatVec w = ∑ v ∈ σ ∩ τ, e v • toRatVec v := he
  have hsum : ∑ v ∈ τ, (if v = w then (1 : ℚ) else 0) • toRatVec v =
      ∑ v ∈ τ, (if v ∈ σ ∩ τ then e v else 0) • toRatVec v := by
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', hw, if_true]
    rw [sum_ite_mem_of_subset Finset.inter_subset_right]
    exact he'
  have key := coeff_eq_of_linearIndependent (f := toRatVec) (S.linearIndependent τ hτ) _ _ hsum w hw
  simp [hwσ] at key

end

section
variable {m : ℕ}

theorem exists_circuit_coeffs_vertical {S : SimplicialFan (m + 1)} {σ : Finset (Fin (m + 1) → ℤ)} (hc : IsFanCircuit S σ) :
    ∃ a : (Fin (m + 1) → ℤ) → ℚ, vertical = ∑ v ∈ σ, a v • toRatVec v ∧ ∀ v ∈ σ, a v ≠ 0 := by
  obtain ⟨hσ, hn, hmin⟩ := hc
  obtain ⟨g, hg, v₀, hv₀, hgv₀⟩ := exists_nontrivial_relation (f := fun v => projRat (toRatVec v)) hn
  obtain ⟨y, hy⟩ : ∃ y : Fin (m + 1) → ℚ, y = ∑ v ∈ σ, g v • toRatVec v := ⟨_, rfl⟩
  have hpy : projRat y = 0 := by
    rw [← projRatLinear_apply, hy, map_sum]
    simpa [map_smul] using hg
  have hyne : y ≠ 0 := by
    intro h0
    exact hgv₀ (coeff_eq_zero_of_linearIndependent (f := toRatVec) (S.linearIndependent σ hσ) g
      (by rw [← hy]; exact h0) v₀ hv₀)
  have hyv := eq_heightCoord_smul_vertical hpy
  have ht : heightCoord y ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hyv
    exact hyne hyv
  refine ⟨fun v => g v / heightCoord y, ?_, ?_⟩
  · calc (vertical : Fin (m + 1) → ℚ)
        = (heightCoord y)⁻¹ • (heightCoord y • vertical) := by
          rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = (heightCoord y)⁻¹ • y := by rw [← hyv]
      _ = ∑ v ∈ σ, (g v / heightCoord y) • toRatVec v := by
          rw [hy, Finset.smul_sum]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [smul_smul, div_eq_inv_mul]
  · intro v hv
    refine div_ne_zero (fun hgv => ?_) ht
    have hind := hmin _ (Finset.erase_ssubset hv)
    have h2 : ∑ u ∈ σ.erase v, g u • projRat (toRatVec u) = 0 := by
      rw [Finset.sum_erase σ (by simp [hgv])]
      exact hg
    have h3 := coeff_eq_zero_of_linearIndependent (f := fun u => projRat (toRatVec u)) hind g h2
    by_cases hv0 : v₀ = v
    · subst hv0
      exact hgv₀ hgv
    · exact hgv₀ (h3 v₀ (Finset.mem_erase.mpr ⟨hv0, hv₀⟩))

theorem vertical_slope_formula {σ : Finset (Fin (m + 1) → ℤ)}
    {a : (Fin (m + 1) → ℤ) → ℚ} (ha : vertical = ∑ v ∈ σ, a v • toRatVec v)
    {G : (Fin (m + 1) → ℚ) → ℚ} {ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ} (hl : LinearOnCone G σ ℓ) :
    ℓ vertical = ∑ v ∈ σ, a v * G (toRatVec v) := by
  rw [ha, map_sum]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [map_smul, smul_eq_mul, hl (toRatVec v) (toRatVec_mem_cone hv)]

end

end Desingularization.WeakFactorization.Fans
