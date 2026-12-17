import Desingularization.WeakFactorization.StarSubdivision.ConvexSupport
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.StarSubdivision
open Desingularization.WeakFactorization

variable {m : ℕ} {Δ₀ A C : RegularFan m} {τ : Finset (Fin m → ℤ)}

theorem exists_full_cone_around (hA : A.IsRefinement Δ₀) (hS : C.IsStarSubdivision A τ) {σ₀ σ : Finset (Fin m → ℤ)} (h0 : σ₀ ∈ Δ₀.cones)
    (hσ : σ ∈ C.cones) (hsub : rationalCone σ ⊆ rationalCone σ₀) (hcard : σ.card = σ₀.card)
    (l : (Fin m → ℚ) →ₗ[ℚ] ℚ) (hl : ∀ x ∈ rationalCone σ, starFunction A τ x = l x) :
    ∃ σa ∈ A.cones, rationalCone σ ⊆ rationalCone σa ∧ rationalCone σa ⊆ rationalCone σ₀ ∧ σa.card = σ₀.card ∧
      ∀ r : Fin m → ℤ, ∀ σr ∈ C.cones, r ∈ σr → _root_.Desingularization.WeakFactorization.Fans.toRatVec r ∈ rationalCone σa → r ∉ σ →
        0 < l (_root_.Desingularization.WeakFactorization.Fans.toRatVec r) - starFunction A τ (_root_.Desingularization.WeakFactorization.Fans.toRatVec r) := by
  rcases full_cone_cases hA hS h0 hσ hsub hcard with ⟨hσA, hτσ⟩ | ⟨ρ, hρ, u₀, hu₀τ, hu₀ρ, hτρ, hρτ, rfl, hsub', hcard'⟩
  · refine ⟨σ, hσA, subset_rfl, hsub, hcard, ?_⟩
    intro r σr hσr hr hrσ hrn
    exfalso
    rcases generator_cases hS hσr hr with rfl | ⟨η, hη, hrη⟩
    · exact cast_sum_not_mem_cone hS hσA hτσ hrσ
    · exact hrn (A.mem_of_cast_mem_cone hη hσA hrη hrσ)
  · refine ⟨ρ ∪ τ, hρτ, ?_, hsub', hcard', ?_⟩
    · apply cone_subset_cone_of_forall_mem
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvρ
      · exact cast_sum_mem_cone_union ρ
      · exact cast_mem_cone_of_mem (Finset.mem_union_left τ hvρ)
    · intro r σr hσr hr hrσ hrn
      have hrA : r ∈ ρ ∪ τ := by
        rcases generator_cases hS hσr hr with rfl | ⟨η, hη, hrη⟩
        · exact absurd (Finset.mem_insert_self _ _) hrn
        · exact A.mem_of_cast_mem_cone hη hρτ hrη hrσ
      have hru : r = u₀ := by
        rcases Finset.mem_union.mp hrA with h | h
        · exact absurd (Finset.mem_insert_of_mem h) hrn
        · by_contra hne
          exact hrn (Finset.mem_insert_of_mem (hτρ r h hne))
      rw [hru]
      have hzero : ∀ u ∈ τ, u ≠ u₀ → l (Fans.toRatVec u) = 0 := by
        intro u hu hne
        rw [← hl _ (cast_mem_cone_of_mem (Finset.mem_insert_of_mem (hτρ u hu hne)))]
        exact starFunction_cast_generator hS hρτ (Finset.mem_union_right ρ hu)
      have hone : l (Fans.toRatVec (∑ v ∈ τ, v)) = 1 := by
        rw [← hl _ (cast_mem_cone_of_mem (Finset.mem_insert_self _ _))]
        exact starFunction_cast_sum hS
      have hsum : Fans.toRatVec (∑ v ∈ τ, v) = ∑ v ∈ τ, Fans.toRatVec v := cast_sum τ (fun v => v)
      rw [hsum, map_sum, Finset.sum_eq_single_of_mem u₀ hu₀τ hzero] at hone
      rw [hone, starFunction_cast_generator hS hρτ (Finset.mem_union_right ρ hu₀τ)]
      norm_num

theorem exists_strictly_convex_perturbation (hA : A.IsRefinement Δ₀) (hS : C.IsStarSubdivision A τ) (hcov : FullConesCover Δ₀ A) {ψ : (Fin m → ℚ) → ℚ}
    (hψ : IsStrictlyConvexSupport Δ₀ A ψ) {σ₀ σ : Finset (Fin m → ℤ)} (h0 : σ₀ ∈ Δ₀.cones) (hσ : σ ∈ C.cones)
    (hsub : rationalCone σ ⊆ rationalCone σ₀) (hcard : σ.card = σ₀.card) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ ℓ : (Fin m → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ rationalCone σ₀,
      ψ x + ε * starFunction A τ x ≤ ℓ x ∧ (ψ x + ε * starFunction A τ x = ℓ x ↔ x ∈ rationalCone σ) := by
  obtain ⟨l, hl⟩ := starFunction_linear_on_cone hS hσ
  obtain ⟨σa, hσa, hσσa, hσa0, hcarda, hpos⟩ := exists_full_cone_around hA hS h0 hσ hsub hcard l hl
  obtain ⟨ℓa, hℓa⟩ := hψ σ₀ h0 σa hσa hσa0 hcarda
  have hzero : ∀ ε : ℚ, ∀ x ∈ rationalCone σ, ψ x + ε * starFunction A τ x = ℓa x + ε * l x := by
    intro ε x hx
    rw [(hℓa x (hsub hx)).2.mpr (hσσa hx), hl x hx]
  have hray : ∀ r ∈ (C.cones.biUnion id).filter (fun r => r ∉ σ), ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      (Fans.toRatVec r ∈ rationalCone σ₀ → 0 < ℓa (Fans.toRatVec r) + ε * l (Fans.toRatVec r) -
        ψ (Fans.toRatVec r) - ε * starFunction A τ (Fans.toRatVec r)) := by
    intro r hrT
    rw [Finset.mem_filter, Finset.mem_biUnion] at hrT
    obtain ⟨⟨σr, hσr, hrσr⟩, hrσ⟩ := hrT
    by_cases h0r : Fans.toRatVec r ∈ rationalCone σ₀
    · obtain ⟨hle, hiff⟩ := hℓa _ h0r
      by_cases har : Fans.toRatVec r ∈ rationalCone σa
      · refine ⟨1, one_pos, fun ε hε _ _ => ?_⟩
        have h1 := hiff.mpr har
        have h3 := mul_pos hε (hpos r σr hσr hrσr har hrσ)
        rw [mul_sub] at h3
        linarith
      · have hlt : 0 < ℓa (Fans.toRatVec r) - ψ (Fans.toRatVec r) :=
          sub_pos.mpr (lt_of_le_of_ne hle (fun h => har (hiff.mp h)))
        obtain ⟨ε₀, hε₀, hε⟩ :=
          exists_pos_add_mul_pos (h := l (Fans.toRatVec r) - starFunction A τ (Fans.toRatVec r)) hlt
        refine ⟨ε₀, hε₀, fun ε hε1 hε2 _ => ?_⟩
        have h3 := hε ε hε1 hε2
        rw [mul_sub] at h3
        linarith
    · exact ⟨1, one_pos, fun ε _ _ h => absurd h h0r⟩
  obtain ⟨ε₀, hε₀, hall⟩ := exists_uniform_pos_bound _ _ hray
  refine ⟨ε₀, hε₀, fun ε hε hεle => ⟨ℓa + ε • l, fun x hx => ?_⟩⟩
  obtain ⟨G, hG⟩ : ∃ G : (Fin m → ℚ) → ℚ,
      ∀ y, G y = ℓa y + ε * l y - ψ y - ε * starFunction A τ y := ⟨_, fun _ => rfl⟩
  have happ : (ℓa + ε • l) x = ℓa x + ε * l x := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [happ]
  obtain ⟨σc, hσc, hσc0, hxc, ℓc, hℓc⟩ := exists_linear_on_star_cone hS hcov hψ h0 hx
  obtain ⟨lc, hlc⟩ := starFunction_linear_on_cone hS hσc
  have hgen : ∀ v ∈ σc, 0 ≤ G (Fans.toRatVec v) ∧ (v ∉ σ → 0 < G (Fans.toRatVec v)) := by
    intro v hv
    rw [hG]
    by_cases hvσ : v ∈ σ
    · have h1 := hzero ε _ (cast_mem_cone_of_mem hvσ)
      exact ⟨by linarith, fun h => absurd hvσ h⟩
    · have hvT : v ∈ (C.cones.biUnion id).filter (fun r => r ∉ σ) :=
        Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨σc, hσc, hv⟩, hvσ⟩
      have h1 := hall ε hε hεle v hvT (hσc0 (cast_mem_cone_of_mem hv))
      exact ⟨h1.le, fun _ => h1⟩
  have hL : ∀ y ∈ rationalCone σc, G y = (ℓa + ε • l - ℓc - ε • lc) y := by
    intro y hy
    rw [hG, hℓc y hy, hlc y hy]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  obtain ⟨c, hc, hxeq⟩ : ∃ c : (Fin m → ℤ) → ℚ, (∀ v, 0 ≤ c v) ∧
      x = ∑ v ∈ σc, c v • Fans.toRatVec v := by
    rw [cone_eq_setOf_nonneg_combination] at hxc
    exact hxc
  have hGx : G x = ∑ v ∈ σc, c v * G (Fans.toRatVec v) := by
    rw [hL x hxc, hxeq, map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [map_smul, smul_eq_mul, hL _ (cast_mem_cone_of_mem hv)]
  have hterm : ∀ v ∈ σc, 0 ≤ c v * G (Fans.toRatVec v) := fun v hv => mul_nonneg (hc v) (hgen v hv).1
  have hnn : 0 ≤ G x := hGx ▸ Finset.sum_nonneg hterm
  have hGe := hG x
  refine ⟨by linarith, ⟨fun heq => ?_, fun hxσ => hzero ε x hxσ⟩⟩
  have hG0 : ∑ v ∈ σc, c v * G (Fans.toRatVec v) = 0 := by rw [← hGx]; linarith
  have hzs := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hG0
  rw [hxeq]
  apply sum_mem_cone
  intro v hv
  rcases mul_eq_zero.mp (hzs v hv) with h | h
  · rw [h, zero_smul]
    exact zero_mem_cone σ
  · by_cases hvσ : v ∈ σ
    · exact smul_mem_cone (cast_mem_cone_of_mem hvσ) (hc v)
    · exact absurd h (ne_of_gt ((hgen v hv).2 hvσ))

end Desingularization.WeakFactorization.StarSubdivision
