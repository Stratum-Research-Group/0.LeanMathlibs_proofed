import Desingularization.WeakFactorization.Fans.Cobordism.CoordinateSums
import Desingularization.WeakFactorization.Fans.Cobordism.Faces
import Desingularization.WeakFactorization.Fans.Covering.FullCones
import Desingularization.WeakFactorization.Fans.Cobordism.UpperHeight
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

theorem linearIndependent_toRatVec_of_coeffs {d : ℕ} {s : Finset (Fin d → ℤ)}
    (h : ∀ c : (Fin d → ℤ) → ℚ, ∑ u ∈ s, c u • toRatVec u = 0 → ∀ u ∈ s, c u = 0) :
    LinearIndependent ℚ (fun v : (s : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  set c : (Fin d → ℤ) → ℚ := fun u => if hu : u ∈ s then g ⟨u, hu⟩ else 0 with hc
  have hsum : ∑ u ∈ s, c u • toRatVec u = 0 := by
    rw [← hg, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    simp only [hc, dif_pos u.2]
    rfl
  have := h c hsum i.1 i.2
  simpa [hc, dif_pos i.2] using this

theorem linearMap_eq_zero_of_mem_cone {d : ℕ} (φ : (Fin d → ℚ) →ₗ[ℚ] ℚ) {ρ : Finset (Fin d → ℤ)}
    (h : ∀ u ∈ ρ, φ (toRatVec u) = 0) {x : Fin d → ℚ} (hx : x ∈ rationalCone ρ) : φ x = 0 := by
  obtain ⟨c, -, rfl⟩ := mem_cone_iff.1 hx
  rw [map_sum]
  exact Finset.sum_eq_zero (fun u hu => by rw [map_smul, h u hu, smul_zero])

theorem exists_coordinate_functional {Δ : RegularFan m} {τ : Finset (Fin m → ℤ)} (hτ : τ ∈ Δ.cones) {v : Fin m → ℤ} (hv : v ∈ τ) :
    ∃ φ : (Fin m → ℚ) →ₗ[ℚ] ℚ, φ (toRatVec v) = 1 ∧ ∀ u ∈ τ, u ≠ v → φ (toRatVec u) = 0 := by
  obtain ⟨b, B, hsub, hB, hB'⟩ := exists_basis_of_mem_cones hτ
  obtain ⟨i, rfl⟩ := hsub hv
  refine ⟨B.coord i, ?_, ?_⟩
  · rw [Module.Basis.coord_apply, basis_repr_toRatVec_basis b B hB' i i, if_pos rfl]
  · intro u hu hne
    obtain ⟨j, rfl⟩ := hsub hu
    rw [Module.Basis.coord_apply, basis_repr_toRatVec_basis b B hB' j i, if_neg]
    rintro rfl
    exact hne rfl

theorem upperHeight_pos_of_mem_cone' (hgi : UpperHeightIntegralOnRays) (hgc : UpperHeightConcave) (hfc : RefinementCoversCones) {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ}
    (hyp : CobordismHypotheses Δ₀ Δ' ψ) {τ : Finset (Fin m → ℤ)} (hτ : τ ∈ Δ₀.cones) {p : Fin m → ℤ} (hp : p ∈ τ) :
    0 < upperHeight Δ₀ Δ' ψ (toRatVec p) := by
  obtain ⟨σ, hσ, hsub, hcard, hpσ⟩ := hfc Δ₀ Δ' hyp.1 τ hτ (toRatVec p) (toRatVec_mem_cone hp)
  obtain ⟨G, hG⟩ := hgc Δ₀ Δ' ψ hyp τ hτ σ hσ hsub hcard
  obtain ⟨c, hc0, hcx⟩ := mem_cone_iff.1 hpσ
  have hw : ∀ w ∈ σ, upperHeight Δ₀ Δ' ψ (toRatVec w) = G (toRatVec w) :=
    fun w hw => ((hG _ (hsub (toRatVec_mem_cone hw))).2).2 (toRatVec_mem_cone hw)
  have hpos : ∀ w ∈ σ, 0 < upperHeight Δ₀ Δ' ψ (toRatVec w) := by
    intro w hw'
    obtain ⟨h1, h2⟩ := hgi Δ₀ Δ' ψ hyp w (subset_rays_of_mem_cones hσ hw')
    rw [h1]
    exact_mod_cast h2
  have hval : upperHeight Δ₀ Δ' ψ (toRatVec p) = ∑ w ∈ σ, c w * upperHeight Δ₀ Δ' ψ (toRatVec w) := by
    rw [((hG _ (hsub hpσ)).2).2 hpσ, hcx, map_sum]
    refine Finset.sum_congr rfl (fun w hw' => ?_)
    rw [map_smul, smul_eq_mul, hw w hw']
  rw [hval]
  obtain ⟨φ, hφ1, -⟩ := exists_coordinate_functional hτ hp
  have hne : ∃ w ∈ σ, c w ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    have : toRatVec p = 0 := by
      rw [hcx]
      exact Finset.sum_eq_zero (fun w hw' => by rw [hall w hw', zero_smul])
    rw [this, map_zero] at hφ1
    exact zero_ne_one hφ1
  obtain ⟨w, hwσ, hcw⟩ := hne
  exact Finset.sum_pos' (fun u hu => mul_nonneg (hc0 u) (hpos u hu).le)
    ⟨w, hwσ, mul_pos (lt_of_le_of_ne (hc0 w) (Ne.symm hcw)) (hpos w hwσ)⟩

theorem coeffs_eq_zero_of_admissibleFacePair (hgi : UpperHeightIntegralOnRays) (hgc : UpperHeightConcave) (hfc : RefinementCoversCones) {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ}
    (hyp : CobordismHypotheses Δ₀ Δ' ψ) {σ₀ P Q : Finset (Fin m → ℤ)} (hg : AdmissibleFacePair Δ₀ Δ' σ₀ P Q) (a c : (Fin m → ℤ) → ℚ)
    (E1 : ∑ v ∈ P, a v • toRatVec v + ∑ w ∈ Q, c w • toRatVec w = 0)
    (E2 : ∑ w ∈ Q, c w * upperHeight Δ₀ Δ' ψ (toRatVec w) = 0) : (∀ v ∈ P, a v = 0) ∧ ∀ w ∈ Q, c w = 0 := by
  obtain ⟨hσ₀, hPσ, hQ, hQσ, hlex⟩ := hg
  have hQli := linearIndependent_of_mem_cones hQ
  
  obtain ⟨R, hR, hRσ, hRcard, hxR⟩ := hfc Δ₀ Δ' hyp.1 σ₀ hσ₀ (∑ w ∈ Q, (1 : ℚ) • toRatVec w)
    (hQσ (sum_mem_cone Q _ (fun w hw => smul_mem_cone zero_le_one (toRatVec_mem_cone hw))))
  have hQR : Q ⊆ R := by
    intro w hw
    have hx : (∑ w ∈ Q, (1 : ℚ) • toRatVec w) ∈ rationalCone (R ∩ Q) := by
      rw [← Δ'.cone_inter R hR Q hQ]
      exact ⟨hxR, sum_mem_cone Q _ (fun w hw => smul_mem_cone zero_le_one (toRatVec_mem_cone hw))⟩
    obtain ⟨e, -, he⟩ := mem_cone_iff.1 hx
    rw [Finset.inter_comm, ← sum_ite_mem_smul_toRatVec Q R e] at he
    have := coeffs_eq_of_linearIndependent hQli he w hw
    by_contra hwR
    rw [if_neg hwR] at this
    exact one_ne_zero this
  obtain ⟨G, hG⟩ := hgc Δ₀ Δ' ψ hyp σ₀ hσ₀ R hR hRσ hRcard
  have hGQ : ∀ w ∈ Q, upperHeight Δ₀ Δ' ψ (toRatVec w) = G (toRatVec w) := fun w hw =>
    ((hG _ (hRσ (toRatVec_mem_cone (hQR hw)))).2).2 (toRatVec_mem_cone (hQR hw))
  have hGc : ∑ w ∈ Q, c w • G (toRatVec w) = 0 := by
    rw [← E2]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [smul_eq_mul, hGQ w hw]
  have hGE : ∑ v ∈ P, a v • G (toRatVec v) = 0 := by
    have := congrArg G E1
    rw [map_add, map_sum, map_sum, map_zero] at this
    simp only [map_smul] at this
    rw [hGc, add_zero] at this
    exact this
  have hP : ∀ v ∈ P, a v = 0 := by
    rcases P.eq_empty_or_nonempty with rfl | hne
    · intro v hv; simp at hv
    obtain ⟨p, hpP, hpmax⟩ := Finset.exists_max_image P toLex hne
    
    have hother : ∀ v ∈ P, v ≠ p → a v = 0 := by
      intro v hv hvp
      obtain ⟨φ, hφ1, hφ0⟩ := exists_coordinate_functional hσ₀ (hPσ hv)
      have hφQ : ∀ w ∈ Q, φ (toRatVec w) = 0 := by
        intro w hw
        refine linearMap_eq_zero_of_mem_cone φ (ρ := lexAbove σ₀ p) ?_ (hlex p hpP (toRatVec_mem_cone hw))
        intro u hu
        simp only [lexAbove, Finset.mem_filter] at hu
        refine hφ0 u hu.1 ?_
        rintro rfl
        exact hvp (toLex.injective (le_antisymm (hpmax u hv) hu.2))
      have := congrArg φ E1
      rw [map_add, map_sum, map_sum, map_zero] at this
      simp only [map_smul] at this
      have hQs : ∑ x ∈ Q, c x • φ (toRatVec x) = 0 :=
        Finset.sum_eq_zero (fun w hw => by rw [hφQ w hw, smul_zero])
      rw [hQs, add_zero,
        Finset.sum_eq_single v (fun u hu huv => by rw [hφ0 u (hPσ hu) huv, smul_zero]) (fun h => absurd hv h),
        hφ1, smul_eq_mul, mul_one] at this
      exact this
    have hp0 : a p = 0 := by
      rw [Finset.sum_eq_single p (fun u hu hup => by rw [hother u hu hup, zero_smul]) (fun h => absurd hpP h),
        smul_eq_mul] at hGE
      have hpos : 0 < G (toRatVec p) :=
        lt_of_lt_of_le (upperHeight_pos_of_mem_cone' hgi hgc hfc hyp hσ₀ (hPσ hpP))
          (hG _ (toRatVec_mem_cone (hPσ hpP))).1
      rcases mul_eq_zero.1 hGE with h | h
      · exact h
      · exact absurd h hpos.ne'
    intro v hv
    by_cases hvp : v = p
    · rw [hvp]; exact hp0
    · exact hother v hv hvp
  refine ⟨hP, ?_⟩
  have hQ0 : ∑ w ∈ Q, c w • toRatVec w = ∑ w ∈ Q, (0 : (Fin m → ℤ) → ℚ) w • toRatVec w := by
    rw [Finset.sum_eq_zero (fun v hv => by rw [hP v hv, zero_smul]), zero_add] at E1
    rw [E1]
    simp
  exact fun w hw => coeffs_eq_of_linearIndependent hQli hQ0 w hw

theorem cobordismConesLinearIndependent_of (hgi : UpperHeightIntegralOnRays) (hgc : UpperHeightConcave) (hfc : RefinementCoversCones) : CobordismConesLinearIndependent := by
  intro m Δ₀ Δ' ψ hyp σ hσ
  obtain ⟨σ₀, P, Q, hg, rfl⟩ := mem_cobordismCones_iff.1 hσ
  apply linearIndependent_toRatVec_of_coeffs
  intro c hc
  have hQrays : ∀ w ∈ Q, w ∈ rays Δ' := fun w hw => subset_rays_of_mem_cones hg.2.2.1 hw
  have hdisj : Disjoint (P.image lowerVertex) (Q.image (upperVertex Δ₀ Δ' ψ)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨w, hw, hvw⟩ := Finset.mem_image.1 hz'
    have h1 := congrFun hvw (Fin.last m)
    rw [upperVertex_last, lowerVertex_last] at h1
    exact (hgi Δ₀ Δ' ψ hyp w (hQrays w hw)).2.ne' h1
  rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => lowerVertex_injective h),
    Finset.sum_image (fun x _ y _ h => upperVertex_injective Δ₀ Δ' ψ h)] at hc
  have E1 := congrArg (projRatLinearMap (m := m)) hc
  have E2 := congrArg (heightCoordLinearMap (m := m)) hc
  rw [map_add, map_sum, map_sum, map_zero] at E1 E2
  simp only [map_smul, projRatLinearMap_apply, projRat_toRatVec, projInt_lowerVertex,
    projInt_upperVertex] at E1
  simp only [map_smul, heightCoordLinearMap_apply, heightCoord_toRatVec, lowerVertex_last,
    upperVertex_last, Int.cast_zero, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add] at E2
  have E2' : ∑ w ∈ Q, c (upperVertex Δ₀ Δ' ψ w) * upperHeight Δ₀ Δ' ψ (toRatVec w) = 0 := by
    rw [← E2]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [(hgi Δ₀ Δ' ψ hyp w (hQrays w hw)).1]
  obtain ⟨hP, hQ⟩ := coeffs_eq_zero_of_admissibleFacePair hgi hgc hfc hyp hg
    (fun v => c (lowerVertex v)) (fun w => c (upperVertex Δ₀ Δ' ψ w)) E1 E2'
  intro u hu
  rcases Finset.mem_union.1 hu with h | h
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
    exact hP v hv
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
    exact hQ w hw

theorem refinementCoversCones : RefinementCoversCones := by
  exact fun _ _ hA _ hσ₀ _ hx => Covering.exists_cone_of_refines hA hσ₀ hx

theorem cobordismConesLinearIndependent : CobordismConesLinearIndependent := by
  exact cobordismConesLinearIndependent_of upperHeightIntegralOnRays upperHeightConcave refinementCoversCones

end Desingularization.WeakFactorization.Fans.Cobordism
