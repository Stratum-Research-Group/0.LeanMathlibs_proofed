import Desingularization.WeakFactorization.Fans.Cobordism.CoordinateSums
import Desingularization.WeakFactorization.Fans.Cobordism.Hypotheses
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

def pointWithHeight (u : Fin m → ℚ) (y : ℚ) : Fin (m + 1) → ℚ := Fin.snoc (α := fun _ => ℚ) u y

@[simp] theorem projRat_pointWithHeight (u : Fin m → ℚ) (y : ℚ) : projRat (pointWithHeight u y) = u := by
  funext i
  simp [projRat, pointWithHeight, Fin.snoc_castSucc]

@[simp] theorem heightCoord_pointWithHeight (u : Fin m → ℚ) (y : ℚ) : heightCoord (pointWithHeight u y) = y := by
  simp [heightCoord, pointWithHeight, Fin.snoc_last]

theorem projRat_sub (x y : Fin (m + 1) → ℚ) : projRat (x - y) = projRat x - projRat y := rfl
theorem heightCoord_sub (x y : Fin (m + 1) → ℚ) : heightCoord (x - y) = heightCoord x - heightCoord y := rfl

theorem pointWithHeight_projRat_heightCoord (x : Fin (m + 1) → ℚ) : pointWithHeight (projRat x) (heightCoord x) = x := by
  exact ext_projRat_heightCoord (by simp) (by simp)

theorem ext_projRat_heightCoord' {x y : Fin (m + 1) → ℚ} (h1 : projRat x = projRat y) (h2 : heightCoord x = heightCoord y) : x = y := by
  exact ext_projRat_heightCoord h1 h2

theorem toRatVec_liftWithHeight (v : Fin m → ℤ) (h : ℤ) : toRatVec (liftWithHeight v h) = pointWithHeight (toRatVec v) (h : ℚ) := by
  apply ext_projRat_heightCoord <;> simp

@[simp] theorem heightCoord_toRatVec_lowerVertex (v : Fin m → ℤ) : heightCoord (toRatVec (lowerVertex v)) = 0 := by
  rw [heightCoord_toRatVec, lowerVertex_last]
  simp

theorem pointWithHeight_add (u u' : Fin m → ℚ) (y y' : ℚ) : pointWithHeight u y + pointWithHeight u' y' = pointWithHeight (u + u') (y + y') := by
  apply ext_projRat_heightCoord
  · rw [projRat_add]; simp
  · rw [heightCoord_add]; simp

theorem smul_pointWithHeight (t : ℚ) (u : Fin m → ℚ) (y : ℚ) : t • pointWithHeight u y = pointWithHeight (t • u) (t * y) := by
  apply ext_projRat_heightCoord
  · rw [projRat_smul]; simp
  · rw [heightCoord_smul]; simp

theorem toRatVec_ne_zero_of_mem_cones (Δ : RegularFan m) {σ : Finset (Fin m → ℤ)} (hσ : σ ∈ Δ.cones) {v : Fin m → ℤ} (hv : v ∈ σ) :
    toRatVec v ≠ 0 := by
  exact (linearIndependent_of_mem_cones hσ).ne_zero ⟨v, Finset.mem_coe.mpr hv⟩

theorem mem_rays_of_mem_cone_mem {Δ : RegularFan m} {Q : Finset (Fin m → ℤ)} (hQ : Q ∈ Δ.cones) {w : Fin m → ℤ} (hw : w ∈ Q) :
    w ∈ rays Δ := by
  unfold rays
  exact Finset.mem_biUnion.mpr ⟨Q, hQ, hw⟩

theorem sum_smul_toRatVec_eq_sum_ite' {d : ℕ} {s t : Finset (Fin d → ℤ)} (h : s ⊆ t) (c : (Fin d → ℤ) → ℚ) :
    ∑ v ∈ s, c v • toRatVec v = ∑ v ∈ t, (if v ∈ s then c v else 0) • toRatVec v := by
  refine (Finset.sum_congr rfl (fun v hv => ?_)).trans (Finset.sum_subset h (fun v _ hvs => ?_))
  · show c v • toRatVec v = (if v ∈ s then c v else 0) • toRatVec v
    rw [if_pos hv]
  · show (if v ∈ s then c v else 0) • toRatVec v = 0
    rw [if_neg hvs, zero_smul]

noncomputable def maximalRefiningCones (Δ' : RegularFan m) (σ₀ : Finset (Fin m → ℤ)) : Finset (Finset (Fin m → ℤ)) :=
  Δ'.cones.filter (fun Q => rationalCone Q ⊆ rationalCone σ₀ ∧ Q.card = σ₀.card)

private theorem mem_maximalRefiningCones_iff_aux {Δ' : RegularFan m} {σ₀ Q : Finset (Fin m → ℤ)} :
    Q ∈ maximalRefiningCones Δ' σ₀ ↔ Q ∈ Δ'.cones ∧ rationalCone Q ⊆ rationalCone σ₀ ∧ Q.card = σ₀.card := by
  unfold maximalRefiningCones
  rw [Finset.mem_filter]

theorem cone_subset_of_mem_maximalRefiningCones {Δ' : RegularFan m} {σ₀ Q : Finset (Fin m → ℤ)} (hQ : Q ∈ maximalRefiningCones Δ' σ₀) : rationalCone Q ⊆ rationalCone σ₀ := by
  exact (mem_maximalRefiningCones_iff_aux.mp hQ).2.1

theorem mem_cones_of_mem_maximalRefiningCones {Δ' : RegularFan m} {σ₀ Q : Finset (Fin m → ℤ)} (hQ : Q ∈ maximalRefiningCones Δ' σ₀) : Q ∈ Δ'.cones := by
  exact (mem_maximalRefiningCones_iff_aux.mp hQ).1

section
variable {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ} {σ₀ : Finset (Fin m → ℤ)}

theorem exists_linear_majorants_upperHeight (hGC : UpperHeightConcave) (h : CobordismHypotheses Δ₀ Δ' ψ) (hσ₀ : σ₀ ∈ Δ₀.cones) :
    ∃ Gf : Finset (Fin m → ℤ) → (Fin m → ℚ) →ₗ[ℚ] ℚ, ∀ Q ∈ maximalRefiningCones Δ' σ₀, ∀ x ∈ rationalCone σ₀,
      upperHeight Δ₀ Δ' ψ x ≤ Gf Q x ∧ (upperHeight Δ₀ Δ' ψ x = Gf Q x ↔ x ∈ rationalCone Q) := by
  refine ⟨fun Q => if hQ : Q ∈ maximalRefiningCones Δ' σ₀ then
      (hGC Δ₀ Δ' ψ h σ₀ hσ₀ Q (mem_maximalRefiningCones_iff_aux.mp hQ).1
        (mem_maximalRefiningCones_iff_aux.mp hQ).2.1 (mem_maximalRefiningCones_iff_aux.mp hQ).2.2).choose
      else 0, ?_⟩
  intro Q hQ x hx
  dsimp only
  rw [dif_pos hQ]
  exact (hGC Δ₀ Δ' ψ h σ₀ hσ₀ Q (mem_maximalRefiningCones_iff_aux.mp hQ).1
    (mem_maximalRefiningCones_iff_aux.mp hQ).2.1 (mem_maximalRefiningCones_iff_aux.mp hQ).2.2).choose_spec x hx

theorem exists_maximalRefiningCone_mem (hFC : RefinementCoversCones) (h : CobordismHypotheses Δ₀ Δ' ψ) (hσ₀ : σ₀ ∈ Δ₀.cones) {x : Fin m → ℚ}
    (hx : x ∈ rationalCone σ₀) : ∃ Q ∈ maximalRefiningCones Δ' σ₀, x ∈ rationalCone Q := by
  obtain ⟨σ, hσ, hsub, hcard, hxσ⟩ := hFC Δ₀ Δ' h.1 σ₀ hσ₀ x hx
  exact ⟨σ, mem_maximalRefiningCones_iff_aux.mpr ⟨hσ, hsub, hcard⟩, hxσ⟩

theorem upperHeight_sum_smul_of_maximal (hGC : UpperHeightConcave) (h : CobordismHypotheses Δ₀ Δ' ψ) (hσ₀ : σ₀ ∈ Δ₀.cones) {Q : Finset (Fin m → ℤ)}
    (hQ : Q ∈ maximalRefiningCones Δ' σ₀) (d : (Fin m → ℤ) → ℚ) (hd : ∀ w, 0 ≤ d w) :
    upperHeight Δ₀ Δ' ψ (∑ w ∈ Q, d w • toRatVec w) = ∑ w ∈ Q, d w * upperHeight Δ₀ Δ' ψ (toRatVec w) := by
  obtain ⟨Gf, hGf⟩ := exists_linear_majorants_upperHeight hGC h hσ₀
  have hQ' := mem_maximalRefiningCones_iff_aux.mp hQ
  have key : ∀ y ∈ rationalCone Q, upperHeight Δ₀ Δ' ψ y = Gf Q y := fun y hy =>
    ((hGf Q hQ y (hQ'.2.1 hy)).2).mpr hy
  have hx : ∑ w ∈ Q, d w • toRatVec w ∈ rationalCone Q := mem_cone_iff.mpr ⟨d, hd, rfl⟩
  rw [key _ hx, map_sum]
  refine Finset.sum_congr rfl (fun w hw => ?_)
  rw [map_smul, smul_eq_mul, key _ (toRatVec_mem_cone hw)]

theorem exists_maximalRefiningCone_superset (hFC : RefinementCoversCones) (h : CobordismHypotheses Δ₀ Δ' ψ) (hσ₀ : σ₀ ∈ Δ₀.cones) {Q : Finset (Fin m → ℤ)}
    (hQ : Q ∈ Δ'.cones) (hQs : rationalCone Q ⊆ rationalCone σ₀) : ∃ Q' ∈ maximalRefiningCones Δ' σ₀, Q ⊆ Q' := by
  have hxQ : (∑ w ∈ Q, (1 : ℚ) • toRatVec w) ∈ rationalCone Q :=
    mem_cone_iff.mpr ⟨fun _ => 1, fun _ => zero_le_one, rfl⟩
  obtain ⟨Q', hQ', hxQ'⟩ := exists_maximalRefiningCone_mem hFC h hσ₀ (hQs hxQ)
  refine ⟨Q', hQ', ?_⟩
  have hQ'c := (mem_maximalRefiningCones_iff_aux.mp hQ').1
  have hint : (∑ w ∈ Q, (1 : ℚ) • toRatVec w) ∈ rationalCone (Q ∩ Q') := by
    rw [← Δ'.cone_inter Q hQ Q' hQ'c]
    exact ⟨hxQ, hxQ'⟩
  obtain ⟨c, -, hc⟩ := mem_cone_iff.mp hint
  rw [sum_smul_toRatVec_eq_sum_ite' Finset.inter_subset_left c] at hc
  have heq := coeffs_eq_of_linearIndependent (c := fun _ => (1 : ℚ))
    (c' := fun w => if w ∈ Q ∩ Q' then c w else 0) (linearIndependent_of_mem_cones hQ) hc
  intro w hw
  by_contra hw'
  have hnot : w ∉ Q ∩ Q' := fun hm => hw' (Finset.mem_inter.mp hm).2
  have h1 := heq w hw
  rw [if_neg hnot] at h1
  exact one_ne_zero h1

theorem upperHeight_sum_smul (hFC : RefinementCoversCones) (hGC : UpperHeightConcave) (h : CobordismHypotheses Δ₀ Δ' ψ) (hσ₀ : σ₀ ∈ Δ₀.cones)
    {Q : Finset (Fin m → ℤ)} (hQ : Q ∈ Δ'.cones) (hQs : rationalCone Q ⊆ rationalCone σ₀) (d : (Fin m → ℤ) → ℚ)
    (hd : ∀ w, 0 ≤ d w) : upperHeight Δ₀ Δ' ψ (∑ w ∈ Q, d w • toRatVec w) = ∑ w ∈ Q, d w * upperHeight Δ₀ Δ' ψ (toRatVec w) := by
  obtain ⟨Q', hQ', hQQ'⟩ := exists_maximalRefiningCone_superset hFC h hσ₀ hQ hQs
  rw [sum_smul_toRatVec_eq_sum_ite' hQQ' d,
    upperHeight_sum_smul_of_maximal hGC h hσ₀ hQ' (fun w => if w ∈ Q then d w else 0)
      (fun w => by split_ifs; exacts [hd w, le_rfl])]
  symm
  refine (Finset.sum_congr rfl (fun w hw => ?_)).trans (Finset.sum_subset hQQ' (fun w _ hw => ?_))
  · show d w * upperHeight Δ₀ Δ' ψ (toRatVec w) = (if w ∈ Q then d w else 0) * upperHeight Δ₀ Δ' ψ (toRatVec w)
    rw [if_pos hw]
  · show (if w ∈ Q then d w else 0) * upperHeight Δ₀ Δ' ψ (toRatVec w) = 0
    rw [if_neg hw, zero_mul]

theorem upperHeight_sum_smul' (hFC : RefinementCoversCones) (hGC : UpperHeightConcave) (h : CobordismHypotheses Δ₀ Δ' ψ)
    {Q : Finset (Fin m → ℤ)} (hQ : Q ∈ Δ'.cones) (d : (Fin m → ℤ) → ℚ)
    (hd : ∀ w, 0 ≤ d w) : upperHeight Δ₀ Δ' ψ (∑ w ∈ Q, d w • toRatVec w) = ∑ w ∈ Q, d w * upperHeight Δ₀ Δ' ψ (toRatVec w) := by
  obtain ⟨σ₁, hσ₁, hsub⟩ := h.1.2 Q hQ
  exact upperHeight_sum_smul hFC hGC h hσ₁ hQ hsub d hd

theorem upperHeight_ray_pos (hGI : UpperHeightIntegralOnRays) (h : CobordismHypotheses Δ₀ Δ' ψ) {w : Fin m → ℤ} (hw : w ∈ rays Δ') :
    0 < upperHeight Δ₀ Δ' ψ (toRatVec w) := by
  obtain ⟨h1, h2⟩ := hGI Δ₀ Δ' ψ h w hw
  rw [h1]
  exact_mod_cast h2

theorem toRatVec_upperVertex (hGI : UpperHeightIntegralOnRays) (h : CobordismHypotheses Δ₀ Δ' ψ) {w : Fin m → ℤ} (hw : w ∈ rays Δ') :
    toRatVec (upperVertex Δ₀ Δ' ψ w) = pointWithHeight (toRatVec w) (upperHeight Δ₀ Δ' ψ (toRatVec w)) := by
  simp only [upperVertex]
  rw [toRatVec_liftWithHeight, (hGI Δ₀ Δ' ψ h w hw).1]

theorem upperHeight_nonneg (hFC : RefinementCoversCones) (hGC : UpperHeightConcave) (hGI : UpperHeightIntegralOnRays) (h : CobordismHypotheses Δ₀ Δ' ψ)
    (hσ₀ : σ₀ ∈ Δ₀.cones) {x : Fin m → ℚ} (hx : x ∈ rationalCone σ₀) : 0 ≤ upperHeight Δ₀ Δ' ψ x := by
  obtain ⟨Q, hQ, hxQ⟩ := exists_maximalRefiningCone_mem hFC h hσ₀ hx
  obtain ⟨c, hc0, hc⟩ := mem_cone_iff.mp hxQ
  rw [hc, upperHeight_sum_smul_of_maximal hGC h hσ₀ hQ c hc0]
  exact Finset.sum_nonneg (fun w hw => mul_nonneg (hc0 w) (upperHeight_ray_pos hGI h
    (mem_rays_of_mem_cone_mem (mem_maximalRefiningCones_iff_aux.mp hQ).1 hw)).le)

theorem upperHeight_zero (hFC : RefinementCoversCones) (hGC : UpperHeightConcave) (h : CobordismHypotheses Δ₀ Δ' ψ) (hσ₀ : σ₀ ∈ Δ₀.cones) :
    upperHeight Δ₀ Δ' ψ 0 = 0 := by
  obtain ⟨Q, hQ, -⟩ := exists_maximalRefiningCone_mem hFC h hσ₀ (zero_mem_cone σ₀)
  have h0 := upperHeight_sum_smul_of_maximal hGC h hσ₀ hQ (fun _ => 0) (fun _ => le_rfl)
  simpa using h0

theorem upperHeight_pos_of_mem_cone (hFC : RefinementCoversCones) (hGC : UpperHeightConcave) (hGI : UpperHeightIntegralOnRays) (h : CobordismHypotheses Δ₀ Δ' ψ)
    (hσ₀ : σ₀ ∈ Δ₀.cones) {v : Fin m → ℤ} (hv : v ∈ σ₀) : 0 < upperHeight Δ₀ Δ' ψ (toRatVec v) := by
  obtain ⟨Q, hQ, hxQ⟩ := exists_maximalRefiningCone_mem hFC h hσ₀ (toRatVec_mem_cone hv)
  obtain ⟨c, hc0, hc⟩ := mem_cone_iff.mp hxQ
  have hpos : ∀ w ∈ Q, 0 < upperHeight Δ₀ Δ' ψ (toRatVec w) := fun w hw =>
    upperHeight_ray_pos hGI h (mem_rays_of_mem_cone_mem (mem_maximalRefiningCones_iff_aux.mp hQ).1 hw)
  have hnn : ∀ w ∈ Q, 0 ≤ c w * upperHeight Δ₀ Δ' ψ (toRatVec w) := fun w hw =>
    mul_nonneg (hc0 w) (hpos w hw).le
  rw [hc, upperHeight_sum_smul_of_maximal hGC h hσ₀ hQ c hc0]
  by_contra hlt
  have hle := not_lt.mp hlt
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hle (Finset.sum_nonneg hnn))
  have hcz : ∀ w ∈ Q, c w = 0 := fun w hw => by
    rcases mul_eq_zero.mp (hzero w hw) with h0 | h0
    · exact h0
    · exact absurd h0 (hpos w hw).ne'
  apply toRatVec_ne_zero_of_mem_cones Δ₀ hσ₀ hv
  rw [hc]
  exact Finset.sum_eq_zero (fun w hw => by rw [hcz w hw, zero_smul])

theorem sum_mul_upperHeight_le (hFC : RefinementCoversCones) (hGC : UpperHeightConcave) (h : CobordismHypotheses Δ₀ Δ' ψ) (hσ₀ : σ₀ ∈ Δ₀.cones)
    {ι : Type*} (s : Finset ι) (c : ι → ℚ) (z : ι → Fin m → ℚ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hz : ∀ i ∈ s, z i ∈ rationalCone σ₀) :
    ∑ i ∈ s, c i * upperHeight Δ₀ Δ' ψ (z i) ≤ upperHeight Δ₀ Δ' ψ (∑ i ∈ s, c i • z i) := by
  obtain ⟨Gf, hGf⟩ := exists_linear_majorants_upperHeight hGC h hσ₀
  have hy : ∑ i ∈ s, c i • z i ∈ rationalCone σ₀ :=
    sum_mem_cone s _ (fun i hi => smul_mem_cone (hc i hi) (hz i hi))
  obtain ⟨Q, hQ, hyQ⟩ := exists_maximalRefiningCone_mem hFC h hσ₀ hy
  rw [((hGf Q hQ _ hy).2).mpr hyQ, map_sum]
  refine Finset.sum_le_sum (fun i hi => ?_)
  rw [map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hGf Q hQ (z i) (hz i hi)).1 (hc i hi)

theorem admissibleFacePair_mem_cobordismCones {σ₀ P Q : Finset (Fin m → ℤ)} (hg : AdmissibleFacePair Δ₀ Δ' σ₀ P Q) :
    P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ) ∈ cobordismCones Δ₀ Δ' ψ := by
  unfold cobordismCones
  rw [Finset.mem_image]
  refine ⟨(σ₀, P, Q), ?_, rfl⟩
  rw [Finset.mem_filter]
  refine ⟨?_, hg⟩
  obtain ⟨hσ₀, hP, hQ, -, -⟩ := hg
  refine Finset.mem_product.mpr ⟨hσ₀, Finset.mem_product.mpr ⟨?_, hQ⟩⟩
  rw [Finset.mem_powerset]
  exact fun p hp => mem_rays_of_mem_cone_mem hσ₀ (hP hp)

theorem mem_cobordismCones_iff'' {σ : Finset (Fin (m + 1) → ℤ)} :
    σ ∈ cobordismCones Δ₀ Δ' ψ ↔ ∃ σ₀ P Q, AdmissibleFacePair Δ₀ Δ' σ₀ P Q ∧ σ = P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ) := by
  constructor
  · intro hσ
    unfold cobordismCones at hσ
    obtain ⟨⟨σ₀, P, Q⟩, hmem, hEq⟩ := Finset.mem_image.mp hσ
    exact ⟨σ₀, P, Q, (Finset.mem_filter.mp hmem).2, hEq.symm⟩
  · rintro ⟨σ₀, P, Q, hg, rfl⟩
    exact admissibleFacePair_mem_cobordismCones hg

end

end Desingularization.WeakFactorization.Fans.Cobordism
