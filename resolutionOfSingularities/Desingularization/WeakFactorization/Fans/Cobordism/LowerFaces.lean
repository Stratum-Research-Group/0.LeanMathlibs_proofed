import Desingularization.WeakFactorization.Fans.Cobordism.PointsWithHeight
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ} {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ}

private theorem zero_mem_rationalCone_lf {d : ℕ} (s : Finset (Fin d → ℤ)) : (0 : Fin d → ℚ) ∈ rationalCone s :=
  ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

private theorem rationalCone_empty_subset_lf {d : ℕ} (s : Finset (Fin d → ℤ)) :
    rationalCone (∅ : Finset (Fin d → ℤ)) ⊆ rationalCone s := by
  rintro x ⟨c, -, rfl⟩
  simpa using zero_mem_rationalCone_lf s

private theorem toRatVec_mem_rationalCone_lf {d : ℕ} {s : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (hv : v ∈ s) :
    toRatVec v ∈ rationalCone s := by
  refine ⟨fun u => if u = v then 1 else 0, fun u => by dsimp only; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu]) (fun h => absurd hv h)]
  funext i
  simp [toRatVec]

theorem empty_mem_cones_of_cobordismHypotheses (h : CobordismHypotheses Δ₀ Δ' ψ) {P : Finset (Fin m → ℤ)} (hP : P ∈ Δ₀.cones) : ∅ ∈ Δ'.cones := by
  have h0 : (0 : Fin m → ℚ) ∈ Δ₀.support := Set.mem_iUnion₂.mpr ⟨P, hP, zero_mem_rationalCone_lf P⟩
  rw [← h.1.1] at h0
  obtain ⟨σ', hσ', -⟩ := Set.mem_iUnion₂.mp h0
  exact Δ'.face_mem σ' hσ' ∅ (Finset.empty_subset _)

theorem admissibleFacePair_self_empty (h : CobordismHypotheses Δ₀ Δ' ψ) {P : Finset (Fin m → ℤ)} (hP : P ∈ Δ₀.cones) : AdmissibleFacePair Δ₀ Δ' P P ∅ := by
  exact ⟨hP, subset_rfl, empty_mem_cones_of_cobordismHypotheses h hP, rationalCone_empty_subset_lf _,
    fun _ _ => rationalCone_empty_subset_lf _⟩

theorem image_lowerVertex_mem_cobordismCones (h : CobordismHypotheses Δ₀ Δ' ψ) {P : Finset (Fin m → ℤ)} (hP : P ∈ Δ₀.cones) :
    P.image lowerVertex ∈ cobordismCones Δ₀ Δ' ψ := by
  have hmem := admissibleFacePair_mem_cobordismCones (ψ := ψ) (admissibleFacePair_self_empty h hP)
  simpa using hmem

theorem heightCoord_eq_zero_of_mem_lower_cone {P : Finset (Fin m → ℤ)} {x : Fin (m + 1) → ℚ} (hx : x ∈ rationalCone (P.image lowerVertex)) :
    heightCoord x = 0 := by
  obtain ⟨c, -, rfl⟩ := hx
  unfold heightCoord
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro v hv
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hv
  simp [lowerVertex, liftWithHeight]

theorem lowerFacesCharacterization_of (hSC : SupportCharacterization) (hGI : UpperHeightIntegralOnRays) : LowerFacesCharacterization := by
  unfold LowerFacesCharacterization
  intro m Δ₀ Δ' ψ h S hS σ
  have hnonneg : ∀ y ∈ S.support, 0 ≤ heightCoord y := fun y hy => ((hSC Δ₀ Δ' ψ h S hS y).mp hy).2.1
  have hvert : ∀ t : ℚ, heightCoord (t • vertical : Fin (m + 1) → ℚ) = t := by
    intro t; simp [heightCoord, vertical]
  have hvproj : ∀ t : ℚ, projRat (t • vertical : Fin (m + 1) → ℚ) = 0 := by
    intro t; funext i; simp [projRat, vertical, Fin.castSucc_ne_last]
  constructor
  · rintro ⟨hσS, hlow⟩
    rw [hS] at hσS
    obtain ⟨σ₀, P, Q, hadm, rfl⟩ := mem_cobordismCones_iff''.mp hσS
    obtain ⟨hσ₀, hPσ₀, hQ, hQσ₀, -⟩ := hadm
    have hQe : Q = ∅ := by
      by_contra hne
      obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hwr : w ∈ rays Δ' := mem_rays_of_mem_cone_mem hQ hw
      have hxσ : toRatVec (upperVertex Δ₀ Δ' ψ w) ∈
          rationalCone (P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ)) :=
        toRatVec_mem_rationalCone_lf (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))
      obtain ⟨ε, hε, hno⟩ := hlow _ hxσ
      have hH : 0 < upperHeight Δ₀ Δ' ψ (toRatVec w) := upperHeight_ray_pos hGI h hwr
      have hmin : 0 < min ε (upperHeight Δ₀ Δ' ψ (toRatVec w)) := lt_min hε hH
      have hle1 := min_le_left ε (upperHeight Δ₀ Δ' ψ (toRatVec w))
      have hle2 := min_le_right ε (upperHeight Δ₀ Δ' ψ (toRatVec w))
      have ht0 : 0 < min ε (upperHeight Δ₀ Δ' ψ (toRatVec w)) / 2 := by linarith
      have htε : min ε (upperHeight Δ₀ Δ' ψ (toRatVec w)) / 2 < ε := by linarith
      apply hno _ ht0 htε
      rw [hSC Δ₀ Δ' ψ h S hS, toRatVec_upperVertex hGI h hwr, projRat_sub, heightCoord_sub,
        projRat_pointWithHeight, heightCoord_pointWithHeight, hvproj, hvert, sub_zero]
      refine ⟨Set.mem_iUnion₂.mpr ⟨σ₀, hσ₀, hQσ₀ (toRatVec_mem_rationalCone_lf hw)⟩, ?_, ?_⟩
      · linarith
      · linarith
    subst hQe
    exact ⟨P, Δ₀.face_mem σ₀ hσ₀ P hPσ₀, by simp⟩
  · rintro ⟨P, hP, rfl⟩
    refine ⟨by rw [hS]; exact image_lowerVertex_mem_cobordismCones h hP, fun x hx => ⟨1, one_pos, fun t ht0 _ hmem => ?_⟩⟩
    have hy := hnonneg _ hmem
    rw [heightCoord_sub, heightCoord_eq_zero_of_mem_lower_cone hx, hvert] at hy
    linarith

end Desingularization.WeakFactorization.Fans.Cobordism
