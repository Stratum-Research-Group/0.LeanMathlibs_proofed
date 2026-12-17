import Desingularization.WeakFactorization.Fans.Cobordism.UpperFaces
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ} {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ}

theorem primitivePart_of_isPrimitive {v : Fin m → ℤ} (hv : IsPrimitive v) : primitivePart v = v := by
  funext i
  simp only [primitivePart]
  rw [show Finset.univ.gcd v = 1 from hv, Int.ediv_one]

theorem projImage_image_of_section {s : Finset (Fin m → ℤ)} (hs : ∀ v ∈ s, IsPrimitive v) (f : (Fin m → ℤ) → Fin (m + 1) → ℤ)
    (hf : ∀ v, projInt (f v) = v) : projImage (s.image f) = s := by
  unfold projImage
  rw [Finset.image_image]
  have hEq : Set.EqOn ((fun v => primitivePart (projInt v)) ∘ f) (fun v => v) (s : Set (Fin m → ℤ)) := by
    intro v hv
    simp only [Function.comp, hf]
    exact primitivePart_of_isPrimitive (hs v (Finset.mem_coe.1 hv))
  rw [Finset.image_congr hEq, Finset.image_id']

theorem projectionIndependent_image {s : Finset (Fin m → ℤ)}
    (hs : LinearIndependent ℚ (fun v : (s : Set (Fin m → ℤ)) => toRatVec (v : Fin m → ℤ)))
    (f : (Fin m → ℤ) → Fin (m + 1) → ℤ) (hf : ∀ v, projInt (f v) = v) : ProjectionIndependent (s.image f) := by
  unfold ProjectionIndependent
  have hmem : ∀ p ∈ s.image f, projInt p ∈ s := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    rw [hf]
    exact hv
  let g : ((s.image f : Finset (Fin (m + 1) → ℤ)) : Set (Fin (m + 1) → ℤ)) → (s : Set (Fin m → ℤ)) :=
    fun p => ⟨projInt p.1, Finset.mem_coe.2 (hmem p.1 (Finset.mem_coe.1 p.2))⟩
  have hg : Function.Injective g := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    have h' : projInt (f v) = projInt (f w) := congrArg Subtype.val h
    rw [hf, hf] at h'
    subst h'
    rfl
  exact hs.comp g hg

theorem functional_projRat_pos_of_mem_admissible {σ₀ P Q : Finset (Fin m → ℤ)} (hg : AdmissibleFacePair Δ₀ Δ' σ₀ P Q) {L : (Fin m → ℚ) →ₗ[ℚ] ℚ}
    (hL1 : ∀ v ∈ σ₀, L (toRatVec v) = 1) {p : Fin (m + 1) → ℤ} (hp : p ∈ P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ)) :
    0 < L (projRat (toRatVec p)) := by
  obtain ⟨_, hPσ, hQ, hQσ, -⟩ := hg
  rcases Finset.mem_union.1 hp with hp | hp
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    have e : projRat (toRatVec (lowerVertex v)) = toRatVec v := by
      show projRat (toRatVec (liftWithHeight v 0)) = toRatVec v
      rw [projRat_toRatVec, projInt_liftWithHeight]
    rw [e, hL1 v (hPσ hv)]
    exact one_pos
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    have e : projRat (toRatVec (upperVertex Δ₀ Δ' ψ w)) = toRatVec w := by
      rw [projRat_toRatVec, projInt_upperVertex]
    rw [e]
    have hw0 : toRatVec w ≠ 0 := toRatVec_ne_zero_of_mem_cones Δ' hQ hw
    obtain ⟨c, hc, hcw⟩ := hQσ (toRatVec_mem_cone hw)
    have hL : L (toRatVec w) = ∑ v ∈ σ₀, c v := by
      rw [hcw, map_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [map_smul, smul_eq_mul]
      exact (congrArg (c v * ·) (hL1 v hv)).trans (mul_one _)
    rw [hL]
    rcases (Finset.sum_nonneg fun v _ => hc v).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      apply hw0
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hc v).1 heq.symm
      rw [hcw]
      exact Finset.sum_eq_zero fun v hv => by rw [hz v hv, zero_smul]

theorem functional_projRat_nonneg_of_mem_cone {σ : Finset (Fin (m + 1) → ℤ)} {L : (Fin m → ℚ) →ₗ[ℚ] ℚ}
    (hpos : ∀ p ∈ σ, 0 < L (projRat (toRatVec p))) {z : Fin (m + 1) → ℚ} (hz : z ∈ rationalCone σ) :
    0 ≤ L (projRat z) ∧ (L (projRat z) ≤ 0 → z = 0) := by
  obtain ⟨c, hc, hzc⟩ := hz
  have hproj : projRat z = ∑ p ∈ σ, c p • projRat (toRatVec p) := by
    rw [hzc]
    funext i
    simp [projRat, toRatVec, Finset.sum_apply]
  have key : L (projRat z) = ∑ p ∈ σ, c p * L (projRat (toRatVec p)) := by
    rw [hproj, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hterm : ∀ p ∈ σ, 0 ≤ c p * L (projRat (toRatVec p)) := fun p hp => mul_nonneg (hc p) (hpos p hp).le
  rw [key]
  refine ⟨Finset.sum_nonneg hterm, fun hle => ?_⟩
  have h0 : ∑ p ∈ σ, c p * L (projRat (toRatVec p)) = 0 := le_antisymm hle (Finset.sum_nonneg hterm)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h0
  rw [hzc]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hcp : c p = 0 := by
    rcases mul_eq_zero.1 (hz p hp) with h | h
    · exact h
    · exact absurd h (hpos p hp).ne'
  rw [hcp, zero_smul]

theorem eq_zero_of_projRat_eq_neg {σ : Finset (Fin (m + 1) → ℤ)} (hσ : σ ∈ cobordismCones Δ₀ Δ' ψ) :
    ∀ x ∈ rationalCone σ, ∀ y ∈ rationalCone σ, projRat x = - projRat y → x = 0 ∧ y = 0 := by
  intro x hx y hy hxy
  obtain ⟨⟨σ₀, P, Q⟩, hmem, rfl⟩ := Finset.mem_image.1 hσ
  have hg : AdmissibleFacePair Δ₀ Δ' σ₀ P Q := (Finset.mem_filter.1 hmem).2
  obtain ⟨L, hL1, -⟩ := exists_coordinateSum_functional hg.1
  have hpos : ∀ p ∈ P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ), 0 < L (projRat (toRatVec p)) :=
    fun p hp => functional_projRat_pos_of_mem_admissible hg hL1 hp
  obtain ⟨hx0, hx1⟩ := functional_projRat_nonneg_of_mem_cone hpos hx
  obtain ⟨hy0, hy1⟩ := functional_projRat_nonneg_of_mem_cone hpos hy
  have hneg : L (projRat x) = - L (projRat y) := by rw [hxy, map_neg]
  exact ⟨hx1 (by linarith), hy1 (by linarith)⟩

theorem pointWithHeight_zero_mem_lower_cone {P : Finset (Fin m → ℤ)} {u : Fin m → ℚ} (hu : u ∈ rationalCone P) :
    pointWithHeight u 0 ∈ rationalCone (P.image lowerVertex) := by
  obtain ⟨c, hc, huc⟩ := hu
  have hpi : ∀ v : Fin m → ℤ, projInt (lowerVertex v) = v := fun v => projInt_liftWithHeight v 0
  refine ⟨fun p => c (projInt p), fun p => hc _, ?_⟩
  rw [Finset.sum_image (fun a _ b _ h => lowerVertex_injective h), huc]
  simp only [hpi]
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simp [pointWithHeight, lowerVertex, liftWithHeight, Finset.sum_apply]
  · simp [pointWithHeight, lowerVertex, liftWithHeight, Finset.sum_apply]

theorem cobordismCones_isToricCobordism_of (hSC : SupportCharacterization) (hLC : LowerFacesCharacterization) (hUC : UpperFacesCharacterization) (hGI : UpperHeightIntegralOnRays) (hGC : UpperHeightConcave)
    (hFC : RefinementCoversCones) : CobordismConesIsToricCobordism := by
  intro k D₀ D₁ φ h S hS
  have hLow : ∀ σ, IsLowerBoundaryCone S σ ↔ ∃ P ∈ D₀.cones, σ = P.image lowerVertex := hLC D₀ D₁ φ h S hS
  have hUp : ∀ σ, IsUpperBoundaryCone S σ ↔ ∃ Q ∈ D₁.cones, σ = Q.image (upperVertex D₀ D₁ φ) := hUC D₀ D₁ φ h S hS
  have hProjL : ∀ P ∈ D₀.cones, projImage (P.image lowerVertex) = P := fun P hP =>
    projImage_image_of_section (fun v hv => isPrimitive_of_mem_cones hP hv) _ (fun v => projInt_liftWithHeight v 0)
  have hProjU : ∀ Q ∈ D₁.cones, projImage (Q.image (upperVertex D₀ D₁ φ)) = Q := fun Q hQ =>
    projImage_image_of_section (fun v hv => isPrimitive_of_mem_cones hQ hv) _ (fun v => projInt_upperVertex D₀ D₁ φ v)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    rw [hS] at hσ
    exact eq_zero_of_projRat_eq_neg hσ
  · intro σ hσ
    obtain ⟨P, hP, rfl⟩ := (hLow σ).1 hσ
    exact projectionIndependent_image (linearIndependent_of_mem_cones hP) _ (fun v => projInt_liftWithHeight v 0)
  · intro σ hσ
    obtain ⟨Q, hQ, rfl⟩ := (hUp σ).1 hσ
    exact projectionIndependent_image (linearIndependent_of_mem_cones hQ) _ (fun v => projInt_upperVertex D₀ D₁ φ v)
  · intro σ hσ τ hτ hστ
    obtain ⟨P, hP, rfl⟩ := (hLow σ).1 hσ
    obtain ⟨P', hP', rfl⟩ := (hLow τ).1 hτ
    rw [hProjL P hP, hProjL P' hP'] at hστ
    rw [hστ]
  · intro σ hσ τ hτ hστ
    obtain ⟨Q, hQ, rfl⟩ := (hUp σ).1 hσ
    obtain ⟨Q', hQ', rfl⟩ := (hUp τ).1 hτ
    rw [hProjU Q hQ, hProjU Q' hQ'] at hστ
    rw [hστ]
  · ext P
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨σ, ⟨-, hσ⟩, rfl⟩
      obtain ⟨P, hP, rfl⟩ := (hLow σ).1 hσ
      rw [hProjL P hP]
      exact hP
    · intro hP
      refine ⟨P.image lowerVertex, ⟨?_, (hLow _).2 ⟨P, hP, rfl⟩⟩, hProjL P hP⟩
      rw [hS]
      exact image_lowerVertex_mem_cobordismCones h hP
  · ext Q
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨σ, ⟨-, hσ⟩, rfl⟩
      obtain ⟨Q, hQ, rfl⟩ := (hUp σ).1 hσ
      rw [hProjU Q hQ]
      exact hQ
    · intro hQ
      refine ⟨Q.image (upperVertex D₀ D₁ φ), ⟨?_, (hUp _).2 ⟨Q, hQ, rfl⟩⟩, hProjU Q hQ⟩
      rw [hS]
      exact image_upperVertex_mem_cobordismCones h hQ
  · intro x
    rw [hSC D₀ D₁ φ h S hS x]
    constructor
    · rintro ⟨hx0, hh0, hh1⟩
      obtain ⟨σ₀, hσ₀, hxσ⟩ := Set.mem_iUnion₂.1 hx0
      obtain ⟨Q, hQ, -, hQmem⟩ := exists_cone_graph_mem hFC hGC hGI h hσ₀ hxσ
      have hpr : ∀ y : ℚ, projRat (pointWithHeight (projRat x) y) = projRat x := by
        intro y
        funext i
        simp [projRat, pointWithHeight]
      have hht : ∀ y : ℚ, heightCoord (pointWithHeight (projRat x) y) = y := by
        intro y
        simp [heightCoord, pointWithHeight]
      refine ⟨pointWithHeight (projRat x) 0, ?_, pointWithHeight (projRat x) (upperHeight D₀ D₁ φ (projRat x)), ?_,
        hpr _, hpr _, ?_, ?_⟩
      · exact Set.mem_iUnion₂.2 ⟨σ₀.image lowerVertex, (hLow _).2 ⟨σ₀, hσ₀, rfl⟩, pointWithHeight_zero_mem_lower_cone hxσ⟩
      · exact Set.mem_iUnion₂.2 ⟨Q.image (upperVertex D₀ D₁ φ), (hUp _).2 ⟨Q, hQ, rfl⟩, hQmem⟩
      · rw [hht]
        exact hh0
      · rw [hht]
        exact hh1
    · rintro ⟨y₁, hy₁, y₂, hy₂, hp₁, hp₂, hl, hu⟩
      obtain ⟨σ, hσ, hy₁σ⟩ := Set.mem_iUnion₂.1 hy₁
      obtain ⟨τ, hτ, hy₂τ⟩ := Set.mem_iUnion₂.1 hy₂
      have hσS : σ ∈ S.cones := hσ.1
      obtain ⟨P, hP, rfl⟩ := (hLow σ).1 hσ
      obtain ⟨Q, hQ, rfl⟩ := (hUp τ).1 hτ
      have e1 := heightCoord_eq_zero_of_mem_lower_cone hy₁σ
      have e2 := heightCoord_eq_upperHeight_of_mem_upper_cone hFC hGC hGI h hQ hy₂τ
      have hy₁S : y₁ ∈ S.support := Set.mem_iUnion₂.2 ⟨_, hσS, hy₁σ⟩
      have hsup := (hSC D₀ D₁ φ h S hS y₁).1 hy₁S
      refine ⟨?_, by linarith, ?_⟩
      · rw [← hp₁]
        exact hsup.1
      · rw [← hp₂, ← e2]
        exact hu

end Desingularization.WeakFactorization.Fans.Cobordism
