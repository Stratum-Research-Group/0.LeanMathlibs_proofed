import Desingularization.WeakFactorization.Fans.Cobordism.PointsWithHeight
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ} {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ}

theorem sum_ite_mem_of_subset {ι : Type*} [DecidableEq ι] {A B : Finset ι} (hBA : B ⊆ A) (f : ι → ℚ) :
    ∑ p ∈ A, (if p ∈ B then f p else 0) = ∑ p ∈ B, f p := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hBA]

private theorem coeff_eq_of_sum_smul_eq_of_linearIndependent {n : ℕ} {S : Finset (Fin n → ℤ)}
    (hS : LinearIndependent ℚ fun (v : (S : Set (Fin n → ℤ))) => toRatVec (v : Fin n → ℤ))
    (a b : (Fin n → ℤ) → ℚ) (hab : ∑ p ∈ S, a p • toRatVec p = ∑ p ∈ S, b p • toRatVec p) :
    ∀ p ∈ S, a p = b p := by
  have h0 : ∑ i : (S : Set (Fin n → ℤ)), (a i - b i) • toRatVec (i : Fin n → ℤ) = 0 := by
    rw [Finset.sum_finset_coe (fun p => (a p - b p) • toRatVec p) S]
    simp only [sub_smul, Finset.sum_sub_distrib, hab, sub_self]
  intro p hp
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hS) (fun i => a i - b i) h0 ⟨p, hp⟩)

theorem sum_mul_eq_of_sum_smul_eq (hIn : CobordismConesMeetInFaces) (hId : CobordismConesLinearIndependent) (h : CobordismHypotheses Δ₀ Δ' ψ) {C σ : Finset (Fin (m + 1) → ℤ)}
    (hC : C ∈ cobordismCones Δ₀ Δ' ψ) (hσ : σ ∈ cobordismCones Δ₀ Δ' ψ) (c d : (Fin (m + 1) → ℤ) → ℚ)
    (hc : ∀ p, 0 ≤ c p) (hd : ∀ p, 0 ≤ d p) (he : ∑ p ∈ C, c p • toRatVec p = ∑ p ∈ σ, d p • toRatVec p)
    (f : (Fin (m + 1) → ℤ) → ℚ) : ∑ p ∈ C, c p * f p = ∑ p ∈ σ, d p * f p := by
  have hxC : (∑ p ∈ C, c p • toRatVec p) ∈ rationalCone C := ⟨c, hc, rfl⟩
  have hxσ : (∑ p ∈ C, c p • toRatVec p) ∈ rationalCone σ := ⟨d, hd, he⟩
  have hx : (∑ p ∈ C, c p • toRatVec p) ∈ rationalCone (C ∩ σ) := by
    rw [← hIn Δ₀ Δ' ψ h C hC σ hσ]
    exact ⟨hxC, hxσ⟩
  obtain ⟨e, -, hxe⟩ := hx
  have key : ∀ S T : Finset (Fin (m + 1) → ℤ),
      ∑ p ∈ S, (if p ∈ T then e p else 0) • toRatVec p = ∑ p ∈ S ∩ T, e p • toRatVec p := by
    intro S T
    simp only [ite_smul, zero_smul]
    exact Finset.sum_ite_mem S T _
  have keyf : ∀ S T : Finset (Fin (m + 1) → ℤ),
      ∑ p ∈ S, (if p ∈ T then e p else 0) * f p = ∑ p ∈ S ∩ T, e p * f p := by
    intro S T
    simp only [ite_mul, zero_mul]
    exact Finset.sum_ite_mem S T _
  have hcC := coeff_eq_of_sum_smul_eq_of_linearIndependent (hId Δ₀ Δ' ψ h C hC) c
    (fun p => if p ∈ σ then e p else 0) (by rw [key]; exact hxe)
  have hdσ := coeff_eq_of_sum_smul_eq_of_linearIndependent (hId Δ₀ Δ' ψ h σ hσ) d
    (fun p => if p ∈ C then e p else 0) (by rw [key, Finset.inter_comm, ← he]; exact hxe)
  calc ∑ p ∈ C, c p * f p = ∑ p ∈ C, (if p ∈ σ then e p else 0) * f p :=
        Finset.sum_congr rfl fun p hp => by rw [hcC p hp]
    _ = ∑ p ∈ C ∩ σ, e p * f p := keyf C σ
    _ = ∑ p ∈ σ ∩ C, e p * f p := by rw [Finset.inter_comm]
    _ = ∑ p ∈ σ, (if p ∈ C then e p else 0) * f p := (keyf σ C).symm
    _ = ∑ p ∈ σ, d p * f p := Finset.sum_congr rfl fun p hp => by rw [hdσ p hp]

theorem heightInterpolant_sum_smul (hIn : CobordismConesMeetInFaces) (hId : CobordismConesLinearIndependent) (h : CobordismHypotheses Δ₀ Δ' ψ) {σ : Finset (Fin (m + 1) → ℤ)}
    (hσ : σ ∈ cobordismCones Δ₀ Δ' ψ) (d : (Fin (m + 1) → ℤ) → ℚ) (hd : ∀ p, 0 ≤ d p) :
    heightInterpolant Δ₀ Δ' ψ (∑ p ∈ σ, d p • toRatVec p) = ∑ p ∈ σ, d p * lexHeight Δ₀ (heightBase Δ₀ Δ' ψ) p := by
  have hz : ∃ C ∈ cobordismCones Δ₀ Δ' ψ, (∑ p ∈ σ, d p • toRatVec p) ∈ rationalCone C :=
    ⟨σ, hσ, d, hd, rfl⟩
  unfold heightInterpolant
  rw [dif_pos hz]
  exact sum_mul_eq_of_sum_smul_eq hIn hId h hz.choose_spec.1 hσ _ d hz.choose_spec.2.choose_spec.1 hd
    hz.choose_spec.2.choose_spec.2.symm _

theorem heightInterpolant_linearOn (hIn : CobordismConesMeetInFaces) (hId : CobordismConesLinearIndependent) (h : CobordismHypotheses Δ₀ Δ' ψ) {σ : Finset (Fin (m + 1) → ℤ)}
    (hσ : σ ∈ cobordismCones Δ₀ Δ' ψ) {ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ}
    (hℓ : ∀ p ∈ σ, lexHeight Δ₀ (heightBase Δ₀ Δ' ψ) p = ℓ (toRatVec p)) : LinearOnCone (heightInterpolant Δ₀ Δ' ψ) σ ℓ := by
  rintro x ⟨d, hd, rfl⟩
  show heightInterpolant Δ₀ Δ' ψ (∑ p ∈ σ, d p • toRatVec p) = ℓ (∑ p ∈ σ, d p • toRatVec p)
  rw [heightInterpolant_sum_smul hIn hId h hσ d hd, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [map_smul, smul_eq_mul, hℓ p hp]

private theorem toRatVec_mem_rationalCone_of_mem {n : ℕ} {T : Finset (Fin n → ℤ)} {v : Fin n → ℤ}
    (hv : v ∈ T) : (fun i => ((v i : ℤ) : ℚ)) ∈ rationalCone T := by
  refine ⟨fun u => if u = v then 1 else 0, fun u => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [ite_smul, hv]

theorem admissibleFacePair_subset_verticesOver {σ₀ P Q : Finset (Fin m → ℤ)} (hg : AdmissibleFacePair Δ₀ Δ' σ₀ P Q) :
    P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ) ⊆ verticesOver Δ₀ Δ' ψ σ₀ := by
  intro x hx
  simp only [verticesOver, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hx ⊢
  rcases hx with ⟨p, hp, rfl⟩ | ⟨w, hw, rfl⟩
  · exact Or.inl ⟨p, hg.2.1 hp, rfl⟩
  · refine Or.inr ⟨w, ⟨?_, hg.2.2.2.1 (toRatVec_mem_rationalCone_of_mem hw)⟩, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨Q, hg.2.2.1, hw⟩

private theorem sum_smul_mem_rationalCone {n : ℕ} {ι : Type*} (S : Finset ι) (T : Finset (Fin n → ℤ))
    (c : ι → ℚ) (hc : ∀ i, 0 ≤ c i) (y : ι → Fin n → ℚ) (hy : ∀ i ∈ S, y i ∈ rationalCone T) :
    ∑ i ∈ S, c i • y i ∈ rationalCone T := by
  simp only [rationalCone, Set.mem_ofPred_eq] at hy ⊢
  choose! e he hye using hy
  refine ⟨fun u => ∑ i ∈ S, c i * e i u, fun u => Finset.sum_nonneg fun i hi => mul_nonneg (hc i) (he i hi u), ?_⟩
  calc ∑ i ∈ S, c i • y i = ∑ i ∈ S, c i • ∑ u ∈ T, e i u • (fun j => ((u j : ℤ) : ℚ)) :=
        Finset.sum_congr rfl fun i hi => by rw [hye i hi]
    _ = ∑ u ∈ T, (∑ i ∈ S, c i * e i u) • (fun j => ((u j : ℤ) : ℚ)) := by
        simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm

theorem image_projRat_cone_subset_of_admissible {σ₀ P Q : Finset (Fin m → ℤ)} (hg : AdmissibleFacePair Δ₀ Δ' σ₀ P Q) :
    projRat '' rationalCone (P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ)) ⊆ rationalCone σ₀ := by
  rintro _ ⟨x, ⟨c, hc, rfl⟩, rfl⟩
  have hlin : projRat (∑ v ∈ P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ), c v • fun i => ((v i : ℤ) : ℚ))
      = ∑ v ∈ P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ), c v • projRat (fun i => ((v i : ℤ) : ℚ)) := by
    funext i
    simp [projRat, Finset.sum_apply]
  rw [hlin]
  refine sum_smul_mem_rationalCone _ _ c hc _ fun v hv => ?_
  rcases Finset.mem_union.mp hv with h1 | h1
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
    have hp' : projRat (fun i => ((lowerVertex p i : ℤ) : ℚ)) = fun i => ((p i : ℤ) : ℚ) := by
      funext i
      simp [projRat, lowerVertex, liftWithHeight]
    rw [hp']
    exact toRatVec_mem_rationalCone_of_mem (hg.2.1 hp)
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h1
    have hw' : projRat (fun i => ((upperVertex Δ₀ Δ' ψ w i : ℤ) : ℚ)) = fun i => ((w i : ℤ) : ℚ) := by
      funext i
      simp [projRat, upperVertex, liftWithHeight]
    rw [hw']
    exact hg.2.2.2.1 (toRatVec_mem_rationalCone_of_mem hw)

theorem mem_maximalConesOver_iff {σ₀ : Finset (Fin m → ℤ)} {C : Finset (Fin (m + 1) → ℤ)} :
    C ∈ maximalConesOver Δ₀ Δ' ψ σ₀ ↔ C ∈ cobordismCones Δ₀ Δ' ψ ∧ projRat '' rationalCone C ⊆ rationalCone σ₀ ∧ C.card = σ₀.card + 1 := by
  unfold maximalConesOver
  exact Finset.mem_filter

theorem maximalConesOver_subset_verticesOver (hOG : ConesOverAreAdmissible) (h : CobordismHypotheses Δ₀ Δ' ψ) {σ₀ : Finset (Fin m → ℤ)}
    (hσ₀ : σ₀ ∈ Δ₀.cones) {C : Finset (Fin (m + 1) → ℤ)} (hC : C ∈ maximalConesOver Δ₀ Δ' ψ σ₀) :
    C ⊆ verticesOver Δ₀ Δ' ψ σ₀ := by
  rw [mem_maximalConesOver_iff] at hC
  obtain ⟨P, Q, hPQ, rfl⟩ := hOG Δ₀ Δ' ψ h C hC.1 σ₀ hσ₀ hC.2.1
  exact admissibleFacePair_subset_verticesOver hPQ

theorem isConvexHeightBase_heightBase (hV : ExistsConvexHeightBase) (h : CobordismHypotheses Δ₀ Δ' ψ) : IsConvexHeightBase Δ₀ Δ' ψ (heightBase Δ₀ Δ' ψ) := by
  have hE := hV Δ₀ Δ' ψ h
  unfold heightBase
  rw [dif_pos hE]
  exact hE.choose_spec

end Desingularization.WeakFactorization.Fans.Cobordism
