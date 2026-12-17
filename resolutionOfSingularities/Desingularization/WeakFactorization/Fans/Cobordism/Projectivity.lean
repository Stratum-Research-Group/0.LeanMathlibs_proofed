import Desingularization.WeakFactorization.Fans.Cobordism.HeightInterpolant
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ} {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ}

theorem smul_add_smul_le_upperHeight (hFC : RefinementCoversCones) (hGC : UpperHeightConcave) (h : CobordismHypotheses Δ₀ Δ' ψ) {σ₀ : Finset (Fin m → ℤ)}
    (hσ₀ : σ₀ ∈ Δ₀.cones) {u u' : Fin m → ℚ} (hu : u ∈ rationalCone σ₀) (hu' : u' ∈ rationalCone σ₀) {a b : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * upperHeight Δ₀ Δ' ψ u + b * upperHeight Δ₀ Δ' ψ u' ≤ upperHeight Δ₀ Δ' ψ (a • u + b • u') := by
  have key := sum_mul_upperHeight_le hFC hGC h hσ₀ (Finset.univ : Finset (Fin 2)) ![a, b] ![u, u']
    (by intro i _; fin_cases i <;> simp [ha, hb]) (by intro i _; fin_cases i <;> simp [hu, hu'])
  simpa [Fin.sum_univ_two] using key

private theorem exists_linearMap_eq_of_linearIndependent {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    {v : ι → V} (hv : LinearIndependent ℚ v) (f : ι → ℚ) : ∃ ℓ : V →ₗ[ℚ] ℚ, ∀ i, ℓ (v i) = f i := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Finsupp.linearCombination ℚ v)
    (LinearMap.ker_eq_bot.mpr hv)
  have hgv : ∀ i, g (v i) = Finsupp.single i 1 := by
    intro i
    have := congrArg (fun φ => φ (Finsupp.single i (1 : ℚ))) hg
    simpa [Finsupp.linearCombination_single] using this
  exact ⟨(Finsupp.linearCombination ℚ f) ∘ₗ g, fun i => by simp [hgv, Finsupp.linearCombination_single]⟩

theorem cobordismCones_isProjective_of (hV : ExistsConvexHeightBase) (hIn : CobordismConesMeetInFaces) (hSC : SupportCharacterization) (hEM : ExtendsToMaximalCone) (hOG : ConesOverAreAdmissible)
    (hRe : RestrictsOverCones) (hId : CobordismConesLinearIndependent) (hGC : UpperHeightConcave) (hFC : RefinementCoversCones) : CobordismConesIsProjective := by
  intro m Δ₀ Δ' ψ h S hS
  have hB := isConvexHeightBase_heightBase hV h
  have hsupp : ∀ x, x ∈ S.support ↔ ∃ τ ∈ cobordismCones Δ₀ Δ' ψ, x ∈ rationalCone τ := by
    intro x
    simp only [SimplicialFan.support, Set.mem_iUnion, exists_prop, hS]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    rw [hS] at hσ
    obtain ⟨σ₀, P, Q, hg, rfl⟩ := mem_cobordismCones_iff''.mp hσ
    exact ⟨σ₀, hg.1, image_projRat_cone_subset_of_admissible hg⟩
  · intro σ hσ
    rw [hS] at hσ
    obtain ⟨ℓ, hℓ⟩ := exists_linearMap_eq_of_linearIndependent (hId Δ₀ Δ' ψ h σ hσ)
      (fun v => lexHeight Δ₀ (heightBase Δ₀ Δ' ψ) (v : Fin (m + 1) → ℤ))
    exact ⟨ℓ, heightInterpolant_linearOn hIn hId h hσ (fun p hp => (hℓ ⟨p, hp⟩).symm)⟩
  · intro σ₀ hσ₀ σ hσ hproj hcard
    rw [hS] at hσ
    have hCmax : σ ∈ maximalConesOver Δ₀ Δ' ψ σ₀ := mem_maximalConesOver_iff.mpr ⟨hσ, hproj, hcard⟩
    obtain ⟨ℓ, hℓ⟩ := hB σ₀ hσ₀ σ hCmax
    have hσV : σ ⊆ verticesOver Δ₀ Δ' ψ σ₀ := maximalConesOver_subset_verticesOver hOG h hσ₀ hCmax
    refine ⟨ℓ, fun x hx hxp => ?_⟩
    obtain ⟨τ, hτ, hxτ⟩ := (hsupp x).mp hx
    obtain ⟨σ', -, hσ', hσ'p, hxσ'⟩ := hRe Δ₀ Δ' ψ h τ hτ σ₀ hσ₀ x hxτ hxp
    obtain ⟨P, Q, hg, hσ'eq⟩ := hOG Δ₀ Δ' ψ h σ' hσ' σ₀ hσ₀ hσ'p
    have hσ'V : σ' ⊆ verticesOver Δ₀ Δ' ψ σ₀ := by
      rw [hσ'eq]; exact admissibleFacePair_subset_verticesOver hg
    obtain ⟨d, hd, hxd⟩ := mem_cone_iff.mp hxσ'
    have hF : heightInterpolant Δ₀ Δ' ψ x = ∑ p ∈ σ', d p * lexHeight Δ₀ (heightBase Δ₀ Δ' ψ) p := by
      rw [hxd]; exact heightInterpolant_sum_smul hIn hId h hσ' d hd
    have hL : ℓ x = ∑ p ∈ σ', d p * ℓ (toRatVec p) := by
      rw [hxd, map_sum]
      exact Finset.sum_congr rfl (fun p _ => by rw [map_smul, smul_eq_mul])
    have hle : ∀ p ∈ σ', d p * lexHeight Δ₀ (heightBase Δ₀ Δ' ψ) p ≤ d p * ℓ (toRatVec p) :=
      fun p hp => mul_le_mul_of_nonneg_left (hℓ p (hσ'V hp)).1 (hd p)
    refine ⟨by rw [hF, hL]; exact Finset.sum_le_sum hle, fun heq => ?_, fun hmem => ?_⟩
    · rw [hF, hL] at heq
      have hzero := (Finset.sum_eq_sum_iff_of_le hle).mp heq
      rw [hxd]
      apply sum_mem_cone
      intro p hp
      by_cases hdp : d p = 0
      · rw [hdp, zero_smul]; exact zero_mem_cone σ
      · have hpe : lexHeight Δ₀ (heightBase Δ₀ Δ' ψ) p = ℓ (toRatVec p) := mul_left_cancel₀ hdp (hzero p hp)
        exact smul_mem_cone (hd p) (toRatVec_mem_cone (((hℓ p (hσ'V hp)).2).mp hpe))
    · obtain ⟨e, he, hxe⟩ := mem_cone_iff.mp hmem
      rw [hxe, heightInterpolant_sum_smul hIn hId h hσ e he, map_sum]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [map_smul, smul_eq_mul, ((hℓ p (hσV hp)).2).mpr hp]
  · intro σ₀ hσ₀ hne σ hσ hproj
    rw [hS] at hσ
    obtain ⟨P, Q, hg, rfl⟩ := hOG Δ₀ Δ' ψ h _ hσ σ₀ hσ₀ hproj
    obtain ⟨C, hC, hsub⟩ := hEM Δ₀ Δ' ψ h σ₀ P Q hg hne
    obtain ⟨hCc, hCp, hCcard⟩ := mem_maximalConesOver_iff.mp hC
    exact ⟨C, by rw [hS]; exact hCc, hsub, hCp, hCcard⟩
  · intro σ₀ hσ₀ x hx y hy a b ha hb hab
    obtain ⟨hxS, hxp⟩ := hx
    obtain ⟨hyS, hyp⟩ := hy
    rw [hSC Δ₀ Δ' ψ h S hS] at hxS hyS
    have hpz : projRat (a • x + b • y) = a • projRat x + b • projRat y := rfl
    have hhz : heightCoord (a • x + b • y) = a * heightCoord x + b * heightCoord y := rfl
    have hzp : projRat (a • x + b • y) ∈ rationalCone σ₀ := by
      rw [hpz]; exact add_mem_cone (smul_mem_cone ha hxp) (smul_mem_cone hb hyp)
    refine ⟨?_, hzp⟩
    rw [hSC Δ₀ Δ' ψ h S hS]
    refine ⟨?_, ?_, ?_⟩
    · simp only [RegularFan.support, Set.mem_iUnion, exists_prop]
      exact ⟨σ₀, hσ₀, hzp⟩
    · rw [hhz]; exact add_nonneg (mul_nonneg ha hxS.2.1) (mul_nonneg hb hyS.2.1)
    · rw [hhz, hpz]
      calc a * heightCoord x + b * heightCoord y
          ≤ a * upperHeight Δ₀ Δ' ψ (projRat x) + b * upperHeight Δ₀ Δ' ψ (projRat y) :=
            add_le_add (mul_le_mul_of_nonneg_left hxS.2.2 ha) (mul_le_mul_of_nonneg_left hyS.2.2 hb)
        _ ≤ upperHeight Δ₀ Δ' ψ (a • projRat x + b • projRat y) :=
            smul_add_smul_le_upperHeight hFC hGC h hσ₀ hxp hyp ha hb

end Desingularization.WeakFactorization.Fans.Cobordism
