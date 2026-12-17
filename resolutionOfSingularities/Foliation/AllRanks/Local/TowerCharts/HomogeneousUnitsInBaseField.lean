import Foliation.AllRanks.Local.TowerCharts.ResidueCoordinatesInBaseField

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts IsLocalRing

section Data

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ}

theorem mem_K_of_isHomogeneous_of_isUnit_boundaryNormalization [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) {k₀ : E} (hk₀ : k₀ ∈ D.K) (al : Fin D.numBoundary → ℤ)
    (hf : k₀ * ∏ i, D.n i ^ al i ∈ D.boundaryNormalization)
    (hu : IsUnit (⟨_, hf⟩ : D.boundaryNormalization)) : k₀ * ∏ i, D.n i ^ al i ∈ D.K := by
  by_cases hνK : (∏ i, D.n i ^ al i) ∈ D.K
  · exact D.K.mul_mem hk₀ hνK
  by_cases hk0 : k₀ = 0
  · rw [hk0, zero_mul]; exact D.K.zero_mem
  exfalso
  obtain ⟨hloc, hnorm⟩ := hV.isNormalized
  have hunit := hu
  have hm : 0 < D.rootOrder := hV.isWeakKummerData.1
  obtain ⟨a', ha'O, ha'm⟩ := hnorm ⟨_, hf⟩
  have : CharZero D.K := charZero_of_injective_algebraMap (algebraMap k D.K).injective
  have := hV.isAlgClosed
  have := hV.isAlgebraic
  have : IsAlgClosure D.K E := ⟨hV.isAlgClosed, hV.isAlgebraic⟩
  have hgal : IsGalois D.K E := isGalois_iff.2 ⟨inferInstance, IsAlgClosure.normal D.K E⟩
  have hfix : ¬ ∀ τ : E ≃ₐ[D.K] E, τ (∏ i, D.n i ^ al i) = ∏ i, D.n i ^ al i := by
    intro h
    obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (∏ i, D.n i ^ al i)).2 h
    exact hνK (by rw [← hx]; exact x.2)
  push_neg at hfix
  obtain ⟨τ, hτν⟩ := hfix
  obtain ⟨ζ, hζm, hτζ⟩ := exists_rootOfUnity_mul_of_pow_mem (τ : E →ₐ[D.K] E) (prod_zpow_n_pow_rootOrder_mem_K hV al)
  have hτζ' : τ (∏ i, D.n i ^ al i) = ζ * ∏ i, D.n i ^ al i := hτζ
  have hζ1 : ζ ≠ 1 := fun h => hτν (by rw [hτζ', h, one_mul])
  have hτk : τ k₀ = k₀ := τ.commutes ⟨k₀, hk₀⟩
  have hτf : τ (k₀ * ∏ i, D.n i ^ al i) = ζ * (k₀ * ∏ i, D.n i ^ al i) := by
    rw [map_mul, hτk, hτζ']; ring
  exact false_of_aut_unit_eq_nontrivial_root_mul D.localRing D.boundaryNormalization (K := D.K) (fun z hz => mem_K_of_mem_O hV hz) (fun z hz => mem_boundaryNormalization_of_mem_O hV hz)
    (fun z hz => hz.1) τ hm hf hunit ha'O (⟨_, hf⟩ - a') rfl ha'm hζm hζ1 hτf

end Data

end Foliation.AllRanks.Local.TowerCharts
