import Desingularization.SemistableReduction.StableCharts.TowerOfLetterTower
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

structure GroupLawData (Φ : IsometricFamily K a) where
  c : Fin N → K
  a' : Fin N → Ω
  a'' : Fin N → Ω
  Q₁ : K →ₐ[k] Ω
  Q₂ : K →ₐ[k] Ω
  Q₃ : K →ₐ[k] Ω
  j' : Ω ≃ₐ[k] Ω
  j'' : Ω ≃ₐ[k] Ω
  jm : Ω ≃ₐ[k] Ω
  θ : ℝ
  hc : ∀ i, ‖(c i : Ω)‖ ≤ 1
  gauss : IsGaussTuple (normValuation Ω) K.val (Fin.append a' a'') 1
  iso : ∀ z, ‖j' z‖ = ‖z‖ ∧ ‖j'' z‖ = ‖z‖ ∧ ‖jm z‖ = ‖z‖
  leftAuto_sumAuto_apply_of_mem : ∀ f ∈ K, j' f = f ∧ jm f = f
  j''K : ∀ f : K, j'' f = Q₁ f
  onA : ∀ i, j' (a i) = a' i ∧ j'' (a i) = a'' i ∧ jm (a i) = a' i + a'' i + c i * a' i * a'' i
  Qdef : ∀ f : K, Q₁ f = j' (Φ.g f) ∧ Q₂ f = j'' (Φ.g f) ∧ Q₃ f = jm (Φ.g f)
  θ_lt : θ < 1
  near : ∀ f : K, ‖Q₃ f - Q₂ f‖ ≤ θ * ‖Q₂ f‖
  hensQ : ∀ f : K, Q₂ f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K (Fin.append a' a'')) ∧ Q₃ f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K (Fin.append a' a''))

theorem nonempty_groupLawData (hB : LargeField k Ω) (hHenselImmediateIdempotent : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω (normValuation Ω))
    (hfinK : Algebra.trdeg k K < Cardinal.aleph0) (hfin : Algebra.trdeg k (adjoinTuple K a) < Cardinal.aleph0)
    (ha : IsGaussTuple (normValuation Ω) K.val a 1) (Φ : IsometricFamily K a) (hΦ : Φ.IsGroupLaw) : Nonempty (GroupLawData Φ) := by
  obtain ⟨c, a', a'', Q₁, Q₂, Q₃, j', j'', jm, θ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    exists_isometries_of_isGroupLaw hB hHenselImmediateIdempotent hfinK hfin ha Φ hΦ
  exact ⟨⟨c, a', a'', Q₁, Q₂, Q₃, j', j'', jm, θ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

variable {Φ : IsometricFamily K a}

theorem GroupLawData.norm_rightPoint (G : GroupLawData Φ) (f : K) : ‖G.Q₂ f‖ = ‖(f : Ω)‖ := by
  rw [(G.Qdef f).2.1, (G.iso _).2.1, Φ.iso]

theorem GroupLawData.norm_rightPoint_sub_sumPoint_lt_one (G : GroupLawData Φ) (f : K) (hf : ‖(f : Ω)‖ ≤ 1) : ‖G.Q₂ f - G.Q₃ f‖ < 1 := by
  rw [norm_sub_rev]
  refine (G.near f).trans_lt ?_
  rw [G.norm_rightPoint]
  rcases le_or_gt G.θ 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)).trans_lt one_pos
  · calc G.θ * ‖(f : Ω)‖ ≤ G.θ * 1 := mul_le_mul_of_nonneg_left hf h.le
      _ < 1 := by rw [mul_one]; exact G.θ_lt

theorem logNormalizer_mem_and_ne_zero_and_norm_le (C : MonomialChart (normValuation Ω) K) (i : C.CoordinateIndex) : C.logNormalizer i ∈ K ∧ C.logNormalizer i ≠ 0 ∧ ‖C.coordinates i‖ ≤ ‖C.logNormalizer i‖ := by
  rcases i with j | j
  · exact ⟨C.mem_field_of_mem_localRing (C.x_mem j).1, C.monomialCoordinates_ne_zero j, le_rfl⟩
  · refine ⟨K.one_mem, one_ne_zero, ?_⟩
    change ‖C.coordinates (Sum.inr j)‖ ≤ ‖(1 : Ω)‖
    rw [norm_one]
    have := C.valuation_le_one (C.coordinates_mem (Sum.inr j))
    exact_mod_cast this

theorem GroupLawData.div_mem_henselization_and_norm_le_one (hHenselImmediateIdempotent : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω (normValuation Ω)) (G : GroupLawData Φ) (C : MonomialChart (normValuation Ω) K) (i : C.CoordinateIndex) (τ : K)
    (hτ : (τ : Ω) = C.coordinates i) (ϖ : K) (hϖ : max G.θ 0 ≤ ‖(ϖ : Ω)‖) (hϖ0 : (ϖ : Ω) ≠ 0) :
    (G.Q₂ τ - G.Q₃ τ) / ((ϖ : Ω) * C.logNormalizer i) ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K (Fin.append G.a' G.a'')) ∧
      ‖(G.Q₂ τ - G.Q₃ τ) / ((ϖ : Ω) * C.logNormalizer i)‖ ≤ 1 := by
  obtain ⟨hnK, hn0, htn⟩ := logNormalizer_mem_and_ne_zero_and_norm_le C i
  obtain ⟨E, hE⟩ := (hHenselImmediateIdempotent (adjoinTuple K (Fin.append G.a' G.a''))).1
  have hKE : ∀ x ∈ K, x ∈ E := fun x hx => by
    rw [← SetLike.mem_coe, hE]; exact (hHenselImmediateIdempotent _).2.1 ((le_sup_left : K ≤ adjoinTuple K _) hx)
  have h2 : G.Q₂ τ ∈ E := by rw [← SetLike.mem_coe, hE]; exact (G.hensQ τ).1
  have h3 : G.Q₃ τ ∈ E := by rw [← SetLike.mem_coe, hE]; exact (G.hensQ τ).2
  refine ⟨?_, ?_⟩
  · rw [← hE]; exact E.div_mem (E.sub_mem h2 h3) (E.mul_mem (hKE _ ϖ.2) (hKE _ hnK))
  · have hpos : 0 < ‖(ϖ : Ω)‖ * ‖C.logNormalizer i‖ := mul_pos (norm_pos_iff.2 hϖ0) (norm_pos_iff.2 hn0)
    rw [norm_div, norm_mul, div_le_one hpos, norm_sub_rev]
    calc ‖G.Q₃ τ - G.Q₂ τ‖ ≤ G.θ * ‖G.Q₂ τ‖ := G.near τ
      _ ≤ max G.θ 0 * ‖C.logNormalizer i‖ := by
        rw [G.norm_rightPoint, hτ]; exact mul_le_mul (le_max_left _ _) htn (norm_nonneg _) (le_max_right _ _)
      _ ≤ ‖(ϖ : Ω)‖ * ‖C.logNormalizer i‖ := mul_le_mul_of_nonneg_right hϖ (norm_nonneg _)

theorem toAlgEquiv_div_mem_henselization (hHenselImmediateIdempotent : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω (normValuation Ω)) (Φ : IsometricFamily K a) (C : MonomialChart (normValuation Ω) K) (i : Fin C.r) :
    Φ.g (C.x i) / C.x i ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a) ∧ ‖Φ.g (C.x i) / C.x i‖ ≤ 1 := by
  obtain ⟨E, hE⟩ := (hHenselImmediateIdempotent (adjoinTuple K a)).1
  have hx : C.x i ∈ K := C.mem_field_of_mem_localRing (C.x_mem i).1
  have h1 : C.x i ∈ E := by
    rw [← SetLike.mem_coe, hE]; exact (hHenselImmediateIdempotent _).2.1 ((le_sup_left : K ≤ adjoinTuple K a) hx)
  have h2 : Φ.g (C.x i) ∈ E := by
    rw [← SetLike.mem_coe, hE, ← Φ.hens_eq]; exact ⟨_, (hHenselImmediateIdempotent _).2.1 ((le_sup_left : K ≤ adjoinTuple K a) hx), rfl⟩
  refine ⟨by rw [← hE]; exact E.div_mem h2 h1, ?_⟩
  rw [norm_div, Φ.iso, div_self (norm_ne_zero_iff.2 (C.monomialCoordinates_ne_zero i))]

end DominatingCharts
end Desingularization.SemistableReduction.FormalFlows
