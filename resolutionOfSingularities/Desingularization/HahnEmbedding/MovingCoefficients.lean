import Desingularization.HahnEmbedding.HahnSeriesAlgClosed

open Set Polynomial

namespace Desingularization.AbsorbingWords
universe u v

namespace HahnSeriesApproximation
variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem norm_mul_sub_mul_lt {x y x' y' : F} (h : ‖y - x‖ < ‖x‖) (h' : ‖y' - x'‖ < ‖x'‖) :
    ‖y * y' - x * x'‖ < ‖x * x'‖ := by
  have hx : 0 < ‖x‖ := (norm_nonneg _).trans_lt h
  have hx' : 0 < ‖x'‖ := (norm_nonneg _).trans_lt h'
  refine norm_sub_lt_of_lt_of_lt (b := y * x') ?_ ?_
  · rw [← mul_sub, norm_mul, norm_mul, norm_eq_of_norm_sub_lt h]
    exact mul_lt_mul_of_pos_left h' hx
  · rw [← sub_mul, norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_right h hx'

theorem norm_inv_sub_inv_lt {x y : F} (h : ‖y - x‖ < ‖x‖) : ‖y⁻¹ - x⁻¹‖ < ‖x⁻¹‖ := by
  have hx : 0 < ‖x‖ := (norm_nonneg _).trans_lt h
  have hy := norm_eq_of_norm_sub_lt h
  have hx0 : x ≠ 0 := norm_pos_iff.1 hx
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hy ▸ hx)
  rw [inv_sub_inv hy0 hx0, norm_div, norm_mul, hy, norm_sub_rev, norm_inv,
    div_lt_iff₀ (mul_pos hx hx), inv_mul_cancel_left₀ hx.ne']
  exact h

theorem norm_eval₂_sub_lt_norm_eval₂ {E : Type*} [Field E] [IsAlgClosed E] (φ : E →+* F) {b b' : F}
    (h : ∀ c, ‖b' - b‖ < ‖b - φ c‖) {p : E[X]} (hp : p ≠ 0) :
    ‖p.eval₂ φ b' - p.eval₂ φ b‖ < ‖p.eval₂ φ b‖ := by
  rw [(IsAlgClosed.splits p).eq_prod_roots, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C]
  refine norm_mul_sub_mul_lt (by simpa using hp) ?_
  induction p.roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, eval₂_mul, eval₂_mul]
    exact norm_mul_sub_mul_lt (by simpa using h a) ih

theorem exists_subfield_ringHom_close {E : Type*} [Field E] [IsAlgClosed E] (φ : E →+* F) {b b' : F}
    (h : ∀ c, ‖b' - b‖ < ‖b - φ c‖) :
    ∃ (L : Subfield F) (σ : L →+* F), (∀ x : L, x ≠ 0 → ‖σ x - x‖ < ‖(x : F)‖) ∧
      (∃ hb : b ∈ L, σ ⟨b, hb⟩ = b') ∧ ∀ c, ∃ hc : φ c ∈ L, σ ⟨φ c, hc⟩ = φ c := by
  have h1 : Function.Injective (eval₂RingHom φ b) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra h0
    have := (norm_nonneg _).trans_lt (norm_eval₂_sub_lt_norm_eval₂ φ h h0)
    exact (norm_pos_iff.1 this) hp
  have h2 : Function.Injective (eval₂RingHom φ b') := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra h0
    have h3 := norm_eval₂_sub_lt_norm_eval₂ φ h h0
    have := (norm_nonneg _).trans_lt h3
    rw [← norm_eq_of_norm_sub_lt h3] at this
    exact (norm_pos_iff.1 this) hp
  let α : FractionRing E[X] →+* F := IsFractionRing.lift h1
  let β : FractionRing E[X] →+* F := IsFractionRing.lift h2
  have hα : ∀ p, α (algebraMap E[X] _ p) = p.eval₂ φ b := IsFractionRing.lift_algebraMap h1
  have hβ : ∀ p, β (algebraMap E[X] _ p) = p.eval₂ φ b' := IsFractionRing.lift_algebraMap h2
  let e : FractionRing E[X] ≃+* α.fieldRange :=
    RingEquiv.ofBijective α.rangeRestrictField α.rangeRestrictField_bijective
  let σ : α.fieldRange →+* F := β.comp e.symm.toRingHom
  have hσ : ∀ z, σ (e z) = β z := fun z => congrArg β (e.symm_apply_apply z)
  have hσ' : ∀ z x, α z = x → ∃ hx : x ∈ α.fieldRange, σ ⟨x, hx⟩ = β z := by
    rintro z _ rfl
    exact ⟨⟨z, rfl⟩, hσ z⟩
  refine ⟨α.fieldRange, σ, fun x hx => ?_, ?_, fun c => ?_⟩
  · obtain ⟨z, rfl⟩ := e.surjective x
    rw [hσ]
    change ‖β z - α z‖ < ‖α z‖
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := E[X]) z
    have hp : p ≠ 0 := by
      rintro rfl
      simp at hx
    rw [map_div₀, map_div₀, hα, hα, hβ, hβ, div_eq_mul_inv, div_eq_mul_inv]
    exact norm_mul_sub_mul_lt (norm_eval₂_sub_lt_norm_eval₂ φ h hp) (norm_inv_sub_inv_lt (norm_eval₂_sub_lt_norm_eval₂ φ h (nonZeroDivisors.ne_zero hq)))
  · have := hσ' (algebraMap E[X] _ X) b (by rw [hα, eval₂_X])
    rwa [hβ, eval₂_X] at this
  · have := hσ' (algebraMap E[X] _ (C c)) (φ c) (by rw [hα, eval₂_C])
    rwa [hβ, eval₂_C] at this

end HahnSeriesApproximation

theorem existsAutMovingCoeffNotMem_of_smallEmbeddingExtends (hSmallEmbeddingExtends : SmallEmbeddingExtendsToRingEquiv.{v}) : ExistsAutMovingCoeffNotMem.{u, v} := by
  intro k κ _ _ _ _ A _ b b' γ hγ _ hb'
  have : IsAlgClosed (RealHahnSeries κ) := hahnSeriesIsAlgClosed κ
  have : IsAlgClosed (RealHahnSeries A) := hahnSeriesIsAlgClosed A
  let φ : RealHahnSeries A →+* RealHahnSeries κ := RealHahnSeries.map (algebraMap A κ)
  have h : ∀ c, ‖b' - b‖ < ‖b - φ c‖ := fun c => by
    refine (RealHahnSeries.norm_lt_exp_neg_iff.2 fun δ hδ => ?_).trans_le
      (RealHahnSeries.exp_neg_le_norm_of_coeff_ne_zero (γ := γ) fun h0 => hγ ?_)
    · rw [RealHahnSeries.coeff_sub, hb' δ hδ, sub_self]
    · rw [RealHahnSeries.coeff_sub, sub_eq_zero] at h0
      rw [h0]
      exact (c.coeff γ).2
  obtain ⟨L, σ, hσ, ⟨hb, hσb⟩, hc⟩ := HahnSeriesApproximation.exists_subfield_ringHom_close φ h
  obtain ⟨ρ, hρ, hρσ⟩ := hSmallEmbeddingExtends (RealHahnSeries κ) (hahnSeriesSphericallyComplete κ) L σ hσ
  have hfix : ∀ c : RealHahnSeries κ, (∀ δ, c.coeff δ ∈ A) → ρ c = c := by
    intro c hcA
    let c' : RealHahnSeries A := RealHahnSeries.mk (fun δ => ⟨c.coeff δ, hcA δ⟩)
      (c.isWF_support_coeff.mono fun δ hδ h0 => hδ (Subtype.ext h0))
    have e : φ c' = c := RealHahnSeries.ext fun _ => rfl
    obtain ⟨h1, h2⟩ := hc c'
    rw [← e]
    exact (hρσ ⟨_, h1⟩).trans h2
  refine ⟨AlgEquiv.ofRingEquiv (f := ρ) fun a => hfix _ fun δ => ?_, hρ,
    (hρσ ⟨b, hb⟩).trans hσb, hfix⟩
  rw [RealHahnSeries.algebraMap_eq_C]
  by_cases hδ : δ = 0
  · rw [hδ, RealHahnSeries.coeff_C_zero]
    exact A.algebraMap_mem a
  · rw [RealHahnSeries.coeff_C_of_ne_zero hδ]
    exact A.zero_mem

end Desingularization.AbsorbingWords
