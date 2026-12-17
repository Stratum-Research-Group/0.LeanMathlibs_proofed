import Desingularization.SemistableReduction.EquivariantFamilies.PullbackRingIntegrallyClosed
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.UnitBallLifting Desingularization.SemistableReduction.EquivariantActions.ChartExtension
namespace FieldRangeEnvelope
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_le_one_of_mem_adjoin (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) {L : IntermediateField k Ω} (φ : L →ₐ[k] Ω)
    (s : Set L) (hs : ∀ h ∈ s, ‖φ h‖ ≤ 1) : ∀ y ∈ Algebra.adjoin k s, ‖φ y‖ ≤ 1 := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r => rw [AlgHom.commutes]; exact hk r
  | add x y _ _ hx hy => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  | mul x y _ _ hx hy => rw [map_mul, norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

def normLtOneIdeal {L : IntermediateField k Ω} (φ : L →ₐ[k] Ω) (B : Subalgebra k L) (hB : ∀ y ∈ B, ‖φ y‖ ≤ 1) : Ideal B where
  carrier := {x | ‖φ (x : L)‖ < 1}
  add_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, map_add] at hx hy ⊢
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul, norm_mul] at hx ⊢
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hB _ c.2)) hx

theorem exists_finset_norm_lt_one_of_norm_eq (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) {L : IntermediateField k Ω} (φ : L →ₐ[k] Ω) (H₀ : Finset L)
    (h1 : ∀ h ∈ H₀, ‖φ h‖ ≤ 1) (T : Finset Ω) (hT : ∀ t ∈ T, ∃ y : L, φ y = t) :
    ∃ H : Finset L, H₀ ⊆ H ∧ (∀ t ∈ T, ∃ h ∈ H, φ h = t) ∧ ∀ ϑ : L →ₐ[k] Ω, (∀ h ∈ H, ‖ϑ h‖ = ‖φ h‖) →
      ∀ y ∈ Algebra.adjoin k (H₀ : Set L), ‖φ y‖ < 1 → ‖ϑ y‖ < 1 := by
  classical
  set B : Subalgebra k L := Algebra.adjoin k (H₀ : Set L) with hBdef
  have hB : ∀ y ∈ B, ‖φ y‖ ≤ 1 := norm_le_one_of_mem_adjoin hk φ _ h1
  have hfg : B.FG := Subalgebra.fg_adjoin_finset H₀
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hfg
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (normLtOneIdeal φ B hB) : (normLtOneIdeal φ B hB).FG)
  choose! g hg using hT
  refine ⟨H₀ ∪ G.image (fun x : B => (x : L)) ∪ T.image g, ?_, ?_, ?_⟩
  · intro h hh; exact Finset.mem_union_left _ (Finset.mem_union_left _ hh)
  · intro t ht
    exact ⟨g t, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht), hg t ht⟩
  · intro ϑ hϑ y hy hy1
    have hϑB : ∀ z ∈ B, ‖ϑ z‖ ≤ 1 := norm_le_one_of_mem_adjoin hk ϑ _ fun h hh => by
      rw [hϑ h (Finset.mem_union_left _ (Finset.mem_union_left _ hh))]; exact h1 h hh
    have hmem : (⟨y, hy⟩ : B) ∈ normLtOneIdeal φ B hB := hy1
    rw [← hG] at hmem
    suffices key : ∀ x ∈ Submodule.span B (G : Set B), ‖ϑ ((x : B) : L)‖ < 1 from key _ hmem
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      have hxI : x ∈ normLtOneIdeal φ B hB := by rw [← hG]; exact Submodule.subset_span hx
      have hxH : (x : L) ∈ H₀ ∪ G.image (fun x : B => (x : L)) ∪ T.image g :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
      rw [hϑ _ hxH]; exact hxI
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Subalgebra.coe_add, map_add]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
    | smul c x _ hx =>
      rw [smul_eq_mul, Subalgebra.coe_mul, map_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hϑB _ c.2)) hx

theorem ne_zero_of_norm_eq_one {z : Ω} (h : ‖z‖ = 1) : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; exact zero_ne_one h

theorem exists_eq_evalAt_div_of_mem_productChartRing {B₀ : Subalgebra k Ω} {L : IntermediateField k Ω} (R : MonomialChart (normValuation Ω) L)
    (hR : (R.R : Set Ω) = localizationSetAtCenter (normValuation Ω) B₀) {M : ℕ} (d : Fin M → Ω) {u : Ω} (hu : u ∈ productChartRing R d) :
    ∃ p q : MvPolynomial (Fin M) B₀, ‖evalAt B₀ d q‖ = 1 ∧ u = evalAt B₀ d p / evalAt B₀ d q := by
  obtain ⟨pg, ph, hh, rfl⟩ := exists_eq_evalAt_div_evalAt hu
  have hc : ∀ (pp : MvPolynomial (Fin M) R.R) α, ∃ g h : B₀, ‖B₀.val h‖ = 1 ∧
      ((pp.coeff α : R.R) : Ω) = B₀.val g / B₀.val h := by
    intro pp α
    have hm : ((pp.coeff α : R.R) : Ω) ∈ localizationSetAtCenter (normValuation Ω) B₀ := by rw [← hR]; exact (pp.coeff α).2
    obtain ⟨g, hg, h, hh', w1, e⟩ := hm
    exact ⟨⟨g, hg⟩, ⟨h, hh'⟩, norm_eq_one_of_normValuation_eq_one w1, e⟩
  obtain ⟨e1, p, he1, hp⟩ := exists_clear_denominators d B₀.val pg (hc pg)
  obtain ⟨e2, q, he2, hq⟩ := exists_clear_denominators d B₀.val ph (hc ph)
  rw [← evalAt_eq_evalMapped_val] at hp hq
  have n1 : ((e1 : B₀) : Ω) ≠ 0 := ne_zero_of_norm_eq_one he1
  have n2 : ((e2 : B₀) : Ω) ≠ 0 := ne_zero_of_norm_eq_one he2
  have nh : evalAt R.R d ph ≠ 0 := ne_zero_of_norm_eq_one hh
  refine ⟨p * MvPolynomial.C e2, q * MvPolynomial.C e1, ?_, ?_⟩
  · rw [map_mul, evalAt_C, hq, norm_mul, norm_mul]
    have h1' : ‖((e1 : B₀) : Ω)‖ = 1 := he1
    rw [he2, hh, h1']; norm_num
  · rw [map_mul, map_mul, evalAt_C, evalAt_C, hp, hq]
    simp only [Subalgebra.coe_val]
    field_simp

end
end FieldRangeEnvelope
end Desingularization.SemistableReduction.EquivariantActions
