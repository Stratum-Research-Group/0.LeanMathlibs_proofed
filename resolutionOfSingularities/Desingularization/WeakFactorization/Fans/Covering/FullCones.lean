import Desingularization.WeakFactorization.Fans.Covering.LinearIndependence
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Covering
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

structure IsFanConeSet (C : Finset (Finset (Fin m → ℤ))) : Prop where
  subset_mem : ∀ σ ∈ C, ∀ τ ⊆ σ, τ ∈ C
  linearIndependent : ∀ σ ∈ C, LinearIndependentGens σ
  cone_inter : ∀ σ ∈ C, ∀ τ ∈ C, rationalCone σ ∩ rationalCone τ = rationalCone (σ ∩ τ)

structure CoversCones (C C₀ : Finset (Finset (Fin m → ℤ))) : Prop where
  exists_mem_cone : ∀ σ₀ ∈ C₀, ∀ x ∈ rationalCone σ₀, ∃ σ ∈ C, x ∈ rationalCone σ
  exists_cone_superset : ∀ σ ∈ C, ∃ τ ∈ C₀, rationalCone σ ⊆ rationalCone τ

section
variable {C C₀ : Finset (Finset (Fin m → ℤ))} (hC : IsFanConeSet C) (h₀ : IsFanConeSet C₀) (hR : CoversCones C C₀)
include hC h₀ hR

theorem exists_cone_mem_of_mem {σ₀ : Finset (Fin m → ℤ)} (hσ₀ : σ₀ ∈ C₀) {y : Fin m → ℚ} (hy : y ∈ rationalCone σ₀) :
    ∃ γ ∈ C, rationalCone γ ⊆ rationalCone σ₀ ∧ y ∈ rationalCone γ := by
  obtain ⟨σ, hσ, hyσ⟩ := hR.exists_mem_cone σ₀ hσ₀ y hy
  obtain ⟨τ, hτ, hστ⟩ := hR.exists_cone_superset σ hσ
  have hyτ : y ∈ rationalCone (σ₀ ∩ τ) := by
    rw [← h₀.cone_inter σ₀ hσ₀ τ hτ]
    exact ⟨hy, hστ hyσ⟩
  have hgen : ∀ w ∈ σ, toRatVec w ∈ rationalCone τ := fun w hw => hστ (generator_mem_cone hw)
  have hmem := mem_cone_filter_of_mem_face (h₀.linearIndependent τ hτ) Finset.inter_subset_right hgen hyσ hyτ
  refine ⟨σ.filter (fun w => toRatVec w ∈ rationalCone (σ₀ ∩ τ)),
    hC.subset_mem σ hσ _ (Finset.filter_subset _ _), ?_, hmem⟩
  refine (cone_subset_of_generators_mem (t := σ₀ ∩ τ) ?_).trans (cone_mono Finset.inter_subset_left)
  intro w hw
  exact (Finset.mem_filter.mp hw).2

theorem exists_ssubset_of_card_lt {σ₀ : Finset (Fin m → ℤ)} (hσ₀ : σ₀ ∈ C₀) {γ : Finset (Fin m → ℤ)} (hγ : γ ∈ C)
    (hγs : rationalCone γ ⊆ rationalCone σ₀) (hcard : γ.card < σ₀.card) :
    ∃ α ∈ C, γ ⊂ α ∧ rationalCone α ⊆ rationalCone σ₀ := by
  have hγi := hC.linearIndependent γ hγ
  have hσi := h₀.linearIndependent σ₀ hσ₀
  obtain ⟨v, hv, hvs⟩ : ∃ v ∈ σ₀, ¬ ∃ c : (Fin m → ℤ) → ℚ, toRatVec v = ∑ u ∈ γ, c u • toRatVec u := by
    by_contra hne
    push_neg at hne
    exact absurd (card_le_of_mem_span hσi hne) (not_le.mpr hcard)
  obtain ⟨z, hz⟩ : ∃ z : Fin m → ℚ, z = ∑ u ∈ γ, toRatVec u := ⟨_, rfl⟩
  have hzγ : z ∈ rationalCone γ := hz ▸ sum_generators_mem_cone γ
  have hzσ : z ∈ rationalCone σ₀ := hγs hzγ
  have hwσ : toRatVec v ∈ rationalCone σ₀ := generator_mem_cone hv
  have hpt : ∀ t : ℚ, 0 < t → ∃ β ∈ C, rationalCone β ⊆ rationalCone σ₀ ∧ z + t • toRatVec v ∈ rationalCone β :=
    fun t ht => exists_cone_mem_of_mem hC h₀ hR hσ₀ (add_mem_cone hzσ (smul_mem_cone ht.le hwσ))
  obtain ⟨β, hβ, hβs, hβt⟩ : ∃ β ∈ C, rationalCone β ⊆ rationalCone σ₀ ∧
      ∀ ε : ℚ, 0 < ε → ∃ t : ℚ, 0 < t ∧ t < ε ∧ z + t • toRatVec v ∈ rationalCone β := by
    by_contra hne
    push_neg at hne
    let g : Finset (Fin m → ℤ) → ℚ := fun β =>
      if h : β ∈ C ∧ rationalCone β ⊆ rationalCone σ₀ then Classical.choose (hne β h.1 h.2) else 1
    have hgpos : ∀ β, 0 < g β := by
      intro β
      simp only [g]
      split_ifs with h
      · exact (Classical.choose_spec (hne β h.1 h.2)).1
      · exact one_pos
    obtain ⟨β₀, -, hβ₀⟩ := C.exists_min_image g ⟨γ, hγ⟩
    obtain ⟨β, hβ, hβs, hβt⟩ := hpt (g β₀ / 2) (half_pos (hgpos β₀))
    have hgβ : g β = Classical.choose (hne β hβ hβs) := by
      simp only [g, dif_pos (And.intro hβ hβs)]
    have hlt : g β₀ / 2 < Classical.choose (hne β hβ hβs) := by
      rw [← hgβ]
      linarith [hβ₀ β hβ, hgpos β₀]
    exact (Classical.choose_spec (hne β hβ hβs)).2 (g β₀ / 2) (half_pos (hgpos β₀)) hlt hβt
  have hzβ : z ∈ rationalCone β := mem_cone_of_forall_pos_add_smul_mem (hC.linearIndependent β hβ) hβt
  have hinter : z ∈ rationalCone (γ ∩ β) := by
    rw [← hC.cone_inter γ hγ β hβ]
    exact ⟨hzγ, hzβ⟩
  have hsub : γ ⊆ β := fun u hu =>
    (Finset.mem_inter.mp (subset_of_sum_mem_cone hγi Finset.inter_subset_left (hz ▸ hinter) hu)).2
  refine ⟨β, hβ, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩, hβs⟩
  intro hγβ
  obtain ⟨t, ht, -, hmem⟩ := hβt 1 one_pos
  rw [← hγβ] at hmem
  obtain ⟨c, -, hc⟩ := mem_cone_iff.mp hmem
  apply hvs
  refine ⟨fun u => t⁻¹ * (c u - 1), ?_⟩
  have hdiff : t • toRatVec v = ∑ u ∈ γ, (c u - 1) • toRatVec u := by
    simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
    rw [← hc, hz]
    abel
  calc toRatVec v = t⁻¹ • (t • toRatVec v) := by
        rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    _ = ∑ u ∈ γ, (t⁻¹ * (c u - 1)) • toRatVec u := by
        rw [hdiff, Finset.smul_sum]
        simp only [smul_smul]

theorem card_eq_of_maximal {σ₀ : Finset (Fin m → ℤ)} (hσ₀ : σ₀ ∈ C₀) {γ : Finset (Fin m → ℤ)} (hγ : γ ∈ C)
    (hγs : rationalCone γ ⊆ rationalCone σ₀) (hmax : ∀ α ∈ C, γ ⊆ α → rationalCone α ⊆ rationalCone σ₀ → α = γ) : γ.card = σ₀.card := by
  refine le_antisymm (card_le_of_independent_of_cone_subset (hC.linearIndependent γ hγ) hγs) ?_
  by_contra hlt
  push_neg at hlt
  obtain ⟨α, hα, hγα, hαs⟩ := exists_ssubset_of_card_lt hC h₀ hR hσ₀ hγ hγs hlt
  exact (Finset.ssubset_iff_subset_ne.mp hγα).2 (hmax α hα hγα.subset hαs).symm

theorem exists_full_cone_of_covers {σ₀ : Finset (Fin m → ℤ)} (hσ₀ : σ₀ ∈ C₀) {x : Fin m → ℚ} (hx : x ∈ rationalCone σ₀) :
    ∃ σ ∈ C, rationalCone σ ⊆ rationalCone σ₀ ∧ σ.card = σ₀.card ∧ x ∈ rationalCone σ := by
  obtain ⟨γ, hγ, hγs, hxγ⟩ := exists_cone_mem_of_mem hC h₀ hR hσ₀ hx
  obtain ⟨α, hαS, hαmax⟩ := (C.filter (fun α => γ ⊆ α ∧ rationalCone α ⊆ rationalCone σ₀)).exists_max_image
    Finset.card ⟨γ, Finset.mem_filter.mpr ⟨hγ, Finset.Subset.refl γ, hγs⟩⟩
  obtain ⟨hα, hγα, hαs⟩ := Finset.mem_filter.mp hαS
  refine ⟨α, hα, hαs, card_eq_of_maximal hC h₀ hR hσ₀ hα hαs ?_, cone_mono hγα hxγ⟩
  intro α' hα' hαα' hα's
  exact (Finset.eq_of_subset_of_card_le hαα'
    (hαmax α' (Finset.mem_filter.mpr ⟨hα', hγα.trans hαα', hα's⟩))).symm

end

private theorem linearIndependentGens_of_basis {σ : Finset (Fin m → ℤ)} (b : Module.Basis (Fin m) ℤ (Fin m → ℤ))
    (hb : (σ : Set (Fin m → ℤ)) ⊆ Set.range b) : LinearIndependentGens σ := by
  have hZ : LinearIndependent ℤ (fun v : (σ : Set (Fin m → ℤ)) => (v : Fin m → ℤ)) := by
    choose f hf using fun v : (σ : Set (Fin m → ℤ)) => hb v.2
    have hinj : Function.Injective f := by
      intro v w h
      apply Subtype.ext
      rw [← hf v, ← hf w, h]
    have := b.linearIndependent.comp f hinj
    convert this using 1
    funext v
    exact (hf v).symm
  have hZQ : LinearIndependent ℤ (fun v : (σ : Set (Fin m → ℤ)) => toRatVec (v : Fin m → ℤ)) := by
    rw [linearIndependent_iff'] at hZ ⊢
    intro s g hs i hi
    apply hZ s g _ i hi
    funext j
    have := congrFun hs j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at this ⊢
    simp only [toRatVec, zsmul_eq_mul, smul_eq_mul] at this ⊢
    exact_mod_cast this
  unfold LinearIndependentGens
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).mp hZQ

theorem isFanConeSet_cones (Δ : RegularFan m) : IsFanConeSet Δ.cones := by
  refine ⟨Δ.face_mem, fun σ hσ => ?_, Δ.cone_inter⟩
  obtain ⟨b, hb⟩ := Δ.unimodular σ hσ
  exact linearIndependentGens_of_basis b hb

theorem coversCones_of_refines {Δ₀ A : RegularFan m} (h : A.IsRefinement Δ₀) : CoversCones A.cones Δ₀.cones := by
  obtain ⟨hsupp, hcov⟩ := h
  refine ⟨fun σ₀ hσ₀ x hx => ?_, hcov⟩
  have hxs : x ∈ Δ₀.support := by
    unfold RegularFan.support
    exact Set.mem_iUnion₂.mpr ⟨σ₀, hσ₀, hx⟩
  rw [← hsupp] at hxs
  unfold RegularFan.support at hxs
  obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp hxs
  exact ⟨σ, hσ, hxσ⟩

theorem exists_cone_of_refines {Δ₀ A : RegularFan m} (hA : A.IsRefinement Δ₀) {σ₀ : Finset (Fin m → ℤ)} (h0 : σ₀ ∈ Δ₀.cones)
    {x : Fin m → ℚ} (hx : x ∈ rationalCone σ₀) :
    ∃ σ ∈ A.cones, rationalCone σ ⊆ rationalCone σ₀ ∧ σ.card = σ₀.card ∧ x ∈ rationalCone σ := by
  exact exists_full_cone_of_covers (isFanConeSet_cones A) (isFanConeSet_cones Δ₀) (coversCones_of_refines hA) h0 hx

theorem exists_cone_of_refines' : ∀ {m : ℕ} (Δ₀ A : RegularFan m), A.IsRefinement Δ₀ → ∀ σ₀ ∈ Δ₀.cones, ∀ x ∈ rationalCone σ₀,
    ∃ σ ∈ A.cones, rationalCone σ ⊆ rationalCone σ₀ ∧ σ.card = σ₀.card ∧ x ∈ rationalCone σ := by
  intro m Δ₀ A hA σ₀ h0 x hx
  exact exists_cone_of_refines hA h0 hx

theorem card_le_of_cone_subset {A : RegularFan m} {σ σ₀ : Finset (Fin m → ℤ)} (hσ : σ ∈ A.cones) (h : rationalCone σ ⊆ rationalCone σ₀) :
    σ.card ≤ σ₀.card := by
  exact card_le_of_independent_of_cone_subset ((isFanConeSet_cones A).linearIndependent σ hσ) h

end Desingularization.WeakFactorization.Fans.Covering
