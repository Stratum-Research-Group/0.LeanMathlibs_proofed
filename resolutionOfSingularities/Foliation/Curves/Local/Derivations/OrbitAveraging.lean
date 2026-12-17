import Foliation.Curves.Local.Derivations.DecompositionGroup
import Foliation.Curves.Local.Derivations.HenselizationInCompletion

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem norm_sub_decompositionGroup_apply_le [IsUltrametricDist Ω] {h : Ω} (hh : h ∈ fixedByDecompositionGroup K)
    {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hσ : σ ∈ decompositionGroup K) (a : algClosureInCompletion K) :
    ‖h - ((σ a : algClosureInCompletion K) : Ω)‖ ≤ ‖h - (a : Ω)‖ := by
  by_contra hlt
  rw [not_le] at hlt
  set ε := ‖h - ((σ a : algClosureInCompletion K) : Ω)‖ with hεdef
  have hε : 0 < ε := lt_of_le_of_lt (norm_nonneg _) hlt
  obtain ⟨a', h1, h2⟩ := hh σ hσ ε hε
  have h3 : ‖((σ a' : algClosureInCompletion K) : Ω) - ((σ a : algClosureInCompletion K) : Ω)‖ = ‖(a' : Ω) - (a : Ω)‖ := by
    have := norm_decompositionGroup_apply hσ (a' - a)
    rw [_root_.map_sub] at this
    simpa using this
  have h4 : ‖(a' : Ω) - a‖ < ε := by
    have := IsUltrametricDist.norm_add_le_max ((a' : Ω) - h) (h - a)
    rw [sub_add_sub_cancel] at this
    refine lt_of_le_of_lt this (max_lt ?_ hlt)
    rw [norm_sub_rev]; exact h1
  have h5 := IsUltrametricDist.norm_add_le_max (h - ((σ a' : algClosureInCompletion K) : Ω))
    (((σ a' : algClosureInCompletion K) : Ω) - ((σ a : algClosureInCompletion K) : Ω))
  rw [sub_add_sub_cancel] at h5
  have : ε < ε := lt_of_le_of_lt h5 (max_lt h2 (h3 ▸ h4))
  exact lt_irrefl _ this

noncomputable def decompositionGroupOrbit (a : algClosureInCompletion K) : Finset (algClosureInCompletion K) := (decompositionGroup_orbit_finite a).toFinset

theorem mem_decompositionGroupOrbit {a b : algClosureInCompletion K} : b ∈ decompositionGroupOrbit a ↔ ∃ σ ∈ decompositionGroup K, σ a = b := by
  simp [decompositionGroupOrbit]

theorem self_mem_decompositionGroupOrbit (a : algClosureInCompletion K) : a ∈ decompositionGroupOrbit a := mem_decompositionGroupOrbit.mpr ⟨_, refl_mem_decompositionGroup, rfl⟩

theorem decompositionGroupOrbit_image {τ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hτ : τ ∈ decompositionGroup K) (a : algClosureInCompletion K) [DecidableEq (algClosureInCompletion K)] :
    (decompositionGroupOrbit a).image τ = decompositionGroupOrbit a := by
  apply Finset.eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨σ, hσ, rfl⟩ := mem_decompositionGroupOrbit.mp hc
    exact mem_decompositionGroupOrbit.mpr ⟨σ.trans τ, trans_mem_decompositionGroup hσ hτ, rfl⟩
  · rw [Finset.card_image_of_injective _ τ.injective]

noncomputable def orbitAverage (a : algClosureInCompletion K) : algClosureInCompletion K := (((decompositionGroupOrbit a).card : ℕ) : algClosureInCompletion K)⁻¹ * ∑ b ∈ decompositionGroupOrbit a, b

theorem orbitAverage_fixed {τ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hτ : τ ∈ decompositionGroup K) (a : algClosureInCompletion K) : τ (orbitAverage a) = orbitAverage a := by
  classical
  unfold orbitAverage
  rw [_root_.map_mul, map_inv₀, _root_.map_natCast, _root_.map_sum]
  congr 1
  have := Finset.sum_image (f := fun x => x) (s := decompositionGroupOrbit a) (g := τ)
    (fun x _ y _ hxy => τ.injective hxy)
  rw [decompositionGroupOrbit_image hτ] at this
  exact this.symm

theorem orbitAverage_mem_Kh (a : algClosureInCompletion K) : ((orbitAverage a : algClosureInCompletion K) : Ω) ∈ henselizationField K :=
  ⟨(orbitAverage a).2, fun τ hτ => by rw [Subtype.coe_eta]; exact orbitAverage_fixed hτ a⟩

theorem coe_orbitAverage (a : algClosureInCompletion K) : ((orbitAverage a : algClosureInCompletion K) : Ω) =
    (((decompositionGroupOrbit a).card : ℕ) : Ω)⁻¹ * ∑ b ∈ decompositionGroupOrbit a, (b : Ω) := by
  unfold orbitAverage
  push_cast
  rfl

theorem norm_natCast_eq_one [CharZero k] (hS : IsCompletedAlgClosureSetup K) {m : ℕ} (hm : m ≠ 0) :
    ‖((m : ℕ) : Ω)‖ = 1 := by
  have := hS.norm_algebraMap_eq_one (m : k) (Nat.cast_ne_zero.mpr hm)
  rwa [_root_.map_natCast] at this

theorem norm_sub_orbitAverage_le [CharZero k] [IsUltrametricDist Ω] (hS : IsCompletedAlgClosureSetup K) {h : Ω}
    (hh : h ∈ fixedByDecompositionGroup K) (a : algClosureInCompletion K) : ‖h - ((orbitAverage a : algClosureInCompletion K) : Ω)‖ ≤ ‖h - (a : Ω)‖ := by
  have hne : (decompositionGroupOrbit a).Nonempty := ⟨a, self_mem_decompositionGroupOrbit a⟩
  have hm : (decompositionGroupOrbit a).card ≠ 0 := (Finset.card_pos.mpr hne).ne'
  have hmΩ : (((decompositionGroupOrbit a).card : ℕ) : Ω) ≠ 0 := by
    intro h0
    have := norm_natCast_eq_one (Ω := Ω) hS hm
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have heq : h - ((orbitAverage a : algClosureInCompletion K) : Ω) =
      (((decompositionGroupOrbit a).card : ℕ) : Ω)⁻¹ * ∑ b ∈ decompositionGroupOrbit a, (h - (b : Ω)) := by
    rw [coe_orbitAverage, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hmΩ]
  rw [heq, norm_mul, norm_inv, norm_natCast_eq_one hS hm, inv_one, one_mul]
  obtain ⟨c, hc, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun b : algClosureInCompletion K => h - (b : Ω))
  obtain ⟨σ, hσ, rfl⟩ := mem_decompositionGroupOrbit.mp hc
  exact hle.trans (norm_sub_decompositionGroup_apply_le hh hσ a)

theorem completionIn_subset_fixedByDecompositionGroup : completionIn K ⊆ fixedByDecompositionGroup K := by
  intro h hh σ hσ ε hε
  obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.mp hh ε hε
  refine ⟨⟨b, K_le_Ka K hb⟩, ?_, ?_⟩
  · rw [← dist_eq_norm]; exact hdist
  · rw [decompositionGroup_apply_of_mem hσ (a := ⟨b, K_le_Ka K hb⟩) hb, ← dist_eq_norm]; exact hdist

theorem fixedByDecompositionGroup_subset_completionIn (h : IsStandardSetup K) : fixedByDecompositionGroup K ⊆ completionIn K := by
  obtain ⟨hch, hU, hS⟩ := h
  have := hch; have := hU
  intro x hx
  have hcl : x ∈ closure (completionIn K) := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨b, hb, hdist⟩ := hS.dense_relAlgClosure.exists_dist_lt x hε
    refine ⟨((orbitAverage (⟨b, hb⟩ : algClosureInCompletion K) : algClosureInCompletion K) : Ω),
      Kh_subset_completionIn K ⟨hch, hU, hS⟩ (orbitAverage_mem_Kh _), ?_⟩
    rw [dist_eq_norm]
    rw [dist_eq_norm] at hdist
    exact lt_of_le_of_lt (norm_sub_orbitAverage_le hS hx ⟨b, hb⟩) hdist
  unfold completionIn at hcl ⊢
  rwa [closure_closure] at hcl

theorem henselisationFixedFieldAveraging_of_isStandardSetup (K : IntermediateField k Ω) (hK : IsStandardSetup K) : HenselisationFixedFieldAveraging K := by
  obtain ⟨hch, hU, hS⟩ := id hK
  have := hch; have := hU
  refine ⟨Kh_subset_completionIn K hK, Set.Subset.antisymm (fixedByDecompositionGroup_subset_completionIn hK) completionIn_subset_fixedByDecompositionGroup, ?_⟩
  intro a
  classical
  refine ⟨(decompositionGroupOrbit a).map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · ext b
    simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Finset.mem_coe,
      mem_decompositionGroupOrbit, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, ⟨σ, hσ, rfl⟩, rfl⟩; exact ⟨σ, hσ, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩; exact ⟨σ a, ⟨σ, hσ, rfl⟩, rfl⟩
  · rw [Finset.card_map, Finset.sum_map, Function.Embedding.coe_subtype, ← coe_orbitAverage]
    exact orbitAverage_mem_Kh a
  · intro x hx
    rw [Finset.card_map, Finset.sum_map, Function.Embedding.coe_subtype, ← coe_orbitAverage]
    exact nu_le_of_norm_le (norm_sub_orbitAverage_le hS hx a)

theorem henselisationFixedFieldAveraging_of_std (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) : HenselisationFixedFieldAveraging K :=
  henselisationFixedFieldAveraging_of_isStandardSetup K h.1

theorem exists_mem_Kh_approx (K : IntermediateField k Ω) (h : IsStandardSetup K) (L L' : IntermediateField k Ω)
    (hL' : L' ≤ K) (hL : L = relAlgClosure L') (x : Ω) (hx : x ∈ completionIn K) (a : Ω) (ha : a ∈ L) :
    ∃ a' ∈ L, a' ∈ henselizationField K ∧ addVal (x - a) ≤ addVal (x - a') := by
  obtain ⟨hch, hU, hS⟩ := h
  have := hch; have := hU
  have haL' : a ∈ relAlgClosure L' := hL ▸ ha
  have haKa : a ∈ algClosureInCompletion K := relAlgClosure_mono hL' haL'
  set A : algClosureInCompletion K := ⟨a, haKa⟩
  refine ⟨((orbitAverage A : algClosureInCompletion K) : Ω), ?_, orbitAverage_mem_Kh A, nu_le_of_norm_le
    (norm_sub_orbitAverage_le hS (completionIn_subset_fixedByDecompositionGroup hx) A)⟩
  rw [coe_orbitAverage, hL]
  refine mul_mem (inv_mem (natCast_mem _ _)) (sum_mem fun b hb => ?_)
  obtain ⟨σ, hσ, rfl⟩ := mem_decompositionGroupOrbit.mp hb
  exact decompositionGroup_apply_mem_relAlgClosure hσ hL' haL'

end Foliation.Curves.Local.Derivations
