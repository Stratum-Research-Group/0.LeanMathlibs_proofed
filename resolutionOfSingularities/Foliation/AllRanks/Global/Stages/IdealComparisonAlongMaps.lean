import Foliation.AllRanks.Global.Stages.NextChartsCover

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u v

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem map_mem_spanIn_image {M M' : Type v} [CommRing M] [CommRing M'] (σ : M →+* M') (π : M →+* E) (π' : M' →+* E)
    (hπ : ∀ m, π' (σ m) = π m) (Bh : Subalgebra k E) (hBh : ∀ m, π' m ∈ Bh) (A : Ideal M) :
    ∀ t ∈ A.map σ, π' t ∈ spanIn Bh (π '' (A : Set M)) := by
  intro t ht
  have ht' : t ∈ Ideal.span (σ '' (A : Set M)) := ht
  clear ht
  induction ht' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [hπ]; exact Submodule.subset_span ⟨a, ha, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_eq_mul, map_mul]
    have := (Submodule.span Bh (π '' (A : Set M))).smul_mem (⟨π' c, hBh c⟩ : Bh) hx
    rwa [Algebra.smul_def] at this

theorem spanIn_le_of_local {M M' : Type v} [CommRing M] [CommRing M'] (σ : M →+* M') (π : M →+* E) (π' : M' →+* E)
    (hπ : ∀ m, π' (σ m) = π m) (Bh : Subalgebra k E) (hBh : ∀ m, π' m ∈ Bh) (A : Ideal M) (A' : Ideal M')
    (hloc : ∀ P : Ideal M', P.IsPrime → RingHom.ker π' ≤ P →
      (∀ y ∈ A', ∃ u ∉ P, u * y ∈ A.map σ) ∨ (∃ z ∈ A, σ z ∉ P)) :
    spanIn Bh (π' '' (A' : Set M')) ⊆ spanIn Bh (π '' (A : Set M)) := by
  have hBase := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  let φ : M' →+* Bh := π'.codRestrict Bh hBh
  intro x hx
  have hx' : x ∈ Submodule.span Bh (π' '' (A' : Set M')) := hx
  clear hx
  show x ∈ Submodule.span Bh (π '' (A : Set M))
  refine Submodule.span_le.2 ?_ hx'
  rintro _ ⟨y, hy, rfl⟩
  refine (hBase.span_local).2 (fun R hR => ?_)
  obtain ⟨Q, hQ, rfl⟩ := hR
  have hP : (Q.comap φ).IsPrime := Ideal.comap_isPrime φ Q
  have hker : RingHom.ker π' ≤ Q.comap φ := by
    intro m hm
    rw [RingHom.mem_ker] at hm
    show φ m ∈ Q
    have : φ m = 0 := Subtype.ext hm
    rw [this]; exact Q.zero_mem
  have hnot : ∀ u : M', u ∉ Q.comap φ → IsUnitIn (localizationAt Bh Q) (π' u) := by
    intro u hu
    refine isUnitIn_locE_of_not_mem Q hQ (hBh u) ?_
    rintro ⟨w, hw, hwe⟩
    apply hu
    show φ u ∈ Q
    have : φ u = w := Subtype.ext hwe.symm
    rw [this]; exact hw
  have hBR : ∀ b ∈ Bh, b ∈ localizationAt Bh Q := fun b hb => le_locE_self Bh Q hb
  rcases hloc _ hP hker with h1 | ⟨z, hz, hzP⟩
  · obtain ⟨u, hu, huy⟩ := h1 y hy
    have hUy := map_mem_spanIn_image σ π π' hπ Bh hBh A _ huy
    have hU := hnot u hu
    have e1 : π' y = (π' u)⁻¹ * π' (u * y) := by
      rw [map_mul, ← mul_assoc, inv_mul_cancel₀ hU.2.1, one_mul]
    rw [e1]
    have h2 : π' (u * y) ∈ spanIn (localizationAt Bh Q) (π '' (A : Set M)) := spanIn_subset_of_le' (le_locE_self Bh Q) hUy
    have := (Submodule.span (localizationAt Bh Q) (π '' (A : Set M))).smul_mem (⟨_, hU.2.2⟩ : localizationAt Bh Q) h2
    rwa [Algebra.smul_def] at this
  · have hU := hnot (σ z) hzP
    rw [hπ] at hU
    have h2 : π z ∈ spanIn (localizationAt Bh Q) (π '' (A : Set M)) := Submodule.subset_span ⟨z, hz, rfl⟩
    have e1 : π' y = (π' y * (π z)⁻¹) * π z := by rw [mul_assoc, inv_mul_cancel₀ hU.2.1, mul_one]
    rw [e1]
    have hc : π' y * (π z)⁻¹ ∈ localizationAt Bh Q := Subalgebra.mul_mem _ (hBR _ (hBh y)) hU.2.2
    have := (Submodule.span (localizationAt Bh Q) (π '' (A : Set M))).smul_mem (⟨_, hc⟩ : localizationAt Bh Q) h2
    rwa [Algebra.smul_def] at this

end Foliation.AllRanks.Global.Stages

end
