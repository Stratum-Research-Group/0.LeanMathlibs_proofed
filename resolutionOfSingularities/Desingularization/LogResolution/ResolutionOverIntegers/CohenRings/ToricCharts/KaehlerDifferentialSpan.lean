import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace UnramifiedChart
open KaehlerDifferential

theorem mem_of_isUnit_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {N : Submodule R M} {a : R}
    (ha : IsUnit a) {z : M} (h : a • z ∈ N) : z ∈ N := by
  obtain ⟨v, rfl⟩ := ha
  have := N.smul_mem (↑v⁻¹ : R) h
  rwa [smul_smul, Units.inv_mul, one_smul] at this

section
variable {B : Type*} [CommRing B]

theorem kaehlerD_mem_span_sup_smul_top_of_mem_span (𝔪 : Ideal B) (G Y : Set B) (hG : Ideal.span G = 𝔪) {x : B} (hx : x ∈ Ideal.span G) :
    D ℤ B x ∈ Submodule.span B (D ℤ B '' (G ∪ Y)) ⊔ 𝔪 • (⊤ : Submodule B Ω[B⁄ℤ]) := by
  induction hx using Submodule.span_induction with
  | mem g hg => exact Submodule.mem_sup_left (Submodule.subset_span ⟨g, Or.inl hg, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul b x hxs hx =>
    rw [smul_eq_mul, Derivation.leibniz]
    refine add_mem (Submodule.smul_mem _ b hx) (Submodule.mem_sup_right ?_)
    exact Submodule.smul_mem_smul (hG ▸ hxs) trivial

theorem exists_sub_one_mem_smul_mem_span_kaehlerD (𝔪 : Ideal B) [𝔪.IsMaximal] (G Y : Set B) (hG : Ideal.span G = 𝔪)
    (hY : Submodule.span (B ⧸ 𝔪) (Set.range fun y : Y => D ℤ (B ⧸ 𝔪) (Ideal.Quotient.mk 𝔪 y.1)) = ⊤)
    (hfin : Module.Finite B Ω[B⁄ℤ]) :
    ∃ r : B, r - 1 ∈ 𝔪 ∧ ∀ ω : Ω[B⁄ℤ], r • ω ∈ Submodule.span B (D ℤ B '' (G ∪ Y)) := by
  set N := Submodule.span B (D ℤ B '' (G ∪ Y)) with hN
  let φ := KaehlerDifferential.map ℤ ℤ B (B ⧸ 𝔪)
  have hA : ∀ z : Ω[(B ⧸ 𝔪)⁄ℤ], ∃ η ∈ Submodule.span B (D ℤ B '' Y), φ η = z := by
    intro z
    have hz : z ∈ Submodule.span (B ⧸ 𝔪) (Set.range fun y : Y => D ℤ (B ⧸ 𝔪) (Ideal.Quotient.mk 𝔪 y.1)) := by
      rw [hY]; trivial
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, rfl⟩ := hz
      exact ⟨D ℤ B y.1, Submodule.subset_span ⟨y.1, y.2, rfl⟩, by simp [φ, Ideal.Quotient.algebraMap_eq]⟩
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add z w _ _ hz hw =>
      obtain ⟨a, ha, rfl⟩ := hz; obtain ⟨b, hb, rfl⟩ := hw
      exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
    | smul l z _ hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective l
      refine ⟨b • a, Submodule.smul_mem _ b ha, ?_⟩
      rw [map_smul, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
  have hB : ∀ ω : Ω[B⁄ℤ], φ ω = 0 → ω ∈ N ⊔ 𝔪 • (⊤ : Submodule B Ω[B⁄ℤ]) := by
    intro ω hω
    have hex := KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange ℤ B (B ⧸ 𝔪)
      Ideal.Quotient.mk_surjective
    have h0 : KaehlerDifferential.mapBaseChange ℤ B (B ⧸ 𝔪) (1 ⊗ₜ ω) = 0 := by
      rw [KaehlerDifferential.mapBaseChange_tmul, one_smul]; exact hω
    obtain ⟨c, hc⟩ := (hex _).1 h0
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ c
    rw [KaehlerDifferential.kerCotangentToTensor_toCotangent] at hc
    have hx𝔪 : (x : B) ∈ 𝔪 := by
      have h : algebraMap B (B ⧸ 𝔪) (x : B) = 0 := x.2
      exact Ideal.Quotient.eq_zero_iff_mem.1 h
    have h1 : (1 : B ⧸ 𝔪) ⊗ₜ[B] (ω - D ℤ B x) = 0 := by
      rw [TensorProduct.tmul_sub, ← hc, sub_self]
    have h2 := congrArg (TensorProduct.quotTensorEquivQuotSMul Ω[B⁄ℤ] 𝔪) h1
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero,
      Submodule.Quotient.mk_eq_zero] at h2
    have h3 : D ℤ B x ∈ N ⊔ 𝔪 • (⊤ : Submodule B Ω[B⁄ℤ]) := kaehlerD_mem_span_sup_smul_top_of_mem_span 𝔪 G Y hG (hG ▸ hx𝔪)
    have := add_mem (Submodule.mem_sup_right h2) h3
    rwa [sub_add_cancel] at this
  have key : (⊤ : Submodule B Ω[B⁄ℤ]) ≤ N ⊔ 𝔪 • (⊤ : Submodule B Ω[B⁄ℤ]) := by
    intro ω _
    obtain ⟨η, hη, hφ⟩ := hA (φ ω)
    have hηN : η ∈ N := Submodule.span_mono (Set.image_mono Set.subset_union_right) hη
    have h1 := hB (ω - η) (by rw [map_sub, hφ, sub_self])
    have := add_mem h1 (Submodule.mem_sup_left hηN)
    rwa [sub_add_cancel] at this
  obtain ⟨r, hr, hrN⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := 𝔪) (N := N)
    (N' := ⊤) (P := ⊤) hfin.fg_top le_rfl key
  exact ⟨r, hr, fun ω => hrN (Submodule.smul_mem_pointwise_smul ω r ⊤ trivial)⟩

end

section

theorem finite_kaehlerDifferential_of_finiteType {κ B : Type*} [Field κ] [CommRing B] [Algebra κ B] (hκ : Module.Finite κ Ω[κ⁄ℤ])
    (hB : Algebra.FiniteType κ B) : Module.Finite B Ω[B⁄ℤ] := by
  classical
  obtain ⟨s, hs⟩ := hB.out
  obtain ⟨g, hg⟩ := hκ.fg_top
  let S : Set Ω[B⁄ℤ] := D ℤ B '' (s : Set B) ∪ KaehlerDifferential.map ℤ ℤ κ B '' (g : Set Ω[κ⁄ℤ])
  have hSf : S.Finite := (s.finite_toSet.image _).union (g.finite_toSet.image _)
  refine ⟨⟨hSf.toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff, ← KaehlerDifferential.span_range_derivation ℤ B, Submodule.span_le]
  have hmap : ∀ ω : Ω[κ⁄ℤ], KaehlerDifferential.map ℤ ℤ κ B ω ∈ Submodule.span B S := by
    intro ω
    have hω : ω ∈ Submodule.span κ (g : Set Ω[κ⁄ℤ]) := by rw [hg]; trivial
    induction hω using Submodule.span_induction with
    | mem w hw => exact Submodule.subset_span (Or.inr ⟨w, hw, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul, ← algebraMap_smul B c]; exact Submodule.smul_mem _ _ ha
  rintro _ ⟨b, rfl⟩
  have hb : b ∈ Algebra.adjoin κ (s : Set B) := by rw [hs]; trivial
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span (Or.inl ⟨x, hx, rfl⟩)
  | algebraMap c =>
    rw [← KaehlerDifferential.map_D ℤ ℤ κ B]; exact hmap _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [Derivation.leibniz]; exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)

end

section
variable {B B' : Type*} [CommRing B] [CommRing B'] [Algebra B B']

theorem mem_span_kaehlerD_image_of_localization (M : Set B) (r u : B) (hr : ∀ ω : Ω[B⁄ℤ], r • ω ∈ Submodule.span B (D ℤ B '' M))
    (hu : IsUnit (algebraMap B B' u)) (hru : IsUnit (algebraMap B B' r))
    (hloc : ∀ β : B', ∃ n : ℕ, ∃ x : B, algebraMap B B' (u ^ n) * β = algebraMap B B' x) :
    ∀ ω' : Ω[B'⁄ℤ], ω' ∈ Submodule.span B' (D ℤ B' '' (algebraMap B B' '' M)) := by
  set N' := Submodule.span B' (D ℤ B' '' (algebraMap B B' '' M))
  have hmapN : ∀ ω ∈ Submodule.span B (D ℤ B '' M), KaehlerDifferential.map ℤ ℤ B B' ω ∈ N' := by
    intro ω hω
    induction hω using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨m, hm, rfl⟩ := hw
      rw [KaehlerDifferential.map_D]
      exact Submodule.subset_span ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul, ← algebraMap_smul B' c]; exact Submodule.smul_mem _ _ ha
  have ha : ∀ x : B, D ℤ B' (algebraMap B B' x) ∈ N' := by
    intro x
    have h1 := hmapN _ (hr (D ℤ B x))
    rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul B'] at h1
    exact mem_of_isUnit_smul hru h1
  have hb : ∀ β : B', D ℤ B' β ∈ N' := by
    intro β
    obtain ⟨n, x, hx⟩ := hloc β
    have h1 := ha x
    rw [← hx, Derivation.leibniz] at h1
    have h2 : β • D ℤ B' (algebraMap B B' (u ^ n)) ∈ N' := Submodule.smul_mem _ _ (ha _)
    have h3 := sub_mem h1 h2
    rw [add_sub_cancel_right] at h3
    exact mem_of_isUnit_smul (by rw [map_pow]; exact hu.pow n) h3
  intro ω'
  have : ω' ∈ (⊤ : Submodule B' Ω[B'⁄ℤ]) := trivial
  rw [← KaehlerDifferential.span_range_derivation ℤ B'] at this
  refine (Submodule.span_le.2 ?_) this
  rintro _ ⟨β, rfl⟩
  exact hb β

end

end UnramifiedChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
