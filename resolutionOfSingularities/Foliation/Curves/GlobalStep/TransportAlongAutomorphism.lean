import Foliation.Curves.GlobalStep.VeryGoodPointStatements

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem isNonunitIn_unit_mul_iff {S : Subalgebra k L} {ω : L} (h0 : ω ≠ 0) (h1 : ω ∈ S) (h2 : ω⁻¹ ∈ S) (x : L) :
    IsNonunitIn (S : Set L) (ω * x) ↔ IsNonunitIn (S : Set L) x := by
  unfold IsNonunitIn
  rw [mul_eq_zero, or_iff_right h0, mul_inv]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr fun hx => h ?_
      exact S.mul_mem h2 hx
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr fun hx => h ?_
      have := S.mul_mem h1 hx
      rwa [← mul_assoc, mul_inv_cancel₀ h0, one_mul] at this

section Transport
variable (τ : L ≃ₐ[k] L) {S S' : Subalgebra k L} (hS : ∀ z, z ∈ S' ↔ τ.symm z ∈ S)
include hS

theorem transport_apply_mem_iff (x : L) : τ x ∈ S' ↔ x ∈ S := by
  rw [hS, AlgEquiv.symm_apply_apply]

theorem transport_isNonunitIn_iff (x : L) : IsNonunitIn (S' : Set L) (τ x) ↔ IsNonunitIn (S : Set L) x := by
  unfold IsNonunitIn
  rw [← map_inv₀, SetLike.mem_coe, SetLike.mem_coe, transport_apply_mem_iff τ hS, map_eq_zero_iff τ τ.injective]

def transportRingEquiv : S ≃+* S' where
  toFun z := ⟨τ z, (transport_apply_mem_iff τ hS z).2 z.2⟩
  invFun z := ⟨τ.symm z, (hS z).1 z.2⟩
  left_inv _ := Subtype.ext (τ.symm_apply_apply _)
  right_inv _ := Subtype.ext (τ.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul τ _ _)
  map_add' _ _ := Subtype.ext (map_add τ _ _)

theorem maximalIdealOf_map_transportRingEquiv : (maximalIdealOf k S).map (transportRingEquiv τ hS) = maximalIdealOf k S' := by
  unfold maximalIdealOf
  rw [Ideal.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (transport_isNonunitIn_iff τ hS x).2 hx
  · intro hz
    refine ⟨(transportRingEquiv τ hS).symm z, ?_, (transportRingEquiv τ hS).apply_symm_apply z⟩
    have : IsNonunitIn (S' : Set L) (τ (τ.symm z)) := by rw [τ.apply_symm_apply]; exact hz
    exact (transport_isNonunitIn_iff τ hS _).1 this

theorem transport_maximalIdealSqSet_iff (x : L) : τ x ∈ maximalIdealSqSet S' ↔ x ∈ maximalIdealSqSet S := by
  unfold maximalIdealSqSet
  rw [← maximalIdealOf_map_transportRingEquiv τ hS, ← Ideal.map_pow]
  constructor
  · rintro ⟨z', hz', hzx⟩
    obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_of_equiv (transportRingEquiv τ hS) _).1 hz'
    refine ⟨z, hz, ?_⟩
    exact τ.injective hzx
  · rintro ⟨z, hz, rfl⟩
    exact ⟨transportRingEquiv τ hS z, Ideal.mem_map_of_mem _ hz, rfl⟩

theorem isRegularLocalRing_transport (h : IsRegularLocalRing S) : IsRegularLocalRing S' := by
  have := h
  exact IsRegularLocalRing.of_ringEquiv (transportRingEquiv τ hS)

theorem isLogCanonicalAt_transport_conj {θ : L → L} (h : IsLogCanonicalAt k S θ) : IsLogCanonicalAt k S' (fun z => τ (θ (τ.symm z))) := by
  have hsc : Function.Semiconj τ θ (fun z => τ (θ (τ.symm z))) := fun x => by
    simp only [AlgEquiv.symm_apply_apply]
  rcases h with ⟨s, hs, hu⟩ | h
  · refine Or.inl ⟨τ s, (transport_apply_mem_iff τ hS s).2 hs, ?_⟩
    show ¬IsNonunitIn (S' : Set L) (τ (θ (τ.symm (τ s))))
    rwa [AlgEquiv.symm_apply_apply, transport_isNonunitIn_iff τ hS]
  · refine Or.inr fun n => ?_
    obtain ⟨z, hz, hzu, hzn⟩ := h n
    refine ⟨τ z, (transport_apply_mem_iff τ hS z).2 hz, (transport_isNonunitIn_iff τ hS z).2 hzu, ?_⟩
    rw [← (hsc.iterate_right n) z]
    exact fun h' => hzn ((transport_maximalIdealSqSet_iff τ hS _).1 h')

end Transport

theorem algEquiv_mem_localizationAt_of_maps_compl (ρ : L ≃ₐ[k] L) {Ot : Subalgebra k L} {M M' : Ideal Ot} (hO : ∀ x ∈ Ot, ρ x ∈ Ot)
    (hM : ∀ (b : L) (hb : b ∈ Ot), (⟨b, hb⟩ : Ot) ∉ M → (⟨ρ b, hO b hb⟩ : Ot) ∉ M') {z : L}
    (hz : z ∈ localizationAt Ot M) : ρ z ∈ localizationAt Ot M' := by
  unfold localizationAt at hz ⊢
  have hmap := AlgHom.map_adjoin (ρ : L →ₐ[k] L)
    ((Ot : Set L) ∪ {x | ∃ b : Ot, b ∉ M ∧ x = (b : L)⁻¹})
  have hz' : ρ z ∈ Subalgebra.map (ρ : L →ₐ[k] L) (Algebra.adjoin k ((Ot : Set L) ∪ {x | ∃ b : Ot, b ∉ M ∧ x = (b : L)⁻¹})) :=
    Subalgebra.mem_map.2 ⟨z, hz, rfl⟩
  rw [hmap] at hz'
  refine Algebra.adjoin_mono ?_ hz'
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with hx | ⟨b, hb, rfl⟩
  · exact Or.inl (hO x hx)
  · refine Or.inr ⟨⟨ρ b, hO b b.2⟩, hM b b.2 hb, ?_⟩
    show ρ (b : L)⁻¹ = (ρ b)⁻¹
    exact map_inv₀ ρ _

theorem localizationAt_transport_mem_iff (τ : L ≃ₐ[k] L) {Ot : Subalgebra k L} {M M' : Ideal Ot} (hO : ∀ x, x ∈ Ot ↔ τ.symm x ∈ Ot)
    (hM : ∀ (x : L) (hx : x ∈ Ot) (hx' : τ.symm x ∈ Ot), ((⟨x, hx⟩ : Ot) ∈ M' ↔ (⟨τ.symm x, hx'⟩ : Ot) ∈ M))
    (z : L) : z ∈ localizationAt Ot M' ↔ τ.symm z ∈ localizationAt Ot M := by
  have hO' : ∀ x ∈ Ot, τ x ∈ Ot := fun x hx => (hO (τ x)).2 (by rwa [τ.symm_apply_apply])
  constructor
  · intro hz
    exact algEquiv_mem_localizationAt_of_maps_compl τ.symm (fun x hx => (hO x).1 hx) (fun b hb hbM h => hbM ((hM b hb _).2 h)) hz
  · intro hz
    have := algEquiv_mem_localizationAt_of_maps_compl (M := M) (M' := M') τ hO' (fun b hb hbM h => by
      have h2 := (hM (τ b) (hO' b hb) (by rw [τ.symm_apply_apply]; exact hb)).1 h
      simp only [AlgEquiv.symm_apply_apply] at h2
      exact hbM h2) hz
    rwa [τ.apply_symm_apply] at this

end Foliation.Curves.GlobalStep
