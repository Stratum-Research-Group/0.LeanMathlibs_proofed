import Foliation.Curves.GlobalStep.VeryGoodAtOneMaximalIdealStatement
import Foliation.Curves.GlobalStep.TransportAlongAutomorphism

namespace Foliation.Curves.LocalToGlobal
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels

universe u

variable {k L₁ L₂ : Type u} [Field k] [Field L₁] [Field L₂] [Algebra k L₁] [Algebra k L₂]

section Transport
variable (τ : L₁ ≃ₐ[k] L₂) {S : Subalgebra k L₁} {S' : Subalgebra k L₂} (hS : ∀ z, z ∈ S' ↔ τ.symm z ∈ S)
include hS

theorem algEquiv_apply_mem_iff (x : L₁) : τ x ∈ S' ↔ x ∈ S := by
  rw [hS, AlgEquiv.symm_apply_apply]

theorem isNonunitIn_algEquiv_apply_iff (x : L₁) : IsNonunitIn (S' : Set L₂) (τ x) ↔ IsNonunitIn (S : Set L₁) x := by
  unfold IsNonunitIn
  rw [← map_inv₀, SetLike.mem_coe, SetLike.mem_coe, algEquiv_apply_mem_iff τ hS, map_eq_zero_iff τ τ.injective]

def subalgebraRingEquivOfAlgEquiv : S ≃+* S' where
  toFun z := ⟨τ z, (algEquiv_apply_mem_iff τ hS z).2 z.2⟩
  invFun z := ⟨τ.symm z, (hS z).1 z.2⟩
  left_inv _ := Subtype.ext (τ.symm_apply_apply _)
  right_inv _ := Subtype.ext (τ.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul τ _ _)
  map_add' _ _ := Subtype.ext (map_add τ _ _)

theorem maximalIdealOf_map_subalgebraRingEquivOfAlgEquiv : (maximalIdealOf k S).map (subalgebraRingEquivOfAlgEquiv τ hS) = maximalIdealOf k S' := by
  unfold maximalIdealOf
  rw [Ideal.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (isNonunitIn_algEquiv_apply_iff τ hS x).2 hx
  · intro hz
    refine ⟨(subalgebraRingEquivOfAlgEquiv τ hS).symm z, ?_, (subalgebraRingEquivOfAlgEquiv τ hS).apply_symm_apply z⟩
    have : IsNonunitIn (S' : Set L₂) (τ (τ.symm z)) := by rw [τ.apply_symm_apply]; exact hz
    exact (isNonunitIn_algEquiv_apply_iff τ hS _).1 this

theorem algEquiv_apply_mem_maximalIdealSqSet_iff (x : L₁) : τ x ∈ GlobalStep.maximalIdealSqSet S' ↔ x ∈ GlobalStep.maximalIdealSqSet S := by
  unfold GlobalStep.maximalIdealSqSet
  rw [← maximalIdealOf_map_subalgebraRingEquivOfAlgEquiv τ hS, ← Ideal.map_pow]
  constructor
  · rintro ⟨z', hz', hzx⟩
    obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_of_equiv (subalgebraRingEquivOfAlgEquiv τ hS) _).1 hz'
    refine ⟨z, hz, ?_⟩
    exact τ.injective hzx
  · rintro ⟨z, hz, rfl⟩
    exact ⟨subalgebraRingEquivOfAlgEquiv τ hS z, Ideal.mem_map_of_mem _ hz, rfl⟩

theorem isRegularLocalRing_of_algEquiv (h : IsRegularLocalRing S) : IsRegularLocalRing S' := by
  have := h
  exact IsRegularLocalRing.of_ringEquiv (subalgebraRingEquivOfAlgEquiv τ hS)

theorem isLogCanonicalAt_of_algEquiv {θ : L₁ → L₁} (h : IsLogCanonicalAt k S θ) : IsLogCanonicalAt k S' (fun z => τ (θ (τ.symm z))) := by
  have hsc : Function.Semiconj τ θ (fun z => τ (θ (τ.symm z))) := fun x => by
    simp only [AlgEquiv.symm_apply_apply]
  rcases h with ⟨s, hs, hu⟩ | h
  · refine Or.inl ⟨τ s, (algEquiv_apply_mem_iff τ hS s).2 hs, ?_⟩
    show ¬IsNonunitIn (S' : Set L₂) (τ (θ (τ.symm (τ s))))
    rwa [AlgEquiv.symm_apply_apply, isNonunitIn_algEquiv_apply_iff τ hS]
  · refine Or.inr fun n => ?_
    obtain ⟨z, hz, hzu, hzn⟩ := h n
    refine ⟨τ z, (algEquiv_apply_mem_iff τ hS z).2 hz, (isNonunitIn_algEquiv_apply_iff τ hS z).2 hzu, ?_⟩
    rw [← (hsc.iterate_right n) z]
    exact fun h' => hzn ((algEquiv_apply_mem_maximalIdealSqSet_iff τ hS _).1 h')

end Transport

def derivationConjAlgEquiv (τ : L₁ ≃ₐ[k] L₂) (δ : Derivation k L₂ L₂) : Derivation k L₁ L₁ where
  toLinearMap := (τ.symm.toLinearMap.comp δ.toLinearMap).comp τ.toLinearMap
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show τ.symm (δ (τ (x * y))) = x • τ.symm (δ (τ y)) + y • τ.symm (δ (τ x))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]

theorem derivationConjAlgEquiv_apply (τ : L₁ ≃ₐ[k] L₂) (δ : Derivation k L₂ L₂) (x : L₁) :
    derivationConjAlgEquiv τ δ x = τ.symm (δ (τ x)) := rfl

theorem algHom_mem_localizationAt_of_mem (ρ : L₁ →ₐ[k] L₂) {Ot₁ : Subalgebra k L₁} {Ot₂ : Subalgebra k L₂} {M₁ : Ideal Ot₁}
    {M₂ : Ideal Ot₂} (hO : ∀ x ∈ Ot₁, ρ x ∈ Ot₂)
    (hM : ∀ (b : L₁) (hb : b ∈ Ot₁), (⟨b, hb⟩ : Ot₁) ∉ M₁ → (⟨ρ b, hO b hb⟩ : Ot₂) ∉ M₂) {z : L₁}
    (hz : z ∈ Desingularization.LogRegularModels.localizationAt Ot₁ M₁) : ρ z ∈ Desingularization.LogRegularModels.localizationAt Ot₂ M₂ := by
  unfold Desingularization.LogRegularModels.localizationAt at hz ⊢
  have hmap := AlgHom.map_adjoin ρ ((Ot₁ : Set L₁) ∪ {x | ∃ b : Ot₁, b ∉ M₁ ∧ x = (b : L₁)⁻¹})
  have hz' : ρ z ∈ Subalgebra.map ρ
      (Algebra.adjoin k ((Ot₁ : Set L₁) ∪ {x | ∃ b : Ot₁, b ∉ M₁ ∧ x = (b : L₁)⁻¹})) :=
    Subalgebra.mem_map.2 ⟨z, hz, rfl⟩
  rw [hmap] at hz'
  refine Algebra.adjoin_mono ?_ hz'
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with hx | ⟨b, hb, rfl⟩
  · exact Or.inl (hO x hx)
  · refine Or.inr ⟨⟨ρ b, hO b b.2⟩, hM b b.2 hb, ?_⟩
    show ρ (b : L₁)⁻¹ = (ρ b)⁻¹
    exact map_inv₀ ρ _

theorem mem_localizationAt_iff_algEquiv_symm (τ : L₁ ≃ₐ[k] L₂) {Ot₁ : Subalgebra k L₁} {Ot₂ : Subalgebra k L₂}
    (hO : ∀ x, x ∈ Ot₂ ↔ τ.symm x ∈ Ot₁) {M₁ : Ideal Ot₁} {M₂ : Ideal Ot₂}
    (hM : ∀ (x : L₁) (hx : x ∈ Ot₁) (hx' : τ x ∈ Ot₂), ((⟨x, hx⟩ : Ot₁) ∈ M₁ ↔ (⟨τ x, hx'⟩ : Ot₂) ∈ M₂))
    (z : L₂) : z ∈ Desingularization.LogRegularModels.localizationAt Ot₂ M₂ ↔ τ.symm z ∈ Desingularization.LogRegularModels.localizationAt Ot₁ M₁ := by
  have hO' : ∀ x ∈ Ot₁, τ x ∈ Ot₂ := fun x hx => (hO (τ x)).2 (by rwa [τ.symm_apply_apply])
  have hOs : ∀ x ∈ Ot₂, (τ.symm : L₂ →ₐ[k] L₁) x ∈ Ot₁ := fun x hx => (hO x).1 hx
  constructor
  · intro hz
    refine algHom_mem_localizationAt_of_mem (τ.symm : L₂ →ₐ[k] L₁) hOs (fun b hb hbM h => hbM ?_) hz
    have := (hM _ (hOs b hb) (hO' _ (hOs b hb))).1 h
    simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at this
    exact this
  · intro hz
    have := algHom_mem_localizationAt_of_mem (M₁ := M₁) (M₂ := M₂) (τ : L₁ →ₐ[k] L₂) hO' (fun b hb hbM h => hbM ((hM b hb _).2 h)) hz
    simpa using this

section VG
variable {K : Type u} [Field K] [Algebra k K] [Algebra K L₁] [Algebra K L₂] [IsScalarTower k K L₁]
  [IsScalarTower k K L₂]

theorem vgDataAt_of_algEquiv (e : L₁ ≃ₐ[K] L₂) (D : Derivation k K K) (l fπ : K) {r : ℕ} (n : Fin r → L₁)
    (a : Fin r → ℕ) (c0 : Fin r → ℤ) {Ot₁ : Subalgebra k L₁} {M₁ : Ideal Ot₁} {Ot₂ : Subalgebra k L₂}
    {M₂ : Ideal Ot₂} (hM₂ : M₂.IsMaximal)
    (hS : ∀ z, z ∈ Desingularization.LogRegularModels.localizationAt Ot₂ M₂ ↔ (e.restrictScalars k).symm z ∈ Desingularization.LogRegularModels.localizationAt Ot₁ M₁)
    (h : GlobalStep.KummerVeryGoodDataAt D l fπ n a c0 Ot₁ M₁) : GlobalStep.KummerVeryGoodDataAt D l fπ (fun i => e (n i)) a c0 Ot₂ M₂ := by
  obtain ⟨-, ⟨u, hu0, hu, hui, hfu⟩, hreg, hv2a, hv2b, hv4⟩ := h
  set τ : L₁ ≃ₐ[k] L₂ := e.restrictScalars k with hτ
  have hτa : ∀ x, τ x = e x := fun _ => rfl
  have hτs : ∀ x, τ.symm x = e.symm x := fun _ => rfl
  refine ⟨hM₂, ⟨e u, (map_ne_zero e).2 hu0, ?_, ?_, ?_⟩, isRegularLocalRing_of_algEquiv τ hS hreg, fun i => ?_, fun c hc hsum i => ?_, ?_⟩
  · rw [← hτa]; exact (algEquiv_apply_mem_iff τ hS u).2 hu
  · rw [← map_inv₀, ← hτa]; exact (algEquiv_apply_mem_iff τ hS _).2 hui
  · rw [← e.commutes, hfu, map_mul, map_prod]; simp [map_pow]
  · refine ⟨(algEquiv_apply_mem_iff τ hS (n i)).2 (hv2a i).1, ?_⟩
    show IsNonunitIn _ (e (n i))
    rw [← hτa, isNonunitIn_algEquiv_apply_iff τ hS]; exact (hv2a i).2
  · have hc' : ∀ j, τ.symm (c j) ∈ Desingularization.LogRegularModels.localizationAt Ot₁ M₁ := fun j => (hS (c j)).1 (hc j)
    have hsum' : (∑ j, τ.symm (c j) * n j) ∈ GlobalStep.maximalIdealSqSet (Desingularization.LogRegularModels.localizationAt Ot₁ M₁) := by
      rw [← algEquiv_apply_mem_maximalIdealSqSet_iff τ hS, map_sum]
      have e1 : (∑ j, τ (τ.symm (c j) * n j)) = ∑ j, c j * e (n j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, τ.apply_symm_apply]; rfl
      rw [e1]; exact hsum
    have h1 := hv2b _ hc' hsum' i
    rw [← isNonunitIn_algEquiv_apply_iff τ hS, τ.apply_symm_apply] at h1
    exact h1
  · intro δ hδ θ
    let δ₁ : Derivation k L₁ L₁ := derivationConjAlgEquiv τ δ
    have hδ₁ : ∀ a' : K, δ₁ (algebraMap K L₁ a') = algebraMap K L₁ (l * D a') := by
      intro a'
      show τ.symm (δ (τ (algebraMap K L₁ a'))) = _
      rw [hτa, e.commutes, hδ, hτs, e.symm.commutes]
    obtain ⟨h1, h2, h3⟩ := hv4 δ₁ hδ₁
    set g₁ : L₁ := ∏ i, n i ^ c0 i with hg₁
    have hg : τ g₁ = ∏ i, e (n i) ^ c0 i := by rw [hg₁, map_prod]; simp [map_zpow₀]; rfl
    have hθ : ∀ z, θ z = τ ((fun x => g₁⁻¹ * δ₁ x) (τ.symm z)) := by
      intro z
      show (∏ i, e (n i) ^ c0 i)⁻¹ * δ z = τ (g₁⁻¹ * τ.symm (δ (τ (τ.symm z))))
      rw [τ.apply_symm_apply, map_mul, τ.apply_symm_apply, map_inv₀, hg]
    refine ⟨fun s hs => ?_, fun i => ?_, ?_⟩
    · rw [hθ]; exact (algEquiv_apply_mem_iff τ hS _).2 (h1 _ ((hS s).1 hs))
    · obtain ⟨c, hc, hcn⟩ := h2 i
      refine ⟨τ c, (algEquiv_apply_mem_iff τ hS c).2 hc, ?_⟩
      have hcn' : g₁⁻¹ * δ₁ (n i) = n i * c := hcn
      rw [hθ]
      show τ (g₁⁻¹ * δ₁ (τ.symm (e (n i)))) = e (n i) * τ c
      rw [← hτa, τ.symm_apply_apply, hcn', map_mul]
    · have e2 : θ = fun z => τ ((fun x => g₁⁻¹ * δ₁ x) (τ.symm z)) := funext hθ
      rw [e2]; exact isLogCanonicalAt_of_algEquiv τ hS h3

end VG
end Foliation.Curves.LocalToGlobal
