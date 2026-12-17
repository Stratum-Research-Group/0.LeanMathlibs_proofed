import Foliation.Curves.LocalToGlobal.HenselizationAlongValuationLocalMaps

open Polynomial IsLocalRing

universe u v

namespace Foliation.Curves.LocalToGlobal

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {V : ValuationSubring E}
variable {B : Type v} [CommRing B] [HenselianLocalRing B]
variable {S : Subalgebra k E}

variable (V) in

noncomputable def extendToHenselization (φ : S →+* B) (x : E) : B := by
  classical
  exact if h : (∃ η, IsHenselRootInValuationIdeal V S η ∧ x ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η) then extendAtHenselRoot V φ h.choose x else 0

variable [CharZero k] {hac : IsAlgClosed E} {htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1}
  {hS : ∀ s ∈ S, s ∈ V} {hSn : IsIntegrallyClosed S} {φ : S →+* B}

include hac htriv hS hSn in
theorem extendToHenselization_eq_extendAtHenselRoot (hφ : IsLocalForValuation V φ) {η x : E} (hη : IsHenselRootInValuationIdeal V S η) (hx : x ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η) :
    extendToHenselization V φ x = extendAtHenselRoot V φ η x := by
  have hex : ∃ η, IsHenselRootInValuationIdeal V S η ∧ x ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η := ⟨η, hη, hx⟩
  unfold extendToHenselization; rw [dif_pos hex]
  obtain ⟨h0, hx0⟩ := hex.choose_spec
  obtain ⟨η'', h'', l0, l⟩ := exists_common_henselRoot_of_two hac htriv hS hSn h0 hη
  rw [← extendAtHenselRoot_compat_of_mem_locV hφ hS hSn h0 h'' (l0 (Foliation.Curves.LocalToGlobal.self_mem_unitDenominatorSubalgebra S _)) x hx0,
    extendAtHenselRoot_compat_of_mem_locV hφ hS hSn hη h'' (l (Foliation.Curves.LocalToGlobal.self_mem_unitDenominatorSubalgebra S _)) x hx]

include hac htriv hS hSn in
theorem extendToHenselization_coe (hφ : IsLocalForValuation V φ) (s : S) : extendToHenselization V φ (s : E) = φ s := by
  have h0 := @isHenselRootInValuationIdeal_zero _ _ _ _ _ _ _ hS hSn
  rw [extendToHenselization_eq_extendAtHenselRoot (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn) hφ h0 (Foliation.Curves.LocalToGlobal.subset_unitDenominatorSubalgebra S 0 s.2)]
  exact (isRingHomOnExtending_extendAtHenselRoot hφ hS hSn h0).2.2 s

theorem exists_common_henselRoot_of_mem_henselizationAlongValuation {x y : E} (hx : x ∈ henselizationAlongValuation hac htriv S hS hSn) (hy : y ∈ henselizationAlongValuation hac htriv S hS hSn) :
    ∃ η, IsHenselRootInValuationIdeal V S η ∧ x ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η ∧ y ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η := by
  obtain ⟨η1, h1, hx1⟩ := hx
  obtain ⟨η2, h2, hy2⟩ := hy
  obtain ⟨η, hη, l1, l2⟩ := exists_common_henselRoot_of_two hac htriv hS hSn h1 h2
  exact ⟨η, hη, l1 hx1, l2 hy2⟩

variable (hac htriv hS hSn) in

noncomputable def extendToHenselizationHom (hφ : IsLocalForValuation V φ) : henselizationAlongValuation hac htriv S hS hSn →+* B where
  toFun h := extendToHenselization V φ h
  map_one' := by
    have := extendToHenselization_coe (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn) hφ 1
    simpa using this
  map_mul' x y := by
    obtain ⟨η, hη, hx, hy⟩ := exists_common_henselRoot_of_mem_henselizationAlongValuation x.2 y.2
    have hR := isRingHomOnExtending_extendAtHenselRoot hφ hS hSn hη
    show extendToHenselization V φ ((x : E) * y) = extendToHenselization V φ x * extendToHenselization V φ y
    rw [extendToHenselization_eq_extendAtHenselRoot (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn) hφ hη (mul_mem hx hy),
      extendToHenselization_eq_extendAtHenselRoot (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn) hφ hη hx,
      extendToHenselization_eq_extendAtHenselRoot (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn) hφ hη hy, hR.2.1 _ hx _ hy]
  map_zero' := by
    have := extendToHenselization_coe (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn) hφ 0
    simpa using this
  map_add' x y := by
    obtain ⟨η, hη, hx, hy⟩ := exists_common_henselRoot_of_mem_henselizationAlongValuation x.2 y.2
    have hR := isRingHomOnExtending_extendAtHenselRoot hφ hS hSn hη
    show extendToHenselization V φ ((x : E) + y) = extendToHenselization V φ x + extendToHenselization V φ y
    rw [extendToHenselization_eq_extendAtHenselRoot (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn) hφ hη (add_mem hx hy),
      extendToHenselization_eq_extendAtHenselRoot (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn) hφ hη hx,
      extendToHenselization_eq_extendAtHenselRoot (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn) hφ hη hy, hR.1 _ hx _ hy]

theorem henselizationAlongValuation_universal (hφ : IsLocalForValuation V φ) :
    ∃ ψ : henselizationAlongValuation hac htriv S hS hSn →+* B,
      (∀ s : S, ψ ⟨s, le_henselizationAlongValuation s.2⟩ = φ s) ∧
      (∀ x : henselizationAlongValuation hac htriv S hS hSn, V.valuation (x : E) < 1 → ψ x ∈ maximalIdeal B) ∧
      ∀ ψ' : henselizationAlongValuation hac htriv S hS hSn →+* B, (∀ s : S, ψ' ⟨s, le_henselizationAlongValuation s.2⟩ = φ s) →
        (∀ x : henselizationAlongValuation hac htriv S hS hSn, V.valuation (x : E) < 1 → ψ' x ∈ maximalIdeal B) → ψ' = ψ := by
  classical
  refine ⟨extendToHenselizationHom hac htriv hS hSn hφ, fun s => extendToHenselization_coe (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn) hφ s,
    fun x hx => ?_, fun ψ' hext hloc => ?_⟩
  · obtain ⟨η, hη, hxη⟩ := x.2
    show extendToHenselization V φ x ∈ maximalIdeal B
    rw [extendToHenselization_eq_extendAtHenselRoot (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn) hφ hη hxη]
    exact extendAtHenselRoot_mem_maximalIdeal hφ hS hSn hη hxη hx
  · ext x
    obtain ⟨η, hη, hxη⟩ := x.2
    have hle : Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η ≤ henselizationAlongValuation hac htriv S hS hSn := locV_le_henselizationAlongValuation hη
    let χ : E → B := fun z => if hz : z ∈ henselizationAlongValuation hac htriv S hS hSn then ψ' ⟨z, hz⟩ else 0
    have hχ : ∀ z (hz : z ∈ henselizationAlongValuation hac htriv S hS hSn), χ z = ψ' ⟨z, hz⟩ := fun z hz => dif_pos hz
    have hR : IsRingHomOnExtending φ χ (Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η) := by
      refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_, fun s => ?_⟩
      · rw [hχ _ (hle (add_mem ha hb)), hχ _ (hle ha), hχ _ (hle hb), ← _root_.map_add]; rfl
      · rw [hχ _ (hle (mul_mem ha hb)), hχ _ (hle ha), hχ _ (hle hb), ← _root_.map_mul]; rfl
      · rw [hχ _ (le_henselizationAlongValuation s.2)]; exact hext s
    have hηm : χ η ∈ maximalIdeal B := by
      rw [hχ _ (hle (Foliation.Curves.LocalToGlobal.self_mem_unitDenominatorSubalgebra S η))]; exact hloc _ hη.2
    have hu := eq_extendAtHenselRoot_of_isRingHomOnExtending hφ hS hSn hη hR hηm x hxη
    rw [hχ _ x.2] at hu
    rw [hu]
    show extendAtHenselRoot V φ η x = extendToHenselization V φ x
    rw [extendToHenselization_eq_extendAtHenselRoot (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn) hφ hη hxη]

end Foliation.Curves.LocalToGlobal
