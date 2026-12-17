import Foliation.Curves.Local.Derivations.HenselLocalizationLiftUnique

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] [IsUltrametricDist Ω]

section
variable {S : Subalgebra k Ω}

theorem IsHenselRootMinpoly.isHenselRoot {η : Ω} (h : IsHenselRootMinpoly S η) : IsHenselRoot S η :=
  ⟨h.2.1, minpoly S η, minpoly.monic h.1, minpoly.aeval S η, h.2.2⟩

theorem isHenselRootMinpoly_zero (hS : ∀ s ∈ S, ‖s‖ ≤ 1) (hSn : IsIntegrallyClosed S) : IsHenselRootMinpoly S 0 :=
  (isHenselRoot_zero S).isHenselRootMinpoly hS hSn

theorem adjoinLocalization_le_henselizationIn (hac : IsAlgClosed Ω) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    (hS : ∀ s ∈ S, ‖s‖ ≤ 1) {η : Ω} (h : IsHenselRoot S η) : adjoinLocalization S η ≤ henselizationIn k (S : Set Ω) := by
  obtain ⟨hη, G, hG, hGr, hGc⟩ := h
  have hH := isDominatedHenselianSubring_henselizationIn_of_norm_le_one hac htriv (S : Set Ω) hS
  have hSH : ∀ s ∈ S, s ∈ henselizationIn k (S : Set Ω) := fun s hs => subset_henselizationIn' _ hs
  have hc : ∀ i, ‖(G.map (algebraMap S Ω)).coeff i‖ ≤ 1 := fun i => by
    rw [coeff_map]; exact hS _ (G.coeff i).2
  have hr := (isRoot_map_algebraMap_iff G η).2 hGr
  obtain ⟨η', hη'H, hη'r, hη's⟩ := hH.2 (G.map (algebraMap S Ω)) (hG.map _)
    (fun i => by rw [coeff_map]; exact hSH _ (G.coeff i).2)
    (norm_coeff_zero_lt_one_of_root _ hc hη hr) (by rw [coeff_map]; exact hGc)
  have hηH : η ∈ henselizationIn k (S : Set Ω) := by
    rw [eq_of_isRoot_of_norm_lt_one _ hc (by rw [coeff_map]; exact hGc) hr hη'r hη hη's]; exact hη'H
  rintro _ ⟨P, Q, hQ, rfl⟩
  rw [div_eq_mul_inv]
  exact mul_mem (aeval_mem_subalgebra_of_le _ hSH hηH P) (hH.1.2 _ (aeval_mem_subalgebra_of_le _ hSH hηH Q) hQ)

variable [CharZero k] (hac : IsAlgClosed Ω) (htriv1 : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
  (hS : ∀ s ∈ S, ‖s‖ ≤ 1) (hSn : IsIntegrallyClosed S)
include hac htriv1 hS hSn

theorem norm_algebraMap_base_le_one (c : k) : ‖algebraMap k Ω c‖ ≤ 1 := by
  by_cases h : c = 0
  · simp [h]
  · exact (htriv1 c h).le

theorem mem_henselizationIn_iff_exists_henselRootMinpoly {x : Ω} : x ∈ henselizationIn k (S : Set Ω) ↔ ∃ η, IsHenselRootMinpoly S η ∧ x ∈ adjoinLocalization S η := by
  constructor
  · intro hx
    obtain ⟨η, hη, hxη⟩ := henselizationIn_le_normalFormSubalgebra hac htriv1 S hS hSn hx
    exact ⟨η, hη.isHenselRootMinpoly hS hSn, hxη⟩
  · rintro ⟨η, hη, hx⟩
    exact adjoinLocalization_le_henselizationIn hac (norm_algebraMap_base_le_one hac htriv1 hS hSn) hS hη.isHenselRoot hx

theorem exists_henselRootMinpoly_adjoinLocalization_le_both {η1 η2 : Ω} (h1 : IsHenselRootMinpoly S η1) (h2 : IsHenselRootMinpoly S η2) :
    ∃ η, IsHenselRootMinpoly S η ∧ adjoinLocalization S η1 ≤ adjoinLocalization S η ∧ adjoinLocalization S η2 ≤ adjoinLocalization S η := by
  obtain ⟨η, hη, l1, l2⟩ := exists_isHenselRoot_adjoinLocalization_sup hac htriv1 hS hSn h1.isHenselRoot h2.isHenselRoot
  exact ⟨η, hη.isHenselRootMinpoly hS hSn, l1, l2⟩

end

variable {B : Type u} [CommRing B] [IsLocalRing B] [HenselianLocalRing B] [Algebra k B]
variable {S : Subalgebra k Ω} (φ : S →ₐ[k] B)

noncomputable def henselLift (x : Ω) : B := by
  classical
  exact if h : (∃ η, IsHenselRootMinpoly S η ∧ x ∈ adjoinLocalization S η) then localizationLift φ h.choose x else 0

variable {φ}
variable [CharZero k] (hac : IsAlgClosed Ω) (htriv1 : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
  (hS : ∀ s ∈ S, ‖s‖ ≤ 1) (hSn : IsIntegrallyClosed S) (hφ : MapIsLocal φ)
include hac htriv1 hS hSn hφ

theorem henselLift_eq_localizationLift {η x : Ω} (hη : IsHenselRootMinpoly S η) (hx : x ∈ adjoinLocalization S η) : henselLift φ x = localizationLift φ η x := by
  have hex : ∃ η, IsHenselRootMinpoly S η ∧ x ∈ adjoinLocalization S η := ⟨η, hη, hx⟩
  unfold henselLift; rw [dif_pos hex]
  obtain ⟨h0, hx0⟩ := hex.choose_spec
  obtain ⟨η'', h'', l0, l⟩ := exists_henselRootMinpoly_adjoinLocalization_le_both hac htriv1 hS hSn h0 hη
  rw [← localizationLift_compat hφ hS hSn h0 h'' (l0 (self_mem_adjoinLocalization S _)) x hx0,
    localizationLift_compat hφ hS hSn hη h'' (l (self_mem_adjoinLocalization S _)) x hx]

theorem henselLift_coe (s : S) : henselLift φ (s : Ω) = φ s := by
  have h0 := isHenselRootMinpoly_zero hS hSn
  rw [henselLift_eq_localizationLift hac htriv1 hS hSn hφ h0 (subset_adjoinLocalization S 0 s.2)]
  exact (localizationLift_isRingLikeExtension hφ hS hSn h0).2.2 s

theorem exists_henselRootMinpoly_of_mem_henselizationIn_both {x y : Ω} (hx : x ∈ henselizationIn k (S : Set Ω)) (hy : y ∈ henselizationIn k (S : Set Ω)) :
    ∃ η, IsHenselRootMinpoly S η ∧ x ∈ adjoinLocalization S η ∧ y ∈ adjoinLocalization S η := by
  obtain ⟨η1, h1, hx1⟩ := (mem_henselizationIn_iff_exists_henselRootMinpoly hac htriv1 hS hSn).1 hx
  obtain ⟨η2, h2, hy2⟩ := (mem_henselizationIn_iff_exists_henselRootMinpoly hac htriv1 hS hSn).1 hy
  obtain ⟨η, hη, l1, l2⟩ := exists_henselRootMinpoly_adjoinLocalization_le_both hac htriv1 hS hSn h1 h2
  exact ⟨η, hη, l1 hx1, l2 hy2⟩

noncomputable def henselLiftAlgHom : henselizationIn k (S : Set Ω) →ₐ[k] B where
  toFun h := henselLift φ h
  map_one' := by
    have := henselLift_coe hac htriv1 hS hSn hφ 1
    simpa using this
  map_mul' x y := by
    obtain ⟨η, hη, hx, hy⟩ := exists_henselRootMinpoly_of_mem_henselizationIn_both hac htriv1 hS hSn hφ x.2 y.2
    have hR := localizationLift_isRingLikeExtension hφ hS hSn hη
    show henselLift φ ((x : Ω) * y) = henselLift φ x * henselLift φ y
    rw [henselLift_eq_localizationLift hac htriv1 hS hSn hφ hη (mul_mem hx hy), henselLift_eq_localizationLift hac htriv1 hS hSn hφ hη hx,
      henselLift_eq_localizationLift hac htriv1 hS hSn hφ hη hy, hR.2.1 _ hx _ hy]
  map_zero' := by
    have := henselLift_coe hac htriv1 hS hSn hφ 0
    simpa using this
  map_add' x y := by
    obtain ⟨η, hη, hx, hy⟩ := exists_henselRootMinpoly_of_mem_henselizationIn_both hac htriv1 hS hSn hφ x.2 y.2
    have hR := localizationLift_isRingLikeExtension hφ hS hSn hη
    show henselLift φ ((x : Ω) + y) = henselLift φ x + henselLift φ y
    rw [henselLift_eq_localizationLift hac htriv1 hS hSn hφ hη (add_mem hx hy), henselLift_eq_localizationLift hac htriv1 hS hSn hφ hη hx,
      henselLift_eq_localizationLift hac htriv1 hS hSn hφ hη hy, hR.1 _ hx _ hy]
  commutes' c := by
    have := henselLift_coe hac htriv1 hS hSn hφ (algebraMap k S c)
    rw [AlgHom.commutes] at this
    exact this

theorem henselLiftAlgHom_apply (h : henselizationIn k (S : Set Ω)) :
    henselLiftAlgHom hac htriv1 hS hSn hφ h = henselLift φ h := rfl

end Foliation.Curves.Local.Derivations
