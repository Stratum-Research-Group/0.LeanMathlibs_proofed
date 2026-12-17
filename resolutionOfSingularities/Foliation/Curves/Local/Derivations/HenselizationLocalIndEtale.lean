import Foliation.Curves.Local.Derivations.LocAtEssentiallyEtale

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem isUnit_localizationAtContraction_of_norm_eq_one (S : Subalgebra k Ω) (a : localizationAtContraction S) (h : ‖(a : Ω)‖ = 1) : IsUnit a := by
  obtain ⟨a0, ha0, s0, hs0, hs1, e⟩ := a.2
  have hs0' : s0 ≠ 0 := by intro h; rw [h, norm_zero] at hs1; exact zero_ne_one hs1
  have ha1 : ‖a0‖ = 1 := by rw [e, norm_div, hs1, div_one] at h; exact h
  have ha0' : a0 ≠ 0 := by intro h; rw [h, norm_zero] at ha1; exact zero_ne_one ha1
  refine IsUnit.of_mul_eq_one (⟨s0 / a0, s0, hs0, a0, ha0, ha1, rfl⟩ : localizationAtContraction S) (Subtype.ext ?_)
  show (a : Ω) * (s0 / a0) = 1
  rw [e]; field_simp

end Foliation.Curves.Local.Derivations

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

open Derivations in

theorem henselizationIn_localIndEtale_over_localizationAtContraction (K : IntermediateField k Ω) : HensInLocalIndEtale K := by
  intro hstd S hS hSn
  obtain ⟨hch, hU, hset⟩ := hstd
  haveI := hch; haveI := hU; haveI := hSn
  have hac := hset.isAlgClosed
  have htriv1 := hset.norm_algebraMap_eq_one
  have htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1 := norm_algebraMap_base_le_one hac htriv1 hS hSn
  have hlocH : ∀ η, IsHenselRootMinpoly S η → adjoinLocalization S η ≤ henselizationIn k (S : Set Ω) :=
    fun η hη => adjoinLocalization_le_henselizationIn hac htriv hS hη.isHenselRoot
  have hle : localizationAtContraction S ≤ henselizationIn k (S : Set Ω) := (localizationAtContraction_le_adjoinLocalization S 0).trans (hlocH 0 (isHenselRootMinpoly_zero hS hSn))
  refine ⟨hle, ?_⟩
  letI : Algebra (localizationAtContraction S) (henselizationIn k (S : Set Ω)) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have hHdl : IsDominatedLocalSubring (henselizationIn k (S : Set Ω)) := (isDominatedHenselianSubring_henselizationIn_of_norm_le_one hac htriv (S : Set Ω) hS).1
  let Rα : {η : Ω // IsHenselRootMinpoly S η} → Subalgebra (localizationAtContraction S) (henselizationIn k (S : Set Ω)) := fun i =>
    { carrier := {x | (x : Ω) ∈ adjoinLocalization S i.1}
      mul_mem' := fun ha hb => (adjoinLocalization S i.1).mul_mem ha hb
      add_mem' := fun ha hb => (adjoinLocalization S i.1).add_mem ha hb
      algebraMap_mem' := fun a => localizationAtContraction_le_adjoinLocalization S i.1 a.2 }
  have hmemR : ∀ i (x : henselizationIn k (S : Set Ω)), x ∈ Rα i ↔ (x : Ω) ∈ adjoinLocalization S i.1 := fun _ _ => Iff.rfl
  refine ⟨⟨fun a ha => isUnit_localizationAtContraction_of_norm_eq_one S a ((isUnit_iff_norm_eq_one_of_isDominatedLocalSubring hHdl _).1 ha)⟩, {η : Ω // IsHenselRootMinpoly S η}, Rα,
    ?_, ?_, ?_⟩
  · intro i i'
    obtain ⟨η, hη, l1, l2⟩ := exists_henselRootMinpoly_adjoinLocalization_le_both hac htriv1 hS hSn i.2 i'.2
    exact ⟨⟨η, hη⟩, fun x hx => (hmemR _ x).2 (l1 ((hmemR _ x).1 hx)),
      fun x hx => (hmemR _ x).2 (l2 ((hmemR _ x).1 hx))⟩
  · intro r
    obtain ⟨η, hη, hx⟩ := (mem_henselizationIn_iff_exists_henselRootMinpoly hac htriv1 hS hSn).1 r.2
    exact ⟨⟨η, hη⟩, (hmemR _ r).2 hx⟩
  · intro i
    constructor
    · refine ⟨fun x hx => ?_⟩
      have h1 : ‖((x : henselizationIn k (S : Set Ω)) : Ω)‖ = 1 := (isUnit_iff_norm_eq_one_of_isDominatedLocalSubring hHdl _).1 hx
      have hxm : ((x : henselizationIn k (S : Set Ω)) : Ω) ∈ adjoinLocalization S i.1 := x.2
      have hinv := inv_mem_adjoinLocalization hxm h1
      have h0 : ((x : henselizationIn k (S : Set Ω)) : Ω) ≠ 0 := by
        intro e; rw [e, norm_zero] at h1; exact zero_ne_one h1
      refine IsUnit.of_mul_eq_one (⟨⟨_, hlocH i.1 i.2 hinv⟩, hinv⟩ : Rα i) ?_
      apply Subtype.ext; apply Subtype.ext
      show ((x : henselizationIn k (S : Set Ω)) : Ω) * ((x : henselizationIn k (S : Set Ω)) : Ω)⁻¹ = 1
      exact mul_inv_cancel₀ h0
    · refine essentiallyEtale_adjoinLocalization_over_localizationAtContraction S hS i.2 ((henselizationIn k (S : Set Ω)).val.toRingHom.comp (Rα i).val.toRingHom)
        ?_ (fun a => rfl) ?_
      · intro x y hxy
        exact Subtype.ext (Subtype.ext hxy)
      · intro x
        constructor
        · intro hx
          exact ⟨⟨⟨x, hlocH i.1 i.2 hx⟩, hx⟩, rfl⟩
        · rintro ⟨r, rfl⟩
          exact r.2

end Foliation.Curves.Local.Derivations
