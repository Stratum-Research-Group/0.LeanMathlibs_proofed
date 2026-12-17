import LargeCharacteristic.LocalInvariant.LaurentCompletion
import LargeCharacteristic.Invariant.Transport
import LargeCharacteristic.LocalInvariant.GaugeCentre
import LargeCharacteristic.CentreFacts

noncomputable section

namespace LargeCharacteristic

open IsLocalRing MvPowerSeries

namespace LocalInvariant

universe u

theorem plusChain_inv_map_ringEquiv {N : ℕ} (g : Gauge N) {σ σ' k k' : Type*} [Fintype σ]
    [Fintype σ'] [Field k] [Field k'] {ι : Type*} (F : MonicSystem (MvPowerSeries σ k) ι)
    (β : MvPowerSeries σ k ≃+* MvPowerSeries σ' k') (e : σ ≃ σ') :
    (F.map β.toRingHom).inv g = F.inv g := by
  apply le_antisymm
  · unfold MonicSystem.inv
    refine le_iInf₂ fun c v => le_iInf fun h => ?_
    obtain ⟨v', -, hw, -, h'⟩ := F.transport_admissible_ringEquiv β e h
    refine ((F.map β.toRingHom).inv_le g h').trans (le_of_eq ?_)
    rw [hw]
    exact congrArg ENNReal.ofReal (psi_comp_equiv g e.symm v.w)
  · unfold MonicSystem.inv
    refine le_iInf₂ fun c v => le_iInf fun h => ?_
    obtain ⟨v', -, hw, -, h'⟩ := (F.map β.toRingHom).transport_admissible_ringEquiv β.symm e.symm h
    rw [MonicSystem.map_map] at h'
    have hid : β.symm.toRingHom.comp β.toRingHom = RingHom.id _ :=
      RingHom.ext fun z => β.symm_apply_apply z
    rw [hid, MonicSystem.map_id] at h'
    refine (F.inv_le g h').trans (le_of_eq ?_)
    rw [hw]
    exact congrArg ENNReal.ofReal (psi_comp_equiv g e v.w)

open Classical in

theorem plusChain_exists {p N : ℕ} [Fact p.Prime] [NeZero N] (g : Gauge N) (hg : g.Good p)
    {k : Type u} [Field k] [CharP k p] {σ : Type*} [Fintype σ] (C : Centre σ k)
    (hcard : Fintype.card σ + 1 ≤ N) :
    ∃ (K : Type u) (_ : Field K) (_ : CharP K p)
      (χ : MvPowerSeries σ k →+* MvPowerSeries C.plusIndices K),
      (∀ s : C.plusIndices, χ (C.Y s) = X s) ∧
      (∀ a, a ∈ C.plusIdeal ↔ χ a ∈ seriesMaximalIdeal C.plusIndices K) ∧
      ∀ {ι : Type*} [Finite ι] (F : MonicSystem (MvPowerSeries σ k) ι),
        F.inv g ≤ (F.map χ).inv g := by
  classical
  let e := Fintype.card {s : σ // s ∉ C.plusIndices}
  let eσ : σ ≃ Fin e ⊕ C.plusIndices :=
    (Equiv.sumCompl (fun s => s ∈ C.plusIndices)).symm.trans
      ((Equiv.sumComm _ _).trans
        (Equiv.sumCongr (Fintype.equivFin {s : σ // s ∉ C.plusIndices}) (Equiv.refl _)))
  have heσ : ∀ t : C.plusIndices, eσ (t : σ) = Sum.inr t := fun t => by
    simp [eσ, Equiv.sumCompl_symm_apply_of_pos, t.2]
  have hcard' : e + Fintype.card C.plusIndices + 1 ≤ N := by
    have h1 : Fintype.card σ = e + Fintype.card C.plusIndices := by
      rw [Fintype.card_congr eσ, Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨α₀, hα₀⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  let β : MvPowerSeries σ k ≃+* MvPowerSeries (Fin e ⊕ C.plusIndices) k :=
    (α₀.trans (MvPowerSeries.renameEquiv k eσ)).toRingEquiv
  have hβY : ∀ s, β (C.Y s) = X (eσ s) := fun s => by
    simp [β, hα₀, MvPowerSeries.renameEquiv, MvPowerSeries.rename_X]
  obtain ⟨K, hK, hKp, χ₀, hX, hmem, hinv⟩ := laurentChain_exists (k := k) g hg e C.plusIndices hcard'
  refine ⟨K, hK, hKp, χ₀.comp β.toRingHom, fun s => ?_, fun a => ?_, fun {ι} _ F => ?_⟩
  · rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hβY, heσ, hX]
  · have hmap : C.plusIdeal.map β.toRingHom = Ideal.span (Set.range fun t : C.plusIndices =>
        (X (Sum.inr t) : MvPowerSeries (Fin e ⊕ C.plusIndices) k)) := by
      rw [Centre.plusIdeal, Ideal.map_span]
      congr 1
      ext z
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        refine ⟨⟨s, hs⟩, ?_⟩
        show X (Sum.inr ⟨s, hs⟩) = β (C.Y s)
        rw [hβY, ← heσ ⟨s, hs⟩]
      · rintro ⟨t, rfl⟩
        refine ⟨C.Y t, ⟨t, t.2, rfl⟩, ?_⟩
        show β (C.Y t) = X (Sum.inr t)
        rw [hβY, heσ]
    rw [RingHom.comp_apply, ← hmem, ← hmap]
    constructor
    · exact Ideal.mem_map_of_mem _
    · intro h
      have h2 := Ideal.comap_map_of_bijective β.toRingHom β.bijective (I := C.plusIdeal)
      rw [← h2]
      exact h
  · have h1 := hinv (F.map β.toRingHom)
    rw [MonicSystem.map_map, plusChain_inv_map_ringEquiv g F β eσ] at h1
    exact h1

end LocalInvariant

end LargeCharacteristic

end
