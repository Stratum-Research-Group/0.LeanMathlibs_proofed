import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.EmbeddingExtensionDefs

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem exists_addSection_of_divisible_ker {K : Type u} [AddCommGroup K] (φ : K →+ ℝ)
    (hdiv : ∀ u, φ u = 0 → ∀ n : ℕ, 0 < n → ∃ w, φ w = 0 ∧ n • w = u) (p₀ : K) (hp : φ p₀ ≠ 0) :
    ∃ s : ℝ → K, (∀ x, φ (s (φ x)) = φ x) ∧ (∀ x y, s (φ x + φ y) = s (φ x) + s (φ y)) ∧ s (φ p₀) = p₀ := by
  classical
  let _ : DivisibleBy φ.ker ℕ := divisibleByOfSMulRightSurj φ.ker ℕ (by
    intro n hn u
    obtain ⟨w, hw, h2⟩ := hdiv u u.2 n (Nat.pos_of_ne_zero hn)
    exact ⟨⟨w, hw⟩, Subtype.ext h2⟩)
  let _ : DivisibleBy φ.ker ℤ := AddGroup.divisibleByIntOfDivisibleByNat φ.ker
  have hB : Module.Baer ℤ φ.ker := Module.Baer.of_divisible φ.ker
  let f : (φ.ker × ℤ) →ₗ[ℤ] K := (φ.ker.subtype.coprod (zmultiplesHom K p₀)).toIntLinearMap
  have hfa : ∀ (u : φ.ker) (n : ℤ), f (u, n) = (u : K) + n • p₀ := fun u n => by
    simp [f]
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, n⟩ h
    rw [hfa] at h
    have h1 := congrArg φ h
    rw [map_add, map_zsmul, map_zero, show φ (u : K) = 0 from u.2, zero_add, zsmul_eq_mul] at h1
    have hn : n = 0 := by
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact_mod_cast h2
      · exact absurd h2 hp
    subst hn
    rw [zero_smul, add_zero] at h
    exact Prod.ext (Subtype.ext h) rfl
  obtain ⟨r, hr⟩ := hB.extension_property f hf (LinearMap.fst ℤ φ.ker ℤ)
  have hr1 : ∀ u : φ.ker, r (u : K) = u := fun u => by
    have := LinearMap.congr_fun hr (u, 0)
    simpa [hfa] using this
  have hr2 : r p₀ = 0 := by
    have := LinearMap.congr_fun hr (0, 1)
    simpa [hfa] using this
  have key : ∀ x y, φ x = φ y → x - (r x : K) = y - (r y : K) := fun x y h => by
    have hk : x - y ∈ φ.ker := by rw [AddMonoidHom.mem_ker, map_sub, h, sub_self]
    have h1 := hr1 ⟨x - y, hk⟩
    have h2 : ((r (x - y) : φ.ker) : K) = x - y := congrArg Subtype.val h1
    rw [map_sub, AddSubgroup.coe_sub] at h2
    rw [sub_eq_sub_iff_sub_eq_sub]
    exact h2.symm
  let s : ℝ → K := fun g => if h : ∃ x, φ x = g then h.choose - (r h.choose : K) else 0
  have hs : ∀ x, s (φ x) = x - (r x : K) := fun x => by
    have h : ∃ y, φ y = φ x := ⟨x, rfl⟩
    simp only [s, dif_pos h]
    exact key _ _ h.choose_spec
  refine ⟨s, fun x => ?_, fun x y => ?_, ?_⟩
  · rw [hs, map_sub, show φ (r x : K) = 0 from (r x).2, sub_zero]
  · rw [← map_add, hs, hs, hs, map_add, AddSubgroup.coe_add]
    abel
  · rw [hs, hr2, AddSubgroup.coe_zero, sub_zero]

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
