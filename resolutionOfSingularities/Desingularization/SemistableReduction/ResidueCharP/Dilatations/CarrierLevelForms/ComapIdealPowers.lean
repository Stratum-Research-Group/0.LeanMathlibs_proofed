import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CenterDilatedAlgebra
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra A K]

def comapIdeal (𝔧 : Submodule A K) : Ideal A := Submodule.comap (Algebra.linearMap A K) 𝔧

theorem comapIdeal_smul {𝔧 : Submodule A K} (h𝔧 : ∀ y ∈ 𝔧, ∃ a : A, algebraMap A K a = y) (N : Submodule A K) : comapIdeal 𝔧 • N = 𝔧 * N := by
  apply le_antisymm
  · refine Submodule.smul_le.2 fun a ha n hn => ?_
    rw [Algebra.smul_def]
    exact Submodule.mul_mem_mul ha hn
  · refine Submodule.mul_le.2 fun m hm n hn => ?_
    obtain ⟨a, rfl⟩ := h𝔧 m hm
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem_smul (show a ∈ comapIdeal 𝔧 from hm) hn

theorem comapIdeal_pow_smul {𝔧 : Submodule A K} (h𝔧 : ∀ y ∈ 𝔧, ∃ a : A, algebraMap A K a = y) (n : ℕ) (N : Submodule A K) : comapIdeal 𝔧 ^ n • N = 𝔧 ^ n * N := by
  induction n generalizing N with
  | zero => rw [pow_zero, pow_zero, Submodule.one_smul, one_mul]
  | succ n ih => rw [pow_succ, Submodule.mul_smul, comapIdeal_smul h𝔧, ih, pow_succ, mul_assoc]

theorem exists_pow_add_mul_inf_le_pow_mul [IsNoetherianRing A] {𝔧 𝔪 𝔫 : Submodule A K} (h𝔧 : ∀ y ∈ 𝔧, ∃ a : A, algebraMap A K a = y) (h𝔪 : 𝔪.FG) :
    ∃ c : ℕ, ∀ n : ℕ, 𝔧 ^ (n + c) * 𝔪 ⊓ 𝔫 ≤ 𝔧 ^ n * 𝔫 := by
  have : Module.Finite A 𝔪 := Module.Finite.iff_fg.2 h𝔪
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (comapIdeal 𝔧) (𝔫.comap 𝔪.subtype)
  refine ⟨k, fun n y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hy
  have hmap : ∀ (I : Ideal A), Submodule.map 𝔪.subtype (I • ⊤) = I • 𝔪 := fun I => by
    rw [Submodule.map_smul'', Submodule.map_subtype_top]
  have h1' : y ∈ Submodule.map 𝔪.subtype (comapIdeal 𝔧 ^ (n + k) • ⊤) := by
    rw [hmap, comapIdeal_pow_smul h𝔧]; exact h1
  obtain ⟨z, hz, rfl⟩ := h1'
  have hz2 : z ∈ 𝔫.comap 𝔪.subtype := h2
  have := hk (n + k) (by omega)
  have hz3 : z ∈ comapIdeal 𝔧 ^ (n + k - k) • (comapIdeal 𝔧 ^ k • ⊤ ⊓ 𝔫.comap 𝔪.subtype) := by rw [← this]; exact ⟨hz, hz2⟩
  rw [Nat.add_sub_cancel] at hz3
  have hz4 : z ∈ comapIdeal 𝔧 ^ n • 𝔫.comap 𝔪.subtype := Submodule.smul_mono le_rfl (inf_le_right : comapIdeal 𝔧 ^ k • ⊤ ⊓ 𝔫.comap 𝔪.subtype ≤ 𝔫.comap 𝔪.subtype) hz3
  have hz5 : 𝔪.subtype z ∈ Submodule.map 𝔪.subtype (comapIdeal 𝔧 ^ n • 𝔫.comap 𝔪.subtype) := ⟨z, hz4, rfl⟩
  rw [Submodule.map_smul'', comapIdeal_pow_smul h𝔧] at hz5
  exact (Submodule.mul_le.2 fun m hm n hn => Submodule.mul_mem_mul hm (Submodule.map_comap_le _ _ hn)) hz5

end

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
