import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarSubdivisionIndex
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace LatticeReduction

section
variable {C : Type} [Fintype C]

def CoversModulo (Λ : AddSubgroup (C → ℤ)) (a : ℕ) : Prop :=
  ∀ x : C → ℤ, ∃ l ∈ Λ, ∃ y : C → ℤ, x = l + a • y

lemma coversModulo_one (Λ : AddSubgroup (C → ℤ)) : CoversModulo Λ 1 := fun x => ⟨0, Λ.zero_mem, x, by simp⟩

lemma coversModulo_mul {Λ : AddSubgroup (C → ℤ)} {a b : ℕ} (ha : CoversModulo Λ a) (hb : CoversModulo Λ b) : CoversModulo Λ (a * b) := by
  intro x
  obtain ⟨l, hl, y, rfl⟩ := ha x
  obtain ⟨l', hl', z, rfl⟩ := hb y
  refine ⟨l + a • l', Λ.add_mem hl (Λ.nsmul_mem hl' _), z, ?_⟩
  rw [smul_add, smul_smul, add_assoc]

lemma exists_prime_not_coversModulo {Λ : AddSubgroup (C → ℤ)} (hfi : Λ.FiniteIndex) (hne : Λ ≠ ⊤) :
    ∃ p : ℕ, p.Prime ∧ ¬ CoversModulo Λ p := by
  by_contra h
  push Not at h
  have key : ∀ n : ℕ, n ≠ 0 → CoversModulo Λ n := by
    intro n
    refine Nat.recOnMul (motive := fun n => n ≠ 0 → CoversModulo Λ n) ?_ ?_ ?_ ?_ n
    · intro h0; exact absurd rfl h0
    · intro _; exact coversModulo_one Λ
    · intro p hp _; exact h p hp
    · intro a b ha hb hab
      obtain ⟨ha0, hb0⟩ := mul_ne_zero_iff.mp hab
      exact coversModulo_mul (ha ha0) (hb hb0)
  apply hne
  rw [eq_top_iff]
  intro x _
  obtain ⟨l, hl, y, rfl⟩ := key Λ.index hfi.index_ne_zero x
  exact Λ.add_mem hl (Λ.nsmul_index_mem y)

def reduceMod (p : ℕ) : (C → ℤ) →+ (C → ZMod p) where
  toFun x j := (x j : ZMod p)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

@[simp] lemma reduceMod_apply (p : ℕ) (x : C → ℤ) (j : C) : reduceMod p x j = (x j : ZMod p) := rfl

lemma map_reduceMod_lt_top_of_not_coversModulo {Λ : AddSubgroup (C → ℤ)} {p : ℕ} (h : ¬ CoversModulo Λ p) :
    AddSubgroup.toZModSubmodule p (Λ.map (reduceMod p)) < ⊤ := by
  unfold CoversModulo at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  refine lt_top_iff_ne_top.mpr fun htop => ?_
  have hm : reduceMod p x ∈ AddSubgroup.toZModSubmodule p (Λ.map (reduceMod p)) := htop ▸ Submodule.mem_top
  rw [AddSubgroup.mem_toZModSubmodule, AddSubgroup.mem_map] at hm
  obtain ⟨l, hl, hlx⟩ := hm
  have hd : ∀ j, (p : ℤ) ∣ x j - l j := by
    intro j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := congrFun hlx j
    simp only [reduceMod_apply] at this
    push_cast; rw [this, sub_self]
  refine hx l hl (fun j => (x j - l j) / p) (funext fun j => ?_)
  show x j = l j + p • ((x j - l j) / (p : ℤ))
  rw [nsmul_eq_mul, Int.mul_ediv_cancel' (hd j)]; ring

end

section
variable {C : Type} [Fintype C] [DecidableEq C]

lemma exists_mem_rationalDual_unitBox_of_not_coversModulo {Λ : AddSubgroup (C → ℤ)} {p : ℕ} (hp : p.Prime) (h : ¬ CoversModulo Λ p) :
    ∃ w ∈ rationalDual Λ, w ≠ 0 ∧ ∀ j, 0 ≤ w j ∧ w j < 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨f, hf0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (map_reduceMod_lt_top_of_not_coversModulo (Λ := Λ) h)
  set u : C → ZMod p := fun i => f (fun j => if i = j then 1 else 0) with hu
  have hfx : ∀ x : C → ZMod p, f x = ∑ i, x i * u i := by
    intro x; rw [LinearMap.pi_apply_eq_sum_univ f x]; rfl
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨fun j => ((u j).val : ℚ) / p, ?_, ?_, ?_⟩
  · intro l hl
    have hred : f (reduceMod p l) = 0 := by
      have : reduceMod p l ∈ AddSubgroup.toZModSubmodule p (Λ.map (reduceMod p)) := by
        rw [AddSubgroup.mem_toZModSubmodule]; exact AddSubgroup.mem_map_of_mem _ hl
      exact hker this
    rw [hfx] at hred
    set s : ℤ := ∑ i, ((u i).val : ℤ) * l i with hs
    have hsd : (p : ℤ) ∣ s := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hs]
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id]
      rw [← hred]; simp only [reduceMod_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    obtain ⟨t, ht⟩ := hsd
    refine ⟨t, ?_⟩
    have hsq : (s : ℚ) = ∑ i, ((u i).val : ℚ) * (l i : ℚ) := by rw [hs]; push_cast; rfl
    have : ∑ j, ((u j).val : ℚ) / p * (l j : ℚ) = (s : ℚ) / p := by
      rw [hsq, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, ht]; push_cast; field_simp
  · intro hw
    apply hf0
    apply LinearMap.ext
    intro x
    rw [hfx, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrFun hw i
    simp only [Pi.zero_apply, div_eq_zero_iff, hpq, or_false, Nat.cast_eq_zero, ZMod.val_eq_zero] at this
    rw [this, mul_zero]
  · intro j
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast ZMod.val_lt (u j)

end

end LatticeReduction

theorem existsNonzeroDualPointInUnitBox : ExistsNonzeroDualPointInUnitBox := by
  intro C _ Λ hfi hne
  classical
  obtain ⟨p, hp, h⟩ := LatticeReduction.exists_prime_not_coversModulo hfi hne
  exact LatticeReduction.exists_mem_rationalDual_unitBox_of_not_coversModulo hp h

namespace LatticeReduction

def restrict {C C' : Type} (g : C' → C) : (C → ℤ) →+ (C' → ℤ) where
  toFun l := l ∘ g
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma restrict_apply {C C' : Type} (g : C' → C) (l : C → ℤ) (ξ : C') : restrict g l ξ = l (g ξ) := rfl

end LatticeReduction

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
