import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.EmbeddingExtensionDefs
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.ResidueAlgebraicAdjoin
import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.CoefficientCalculus

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries (exists_addMonoidHom_extension_of_divisible)

def valueGroup {kF : Type u} [Field kF] (D : ValuedFieldWithResidue kF) : AddSubgroup ℝ where
  carrier := {g | D.IsValue g}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x * y, by rw [map_mul, NNReal.coe_mul, hx, hy, ← Real.exp_add]; congr 1; ring⟩
  neg_mem' := by
    rintro a ⟨x, hx⟩
    exact ⟨x⁻¹, by rw [map_inv₀, NNReal.coe_inv, hx, ← Real.exp_neg]⟩

theorem exists_valueSection_extension_of_isometry {kF kF' : Type u} [Field kF] [Field kF'] (D : ValuedFieldWithResidue kF) (D' : ValuedFieldWithResidue kF')
    [IsAlgClosed D'.F] (i : D.F →+* D'.F) (hi : ∀ x, D'.v (i x) = D.v x) (s : D.ValueSection) (s₀ : D'.ValueSection) :
    ∃ s' : D'.ValueSection, ∀ g, D.IsValue g → s'.s g = i (s.s g) := by
  classical
  let U : Subgroup D'.Fˣ :=
    { carrier := {x | D'.v (x : D'.F) = 1}
      mul_mem' := fun {a b} ha hb => by
        change D'.v ((a * b : D'.Fˣ) : D'.F) = 1
        rw [Units.val_mul, map_mul, show D'.v (a : D'.F) = 1 from ha, show D'.v (b : D'.F) = 1 from hb, one_mul]
      one_mem' := by change D'.v ((1 : D'.Fˣ) : D'.F) = 1; rw [Units.val_one, map_one]
      inv_mem' := fun {a} ha => by
        change D'.v ((a⁻¹ : D'.Fˣ) : D'.F) = 1
        rw [Units.val_inv_eq_inv_val, map_inv₀, show D'.v (a : D'.F) = 1 from ha, inv_one] }
  have hUdiv : ∀ (x : U) (n : ℕ), 0 < n → ∃ y : U, y ^ n = x := by
    intro x n hn
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((x : D'.Fˣ) : D'.F) hn
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hz
      exact (x : D'.Fˣ).ne_zero hz.symm
    have hvz : D'.v z = 1 := by
      have h1 : D'.v z ^ n = 1 := by rw [← map_pow, hz]; exact x.2
      exact (pow_eq_one_iff.1 h1).resolve_right hn.ne'
    exact ⟨⟨Units.mk0 z hz0, hvz⟩, Subtype.ext (Units.ext hz)⟩
  have hIV : ∀ g, D.IsValue g → D'.IsValue g := fun g ⟨x, hx⟩ => ⟨i x, by rw [hi]; exact hx⟩
  let q : ℝ → D'.F := fun g => i (s.s g) / s₀.s g
  have hs₀ne : ∀ g, D'.IsValue g → s₀.s g ≠ 0 := fun g hg h => by
    have h1 := s₀.s_val g hg
    rw [h, map_zero, NNReal.coe_zero] at h1
    exact (Real.exp_pos _).ne h1
  have hqv : ∀ g, D.IsValue g → D'.v (q g) = 1 := fun g hg => by
    have h1 : D'.v (i (s.s g)) = D'.v (s₀.s g) :=
      NNReal.coe_injective (by rw [hi, s.s_val g hg, s₀.s_val g (hIV g hg)])
    have h2 : D'.v (s₀.s g) ≠ 0 := (Valuation.ne_zero_iff _).2 (hs₀ne g (hIV g hg))
    change D'.v (i (s.s g) / s₀.s g) = 1
    rw [map_div₀, h1, div_self h2]
  have hq0 : ∀ g, D.IsValue g → q g ≠ 0 := fun g hg h => by
    have h1 := hqv g hg
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hqadd : ∀ g h, D.IsValue g → D.IsValue h → q (g + h) = q g * q h := fun g h hg hh => by
    change i (s.s (g + h)) / s₀.s (g + h) = i (s.s g) / s₀.s g * (i (s.s h) / s₀.s h)
    rw [s.s_add g h hg hh, s₀.s_add g h (hIV g hg) (hIV h hh), map_mul, mul_div_mul_comm]
  let Γ' := valueGroup D'
  let A : AddSubgroup Γ' := (valueGroup D).comap Γ'.subtype
  let c : A →+ Additive U := AddMonoidHom.mk'
    (fun a => Additive.ofMul (⟨Units.mk0 (q ((a : Γ') : ℝ)) (hq0 _ a.2), hqv _ a.2⟩ : U))
    (fun a b => congrArg Additive.ofMul (Subtype.ext (Units.ext (hqadd _ _ a.2 b.2))))
  obtain ⟨c', hc'⟩ := exists_addMonoidHom_extension_of_divisible hUdiv A c
  let S : ℝ → D'.F := fun g => if h : D'.IsValue g then s₀.s g * ((((c' (⟨g, h⟩ : Γ')).toMul : U) : D'.Fˣ) : D'.F) else 0
  have hS : ∀ g (h : D'.IsValue g), S g = s₀.s g * ((((c' (⟨g, h⟩ : Γ')).toMul : U) : D'.Fˣ) : D'.F) := fun g h => dif_pos h
  have hext : ∀ g, D.IsValue g → S g = i (s.s g) := fun g hg => by
    rw [hS g (hIV g hg)]
    have h1 : c' (⟨g, hIV g hg⟩ : Γ') = c ⟨⟨g, hIV g hg⟩, hg⟩ := hc' ⟨⟨g, hIV g hg⟩, hg⟩
    rw [h1]
    change s₀.s g * (i (s.s g) / s₀.s g) = _
    rw [mul_div_cancel₀ _ (hs₀ne g (hIV g hg))]
  refine ⟨⟨S, fun g hg => ?_, fun g h hg hh => ?_⟩, hext⟩
  · rw [hS g hg, map_mul, show D'.v ((((c' (⟨g, hg⟩ : Γ')).toMul : U) : D'.Fˣ) : D'.F) = 1 from
      ((c' (⟨g, hg⟩ : Γ')).toMul : U).2, mul_one]
    exact s₀.s_val g hg
  · have hgh : D'.IsValue (g + h) := Γ'.add_mem hg hh
    rw [hS g hg, hS h hh, hS (g + h) hgh, s₀.s_add g h hg hh]
    have h1 : c' (⟨g + h, hgh⟩ : Γ') = c' (⟨g, hg⟩ : Γ') + c' (⟨h, hh⟩ : Γ') := by
      rw [← map_add]; rfl
    rw [h1, toMul_add, Subgroup.coe_mul, Units.val_mul]
    ring

end Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
