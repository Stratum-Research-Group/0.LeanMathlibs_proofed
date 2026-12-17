import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffSeriesDerivation
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u v w

structure IsDerivationOver {A : Type v} {M : Type w} [CommRing A] [CommRing M] (φ : A →+* M) (D : A → M) : Prop where
  add : ∀ a b, D (a + b) = D a + D b
  leib : ∀ a b, D (a * b) = φ a * D b + φ b * D a

namespace IsDerivationOver
variable {A : Type v} {M : Type w} [CommRing A] [CommRing M] {φ : A →+* M} {D : A → M}

theorem map_zero (h : IsDerivationOver φ D) : D 0 = 0 := by
  have e := h.add 0 0
  rw [add_zero] at e
  linear_combination -e

theorem map_one (h : IsDerivationOver φ D) : D 1 = 0 := by
  have e := h.leib 1 1
  rw [mul_one, _root_.map_one, one_mul] at e
  linear_combination -e

end IsDerivationOver

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_ringHom_derivation_extension_of_isLocalizationOf {z ξ : Subalgebra k K} (hl : IsLocalizationOf z ξ) {L : Type v} [Field L]
    (Φ : z →+* L) (hΦ : ∀ b : z, IsUnitIn ξ (b : K) → Φ b ≠ 0) :
    ∃ Ψ : ξ →+* L, (∀ x : ξ, ∀ a b : z, IsUnitIn ξ (b : K) → (x : K) = a / b → Ψ x = Φ a / Φ b) ∧
      ∀ δ : z → L, IsDerivationOver Φ δ → ∃ Δ : ξ → L, IsDerivationOver Ψ Δ ∧ ∀ f : z, Δ (Subalgebra.inclusion hl.1 f) = δ f := by
  have hx := fun x : ξ => hl.2 x x.2
  choose A hA B hB hBu hAB using hx
  let a' : ξ → z := fun x => ⟨A x, hA x⟩
  let b' : ξ → z := fun x => ⟨B x, hB x⟩
  have hb0 : ∀ x, Φ (b' x) ≠ 0 := fun x => hΦ _ (hBu x)
  have cross : ∀ (x : ξ) (a b : z), IsUnitIn ξ (b : K) → (x : K) = a / b → a' x * b = a * b' x := by
    intro x a b hb hx
    apply Subtype.ext
    have h1 := hAB x
    have hb0' : (b : K) ≠ 0 := hb.2.1
    have hB0 : B x ≠ 0 := (hBu x).2.1
    simp only [Subalgebra.coe_mul, a', b']
    rw [hx] at h1
    field_simp at h1
    linear_combination -h1
  have hunit1 : IsUnitIn ξ ((1 : z) : K) := ⟨one_mem ξ, one_ne_zero, by simp⟩
  have hunitmul : ∀ b c : z, IsUnitIn ξ (b : K) → IsUnitIn ξ (c : K) → IsUnitIn ξ ((b * c : z) : K) :=
    fun b c hb hc => by
      simp only [Subalgebra.coe_mul]; exact isUnitIn_mul hb hc
  let Ψf : ξ → L := fun x => Φ (a' x) / Φ (b' x)
  have rep : ∀ (x : ξ) (a b : z), IsUnitIn ξ (b : K) → (x : K) = a / b → Ψf x = Φ a / Φ b := by
    intro x a b hb hx
    have h := congrArg Φ (cross x a b hb hx)
    rw [map_mul, map_mul] at h
    rw [div_eq_div_iff (hb0 x) (hΦ b hb)]
    exact h
  have hval : ∀ x : ξ, (x : K) = (a' x : K) / (b' x : K) := fun x => hAB x
  have hsum : ∀ x y : ξ, ((x + y : ξ) : K) =
      ((a' x * b' y + a' y * b' x : z) : K) / ((b' x * b' y : z) : K) := by
    intro x y
    have h1 := (hBu x).2.1
    have h2 := (hBu y).2.1
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, hval x, hval y]
    simp only [a', b']
    field_simp
  have hprod : ∀ x y : ξ, ((x * y : ξ) : K) = ((a' x * a' y : z) : K) / ((b' x * b' y : z) : K) := by
    intro x y
    simp only [Subalgebra.coe_mul, hval x, hval y]
    simp only [a', b']
    ring
  have hincl : ∀ f : z, ((Subalgebra.inclusion hl.1 f : ξ) : K) = (f : K) / ((1 : z) : K) := by
    intro f; simp
  let Ψ : ξ →+* L :=
    { toFun := Ψf
      map_one' := by
        rw [rep 1 1 1 hunit1 (by simp)]; simp
      map_mul' := fun x y => by
        rw [rep (x * y) _ _ (hunitmul _ _ (hBu x) (hBu y)) (hprod x y)]
        simp only [Ψf, map_mul]
        field_simp
      map_zero' := by
        rw [rep 0 0 1 hunit1 (by simp)]; simp
      map_add' := fun x y => by
        rw [rep (x + y) _ _ (hunitmul _ _ (hBu x) (hBu y)) (hsum x y)]
        simp only [Ψf, map_mul, map_add]
        field_simp [hb0 x, hb0 y] }
  refine ⟨Ψ, rep, fun δ hδ => ?_⟩
  let Δf : ξ → L := fun x => (Φ (b' x) * δ (a' x) - Φ (a' x) * δ (b' x)) / Φ (b' x) ^ 2
  have repΔ : ∀ (x : ξ) (a b : z), IsUnitIn ξ (b : K) → (x : K) = a / b →
      Δf x = (Φ b * δ a - Φ a * δ b) / Φ b ^ 2 := by
    intro x a b hb hx
    have hc := cross x a b hb hx
    have h1 := congrArg Φ hc
    have h2 := congrArg δ hc
    rw [map_mul, map_mul] at h1
    rw [hδ.leib, hδ.leib] at h2
    have e0 := hb0 x
    have e1 := hΦ b hb
    rw [div_eq_div_iff (pow_ne_zero 2 e0) (pow_ne_zero 2 e1)]
    linear_combination (Φ (b' x) * Φ b) * h2 - (δ (b' x) * Φ b + δ b * Φ (b' x)) * h1
  refine ⟨Δf, ⟨fun x y => ?_, fun x y => ?_⟩, fun f => ?_⟩
  · rw [repΔ (x + y) _ _ (hunitmul _ _ (hBu x) (hBu y)) (hsum x y)]
    simp only [Δf, map_add, map_mul, hδ.add, hδ.leib]
    field_simp [hb0 x, hb0 y]
    ring
  · rw [repΔ (x * y) _ _ (hunitmul _ _ (hBu x) (hBu y)) (hprod x y)]
    change _ = Ψf x * Δf y + Ψf y * Δf x
    simp only [Δf, Ψf, map_mul, hδ.leib]
    field_simp [hb0 x, hb0 y]
    ring
  · rw [repΔ _ f 1 hunit1 (hincl f)]
    simp [hδ.map_one]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
