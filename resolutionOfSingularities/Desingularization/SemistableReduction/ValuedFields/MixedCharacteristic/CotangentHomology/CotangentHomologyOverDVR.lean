import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomology.StandardSemistableCotangentHomology
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.CotangentOfCover
open Algebra
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology

open Desingularization.SemistableReduction.PositiveCharUniformization

variable {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0} {v : Valuation L ℝ≥0}

theorem firstCotangentHomology_subsingleton_of_isEtaleChart (hext : ∀ a : C, v (algebraMap C L a) = vC a) {r c s : ℕ} {π : vC.integer} {R : Subalgebra vC.integer L}
    {x : Fin (r + 1) → L} {y : Fin c → L} {W : Fin s → L} (h : IsEtaleSemistableChart vC v π R x y W)
    (hdom : IsDomain (StandardSemistableRing vC.integer r π) ∧ algebraMap vC.integer (StandardSemistableRing vC.integer r π) π ≠ 0) :
    letI := FormalSmoothness.integralAlgebra vC v hext
    ∀ R' : Subalgebra vC.integer v.integer, (∀ f : v.integer, f ∈ R' ↔ (f : L) ∈ R) →
      Subsingleton (H1Cotangent vC.integer R') := by
  letI := FormalSmoothness.integralAlgebra vC v hext
  intro R' hR'
  obtain ⟨-, -, ⟨E, f, hf, -, -, -, hE1, hR⟩, -⟩ := h
  have := hdom.1
  have hE : Subsingleton (H1Cotangent vC.integer E) := firstCotangentHomology_subsingleton_of_etale f hf (firstCotangentHomology_semistablePolynomialRing vC.integer r π c s hdom.2)
  have hER : ∀ e : E, (e : L) ∈ R := fun e => (hR _).2 ⟨e, e.2, 1, E.one_mem, map_one v, (div_one _).symm⟩
  let j : E →+* R' :=
    { toFun := fun e => ⟨⟨e, hE1 e e.2⟩, (hR' _).2 (hER e)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra E R' := j.toAlgebra
  have : IsScalarTower vC.integer E R' := .of_algebraMap_eq fun a => rfl
  let M : Submonoid E :=
    { carrier := {b | v (b : L) = 1}
      one_mem' := map_one v
      mul_mem' := fun {a b} ha hb => by
        change v ((a : L) * b) = 1
        rw [map_mul, ha, hb, mul_one] }
  have : IsLocalization M R' := by
    rw [isLocalization_iff]
    refine ⟨fun b => ?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · have hb : v ((b : E) : L) = 1 := b.2
      have hb0 : ((b : E) : L) ≠ 0 := fun h0 => by rw [h0, map_zero] at hb; exact zero_ne_one hb
      have h1 : v ((b : E) : L)⁻¹ ≤ 1 := by rw [map_inv₀, hb, inv_one]
      have h2 : ((b : E) : L)⁻¹ ∈ R := (hR _).2 ⟨1, E.one_mem, b, (b : E).2, hb, (one_div _).symm⟩
      refine IsUnit.of_mul_eq_one (⟨⟨_, h1⟩, (hR' _).2 h2⟩ : R') ?_
      apply Subtype.ext; apply Subtype.ext
      exact mul_inv_cancel₀ hb0
    · obtain ⟨a, ha, b, hb, hb1, hz⟩ := (hR _).1 ((hR' _).1 z.2)
      have hb0 : b ≠ 0 := fun h0 => by rw [h0, map_zero] at hb1; exact zero_ne_one hb1
      refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, hb1⟩), ?_⟩
      apply Subtype.ext; apply Subtype.ext
      change ((z : v.integer) : L) * b = a
      rw [hz, div_mul_cancel₀ _ hb0]
    · have : a = b := Subtype.ext (congrArg (fun t : R' => ((t : v.integer) : L)) hab)
      rw [this]
  exact firstCotangentHomology_subsingleton_localization vC.integer R' M hE

noncomputable def chartValuation (hext : ∀ a : C, v (algebraMap C L a) = vC a) :
    letI := FormalSmoothness.integralAlgebra vC v hext
    v.integer →ₐ[vC.integer] L :=
  letI := FormalSmoothness.integralAlgebra vC v hext
  { v.integer.subtype with commutes' := fun _ => rfl }

theorem firstCotangentHomology_subsingleton_of_dvr (hext : ∀ a : C, v (algebraMap C L a) = vC a)
    (hcov : ∀ S : Finset v.integer, ∃ (r c s : ℕ) (π : vC.integer) (R : Subalgebra vC.integer L)
      (x : Fin (r + 1) → L) (y : Fin c → L) (W : Fin s → L), IsEtaleSemistableChart vC v π R x y W ∧
      (IsDomain (StandardSemistableRing vC.integer r π) ∧ algebraMap vC.integer (StandardSemistableRing vC.integer r π) π ≠ 0) ∧ ∀ a ∈ S, (a : L) ∈ R) :
    letI := FormalSmoothness.integralAlgebra vC v hext
    Subsingleton (H1Cotangent vC.integer v.integer) := by
  letI := FormalSmoothness.integralAlgebra vC v hext
  refine FormalSmoothness.subsingleton_firstCotangentHomology_of_cover vC.integer v.integer fun S => ?_
  obtain ⟨r, c, s, π, R, x, y, W, hch, hdom, hS⟩ := hcov S
  exact ⟨R.comap (chartValuation hext), fun a ha => hS a ha, firstCotangentHomology_subsingleton_of_isEtaleChart hext hch hdom _ fun f => Iff.rfl⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology
