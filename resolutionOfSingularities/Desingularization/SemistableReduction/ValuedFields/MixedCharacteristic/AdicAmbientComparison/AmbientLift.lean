import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.AdicAmbientComparison.AmbientRing
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.AdicAmbientComparison.AmbientLiftApply
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem flat_of_injective {M : Type u} [AddCommGroup M] [Module (LocalUniformization.valuationRing k w) M] (f : M →ₗ[LocalUniformization.valuationRing k w] Ω)
    (hf : Function.Injective f) : Module.Flat (LocalUniformization.valuationRing k w) M := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
  have h1 := congrArg f ha
  rw [Submonoid.smul_def, map_smul, map_zero, Algebra.smul_def] at h1
  have h2 : f x = 0 := (mul_eq_zero.1 h1).resolve_left (algebraMap_ne_zero (nonZeroDivisors.ne_zero a.2))
  exact (Submodule.mem_bot _).2 (hf (by rw [h2, map_zero]))

theorem exists_ambient_lift (hLift : NewtonLifting.lift.{u, u, u, u}) (hc : PositiveCharacteristic.IsCompleteValuation w) (K₁ K₂ : IntermediateField k Ω)
    (hK₂ : IsClosed w K₂) {n : ℕ} (τ₁ : Fin n → valuationRing w K₁) (τ₂ : Fin n → valuationRing w K₂)
    (hind : AlgebraicIndependent k (fun j => (τ₁ j : Ω))) (a π π' : LocalUniformization.valuationRing k w) (ha : a ≠ 0)
    (hπ0 : π ≠ 0) (hπ : π = a * π') (hlt : w (algebraMap k Ω π) < w (algebraMap k Ω a) ^ 2)
    (hR : IsLiftable w K₁ τ₁ a)
    (happ : ∀ x : valuationRing w K₁, ∃ r : valuationRing w K₂, w ((x : Ω) - r) ≤ w (algebraMap k Ω π))
    (hτ : ∀ j, w ((τ₁ j : Ω) - τ₂ j) ≤ w (algebraMap k Ω π)) :
    ∃ φ : valuationRing w K₁ →ₐ[LocalUniformization.valuationRing k w] valuationRing w K₂, (∀ j, φ (τ₁ j) = τ₂ j) ∧
      ∀ x, w ((φ x : Ω) - x) ≤ w (algebraMap k Ω π') := by
  let integerAlgebra : Algebra (LocalUniformization.valuationRing k w) (restrict w K₁).integer :=
    FormalSmoothness.integralAlgebra (w.comap (algebraMap k Ω)) (restrict w K₁) (fun _ => rfl)
  let val₁ : (restrict w K₁).integer →ₐ[LocalUniformization.valuationRing k w] Ω :=
    { toFun := fun x => ((x : K₁) : Ω)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hval₁ : Function.Injective val₁ := fun x y h => Subtype.ext (Subtype.ext h)
  have hval₁' : ∀ x : (restrict w K₁).integer, w (val₁ x) ≤ 1 := fun x => x.2
  have hindV : AlgebraicIndependent (LocalUniformization.valuationRing k w) (fun i => toValuationRing (τ₁ i)) := by
    rw [← val₁.algebraicIndependent_iff hval₁]
    exact hind.restrictScalars (K := k) (Subtype.val_injective)
  have F1 : Module.Flat (LocalUniformization.valuationRing k w) (restrict w K₁).integer := flat_of_injective val₁.toLinearMap hval₁
  have F2 : Module.Flat (LocalUniformization.valuationRing k w) (valuationRing w K₂) := flat K₂
  have ha1 : w (algebraMap k Ω a) ≤ 1 := a.2
  have hπ1 : w (algebraMap k Ω π) < 1 := lt_of_lt_of_le hlt (pow_le_one₀ zero_le ha1)
  have hπ'0 : π' ≠ 0 := fun h => hπ0 (by rw [hπ, h, mul_zero])
  have hππ' : w (algebraMap k Ω π) ≤ w (algebraMap k Ω π') := by
    rw [hπ]
    change w (algebraMap k Ω ((a : k) * (π' : k))) ≤ _
    rw [map_mul, map_mul]
    exact mul_le_of_le_one_left zero_le ha1
  have happ' : ∀ x : (restrict w K₁).integer, ∃ r : valuationRing w K₂, w (val₁ x - r) ≤ w (algebraMap k Ω π) :=
    fun x => happ ⟨val₁ x, (x : K₁).2, x.2⟩
  choose g hg using happ'
  have key : ∀ (x : (restrict w K₁).integer) (r : valuationRing w K₂), w (val₁ x - r) ≤ w (algebraMap k Ω π) →
      Ideal.Quotient.mk (Ideal.span {algebraMap (LocalUniformization.valuationRing k w) (valuationRing w K₂) π}) (g x) =
        Ideal.Quotient.mk (Ideal.span {algebraMap (LocalUniformization.valuationRing k w) (valuationRing w K₂) π}) r := by
    intro x r h
    rw [Ideal.Quotient.eq, mem_span_one hπ0]
    change w ((g x : Ω) - (r : Ω)) ≤ _
    have : (g x : Ω) - (r : Ω) = (val₁ x - r) - (val₁ x - g x) := by ring
    rw [this]
    exact (w.map_sub _ _).trans (max_le h (hg x))
  let f₀ : (restrict w K₁).integer →ₐ[LocalUniformization.valuationRing k w]
      valuationRing w K₂ ⧸ Ideal.span {algebraMap (LocalUniformization.valuationRing k w) (valuationRing w K₂) π} :=
    { toFun := fun x => Ideal.Quotient.mk _ (g x)
      map_one' := key 1 1 (by rw [map_one]; simp)
      map_zero' := key 0 0 (by rw [map_zero]; simp)
      map_mul' := fun x y => by
        rw [← map_mul]
        refine key (x * y) (g x * g y) ?_
        rw [map_mul]
        change w (val₁ x * val₁ y - (g x : Ω) * (g y : Ω)) ≤ _
        have : val₁ x * val₁ y - (g x : Ω) * (g y : Ω) =
            (val₁ x - g x) * val₁ y + (g x : Ω) * (val₁ y - g y) := by ring
        rw [this]
        refine (w.map_add _ _).trans (max_le ?_ ?_)
        · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (hval₁' y)).trans (hg x)
        · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (g x).2.2).trans (hg y)
      map_add' := fun x y => by
        rw [← RingHom.map_add]
        refine key (x + y) (g x + g y) ?_
        rw [map_add]
        change w (val₁ x + val₁ y - ((g x : Ω) + (g y : Ω))) ≤ _
        have : val₁ x + val₁ y - ((g x : Ω) + (g y : Ω)) = (val₁ x - g x) + (val₁ y - g y) := by
          ring
        rw [this]
        exact (w.map_add _ _).trans (max_le (hg x) (hg y))
      commutes' := fun c => key _ (algebraMap (LocalUniformization.valuationRing k w) (valuationRing w K₂) c) (by
        rw [val₁.commutes, coe_algebraMap]
        change w (algebraMap k Ω c - algebraMap k Ω c) ≤ _
        rw [sub_self, map_zero]; exact zero_le) }
  obtain ⟨F, hF1, hF2⟩ := lift_apply hLift k (w.comap (algebraMap k Ω)) (restrict w K₁).integer (valuationRing w K₂)
    (fun i => toValuationRing (τ₁ i)) τ₂ hindV a π π' ha hπ hlt hR.1 hR.2 (isAdic hc hK₂ hπ0 hπ1) f₀
    (fun j => key _ _ (hτ j))
  let toVHom : valuationRing w K₁ →ₐ[LocalUniformization.valuationRing k w] (restrict w K₁).integer :=
    { toFun := toValuationRing
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  refine ⟨F.comp toVHom, fun j => hF1 j, fun x => ?_⟩
  have h1 := (mem_span_one hπ'0 _).1 (hF2 (toValuationRing x) (g (toValuationRing x)) rfl)
  change w ((F (toValuationRing x) : Ω) - (x : Ω)) ≤ _
  have : (F (toValuationRing x) : Ω) - (x : Ω) =
      ((F (toValuationRing x) : Ω) - (g (toValuationRing x) : Ω)) - (val₁ (toValuationRing x) - g (toValuationRing x)) := by
    change _ = ((F (toValuationRing x) : Ω) - (g (toValuationRing x) : Ω)) - ((x : Ω) - g (toValuationRing x))
    ring
  rw [this]
  exact (w.map_sub _ _).trans (max_le h1 ((hg (toValuationRing x)).trans hππ'))

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift
