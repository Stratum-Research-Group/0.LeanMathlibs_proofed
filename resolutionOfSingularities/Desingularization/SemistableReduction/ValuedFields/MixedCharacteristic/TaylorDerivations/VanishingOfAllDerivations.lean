import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.ThetaExtension
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.GoodBasis
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.Defs
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CountableValuedDensity.ValuationIndependentMorphism
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra

open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {L : IntermediateField k Ω} {n : ℕ} {τ : Fin n → Ω} {E : ℝ≥0} {d : Fin n → Derivation k L L}

def parameterOfField (G : GoodBasisData w L τ E d) (i : Fin n) : L := ⟨τ i, G.mem i⟩

def parameterOfValuationRing (G : GoodBasisData w L τ E d) (i : Fin n) : (valuationOn w L).integer := ⟨parameterOfField G i, G.le_one i⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem isAlgebraic_of_tower (G : GoodBasisData w L τ E d) (h : L) :
    IsAlgebraic (Algebra.adjoin k (Set.range (parameterOfField G))) h := by
  have h1 : IsAlgebraic (Algebra.adjoin k (Set.range τ)) (h : Ω) :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin k (Set.range τ))
      (IntermediateField.adjoin k (Set.range τ)) Ω).2 (G.alg h h.2)
  have hmem : ∀ x : Algebra.adjoin k (Set.range (parameterOfField G)),
      ((x : L) : Ω) ∈ Algebra.adjoin k (Set.range τ) := fun x => by
    obtain ⟨x, hx⟩ := x
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  let f : Algebra.adjoin k (Set.range (parameterOfField G)) →ₐ[k] Algebra.adjoin k (Set.range τ) :=
    (L.val.comp (Algebra.adjoin k (Set.range (parameterOfField G))).val).codRestrict _ hmem
  have hf : Function.Surjective f := fun y => by
    obtain ⟨y, hy⟩ := y
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨⟨parameterOfField G i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, rfl⟩
    | algebraMap r => exact ⟨algebraMap k _ r, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a * b, by rw [map_mul, ha, hb]; rfl⟩
  exact IsAlgebraic.of_ringHom_of_comp_eq (f := f.toRingHom) (g := algebraMap L Ω) h1 hf
    (algebraMap L Ω).injective rfl

theorem isGood (G : GoodBasisData w L τ E d) : AdmissibleAlgebraData (valuationOn w L) (parameterOfField G) E d where
  one_le := G.one_le
  indep := AlgebraicIndependent.of_comp L.val G.indep
  alg := isAlgebraic_of_tower G
  le_one := G.le_one
  ge := G.ge
  dual := fun i j => by
    apply Subtype.ext
    rw [G.dual i j (parameterOfField G j) rfl]
    split_ifs <;> rfl
  bound := G.bound

theorem derivation_ext_on (w : Valuation Ω ℝ≥0) (L : IntermediateField k Ω) (a : k) :
    valuationOn w L (algebraMap k L a) = (w.comap (algebraMap k Ω)) a := rfl

theorem isIntegral_tower (w : Valuation Ω ℝ≥0) (L : IntermediateField k Ω) :
    letI := integralAlgebra (w.comap (algebraMap k Ω)) (valuationOn w L) (derivation_ext_on w L)
    IsScalarTower (w.comap (algebraMap k Ω)).integer (valuationOn w L).integer L := by
  let _ := integralAlgebra (w.comap (algebraMap k Ω)) (valuationOn w L) (derivation_ext_on w L)
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem derivations_vanish_all [CharZero k] (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (G : GoodBasisData w L τ E d)
    (hTf : TorsionFreeDifferentials (w.comap (algebraMap k Ω)) (valuationOn w L) (derivation_ext_on w L))
    (hH : VanishingFirstHomologyOfQuotient (w.comap (algebraMap k Ω)) (valuationOn w L) (derivation_ext_on w L)) : ExistsGlobalSectionLift w L τ E := by
  let _ := integralAlgebra (w.comap (algebraMap k Ω)) (valuationOn w L) (derivation_ext_on w L)
  have := isIntegral_tower w L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨θ, h0, h1, h2⟩ := (isGood G).derivations_vanish_all (τ := parameterOfValuationRing G)
    (Valuation.integer.integers (w.comap (algebraMap k Ω))) (Valuation.integer.integers (valuationOn w L))
    (derivation_ext_on w L) (fun a b ha hab => by
      obtain ⟨γ, _, h1, h2⟩ := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued hG ha hab
      exact ⟨γ, h1, h2⟩) (fun _ => rfl) hTf (hH n (parameterOfValuationRing G) (isGood G).indep)
  refine ⟨θ, ⟨h0, fun i t ht => ?_⟩, h2⟩
  have : t = parameterOfField G i := Subtype.ext ht
  rw [this, h1]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra
