import Mathlib

noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure
universe u

structure DiscreteNormedCompletion (F : Type u) [Field F] where
  K : Type u
  [instNontriviallyNormedFieldField : NontriviallyNormedField K]
  [um : IsUltrametricDist K]
  [cs : CompleteSpace K]
  ι : F →+* K
  t : F
  h3 : ‖ι t‖ = Real.exp (-1)
  h5 : ∀ f : K, f ≠ 0 → ∃ n : ℤ, ‖f‖ = Real.exp n

attribute [instance] DiscreteNormedCompletion.instNontriviallyNormedFieldField DiscreteNormedCompletion.um DiscreteNormedCompletion.cs

namespace DiscreteNormedCompletion
variable {F : Type u} [Field F]

theorem countable_range_spectralNorm (B : DiscreteNormedCompletion F) : (Set.range (spectralNorm B.K (AlgebraicClosure B.K))).Countable := by
  refine Set.Countable.mono ?_ ((Set.countable_range (fun p : ℤ × ℕ => (Real.exp p.1) ^ (1 / (p.2 : ℝ)))).union
    (Set.countable_range (fun m : ℕ => (0 : ℝ) ^ (1 / (m : ℝ)))))
  rintro _ ⟨x, rfl⟩
  rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow]
  by_cases h : (minpoly B.K x).coeff 0 = 0
  · right
    exact ⟨(minpoly B.K x).natDegree, by rw [h, norm_zero]⟩
  · left
    obtain ⟨n, hn⟩ := B.h5 _ h
    exact ⟨(n, (minpoly B.K x).natDegree), by rw [hn]⟩

abbrev algClosure (B : DiscreteNormedCompletion F) : Type u := AlgebraicClosure B.K

@[reducible] def algebraAlgClosure (B : DiscreteNormedCompletion F) : Algebra F (algClosure B) :=
  ((algebraMap B.K (algClosure B)).comp B.ι).toAlgebra

attribute [local instance] algebraAlgClosure

def liftAlgClosure (B : DiscreteNormedCompletion F) : AlgebraicClosure F →ₐ[F] algClosure B := IsAlgClosed.lift

theorem liftAlgClosure_algebraMap (B : DiscreteNormedCompletion F) (r : F) :
    liftAlgClosure B (algebraMap F (AlgebraicClosure F) r) = algebraMap B.K (algClosure B) (B.ι r) :=
  (liftAlgClosure B).commutes r

theorem spectralNorm_mul (B : DiscreteNormedCompletion F) (x y : algClosure B) :
    spectralNorm B.K (algClosure B) (x * y) = spectralNorm B.K (algClosure B) x * spectralNorm B.K (algClosure B) y :=
  spectralAlgNorm_mul x y

def spectralNormValue (B : DiscreteNormedCompletion F) (x : AlgebraicClosure F) : ℝ≥0 := ⟨spectralNorm B.K (algClosure B) (liftAlgClosure B x), spectralNorm_nonneg _⟩

theorem coe_spectralNormValue (B : DiscreteNormedCompletion F) (x : AlgebraicClosure F) : ((spectralNormValue B x : ℝ≥0) : ℝ) = spectralNorm B.K (algClosure B) (liftAlgClosure B x) := rfl

def valuation (B : DiscreteNormedCompletion F) : Valuation (AlgebraicClosure F) ℝ≥0 where
  toFun := spectralNormValue B
  map_zero' := NNReal.eq (by rw [coe_spectralNormValue, map_zero, spectralNorm_zero, NNReal.coe_zero])
  map_one' := NNReal.eq (by rw [coe_spectralNormValue, map_one, spectralNorm_one, NNReal.coe_one])
  map_mul' x y := NNReal.eq (by rw [coe_spectralNormValue, NNReal.coe_mul, coe_spectralNormValue, coe_spectralNormValue, map_mul, spectralNorm_mul])
  map_add_le_max' x y := by
    show spectralNormValue B (x + y) ≤ max (spectralNormValue B x) (spectralNormValue B y)
    rw [← NNReal.coe_le_coe, NNReal.coe_max, coe_spectralNormValue, coe_spectralNormValue, coe_spectralNormValue, map_add]
    exact isNonarchimedean_spectralNorm _ _

theorem coe_valuation (B : DiscreteNormedCompletion F) (x : AlgebraicClosure F) : ((valuation B x : ℝ≥0) : ℝ) = spectralNorm B.K (algClosure B) (liftAlgClosure B x) := rfl

theorem coe_valuation_algebraMap (B : DiscreteNormedCompletion F) (r : F) :
    ((valuation B (algebraMap F (AlgebraicClosure F) r) : ℝ≥0) : ℝ) = ‖B.ι r‖ := by
  rw [coe_valuation, liftAlgClosure_algebraMap, spectralNorm_extends]

theorem countable_range_valuation (B : DiscreteNormedCompletion F) : (Set.range (valuation B)).Countable := by
  refine ((countable_range_spectralNorm B).image Real.toNNReal).mono ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨_, ⟨liftAlgClosure B x, rfl⟩, ?_⟩
  ext
  simp [Real.coe_toNNReal _ (spectralNorm_nonneg _), coe_valuation]

theorem exists_valuation_algebraMap_eq_uniformizer_zpow (B : DiscreteNormedCompletion F) (r : F) (hr : r ≠ 0) :
    ∃ n : ℤ, valuation B (algebraMap F (AlgebraicClosure F) r) = valuation B (algebraMap F (AlgebraicClosure F) B.t) ^ n := by
  obtain ⟨n, hn⟩ := B.h5 (B.ι r) ((map_ne_zero B.ι).2 hr)
  refine ⟨-n, NNReal.eq ?_⟩
  rw [NNReal.coe_zpow, coe_valuation_algebraMap, coe_valuation_algebraMap, B.h3, hn, ← Real.rpow_intCast, ← Real.exp_mul]
  congr 1
  push_cast
  ring

theorem isAlgebraic_fieldRange_algebraMap (F : Type u) [Field F] (x : AlgebraicClosure F) :
    IsAlgebraic (algebraMap F (AlgebraicClosure F)).fieldRange x := by
  have h : RingHom.comp (algebraMap (algebraMap F (AlgebraicClosure F)).fieldRange (AlgebraicClosure F))
      (algebraMap F (AlgebraicClosure F)).rangeRestrictField =
        RingHom.comp (RingHom.id (AlgebraicClosure F)) (algebraMap F (AlgebraicClosure F)) := by
    ext r
    rfl
  exact IsAlgebraic.ringHom_of_comp_eq (algebraMap F (AlgebraicClosure F)).rangeRestrictField
    (RingHom.id (AlgebraicClosure F))
    (Algebra.IsAlgebraic.isAlgebraic x) (algebraMap F (AlgebraicClosure F)).rangeRestrictField.injective h

end DiscreteNormedCompletion
end Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure
