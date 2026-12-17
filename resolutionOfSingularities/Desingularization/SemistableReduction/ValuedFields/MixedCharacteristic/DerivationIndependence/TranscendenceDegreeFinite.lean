import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationIndependence.DerivationAlgebraicIndependence
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationIndependence.ThickValuedFunctionField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TranscendenceBasisTransfer
open IntermediateField
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

theorem finite_trdeg {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (K : IntermediateField k Ω) {n : ℕ} (g : Fin n → Ω)
    (hgK : ∀ i, g i ∈ K) (hg : AlgebraicIndependent k g) (hint : ∀ a ∈ K, IsIntegral (adjoin k (Set.range g)) a) :
    Algebra.trdeg k K = n := by
  have h := AdditiveCurves.SeparableValuationBounds.trdeg_eq_of_transcendenceBasis K (g ∘ ULift.down : ULift.{u} (Fin n) → Ω) (fun i => hgK _)
    (hg.comp _ ULift.down_injective) (by rw [ULift.down_surjective.range_comp g]; exact hint)
  rw [← h]
  simp

theorem trdeg_eq : TranscendenceDegreeBound.{u} := by
  intro p _ k Ω _ _ _ _ _ w _ L n τb E H θ hθ hsep
  obtain ⟨d₀, B⟩ := H.basis
  obtain ⟨t, d, ht, hd, -⟩ := H.derivationBasisL.der
  have := TiltOfAlgebraicClosure.tilt_perfectRing (p := p) (w := w) (k := k)
  have hτ0 : ∀ i, τb i ≠ 0 := by
    intro i h0
    have h1 := B.ge i
    have h2 : tauPow τb 0 i = 0 := by
      change ((pthRoot 0 (τb i) : integers w) : Ω) = 0
      rw [h0, root_zero, sharpInteger_zero]
      rfl
    rw [h2, map_zero, mul_zero] at h1
    exact absurd h1 (not_le.2 one_pos)
  have ht0 : ∀ i, t i ≠ 0 := by
    intro i h0
    have h1 := ht i
    rw [h0] at h1
    exact algebraMap_ne_zero (hτ0 i) h1.symm
  have hind : AlgebraicIndependent (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (transcendenceBasis τb) := by
    have h1 := (algebraicIndependent_of_derivation t d p hd ht0).map' (f := (lattice L τb).val) (lattice L τb).val.injective
    have h2 : (lattice L τb).val ∘ t = transcendenceBasis τb := funext fun i => ht i
    rwa [h2] at h1
  rw [finite_trdeg (extensionField k τb θ) (transcendenceBasis τb) (fun i => (le_sup_left : fiber k τb ≤ _) (subset_adjoin _ _ ⟨i, rfl⟩)) hind
      (fun a ha => (isSeparable_of_sup hsep a ha).isIntegral),
    finite_trdeg L (tauPow τb 0) B.mem B.indep (fun h hh => (B.alg h hh).isIntegral)]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
