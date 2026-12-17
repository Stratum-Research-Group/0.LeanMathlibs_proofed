import LargeCharacteristic.Descent.VertexReesMap
import LargeCharacteristic.Descent.VertexReesFinite
import LargeCharacteristic.Descent.VertexCompletionTensor
import LargeCharacteristic.Descent.VertexIntegral
import LargeCharacteristic.Descent.VertexReesRank
import LargeCharacteristic.LocalInvariant.Defs

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

section R

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {m e f : ℕ}
  (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (N : ℕ) (n : Fin e → ℕ)

theorem vertexRees_finite (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hφ : IsProjection (Completion O) φ) (htf : IsTorsionFreeVia (Completion O) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j))
    (hu : ∀ t, φ (MvPowerSeries.X (Sum.inr t)) = algebraMap O (Completion O) (u t))
    (hsurj : Function.Surjective
      (MvPolynomial.eval₂Hom φ fun i => algebraMap O (Completion O) (x i)))
    (F : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) (Fin m))
    (hchar : IsCharacteristicSystem (Completion O) φ (fun i => algebraMap O (Completion O) (x i)) F)
    (hadm : F.Admissible 0 (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)))
    (hN : 0 < N) (hn : ∀ j, 0 < n j) :
    letI := (vertexRToE x Y N n φ hY).toAlgebra
    Module.Finite (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
      (vertexAlgebraE x Y N n) :=
  vertexReesFinite_finite x Y N n φ hφ htf hY hsurj F hchar hadm hN

theorem vertexRees_adjoin_eq_top (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hφ : IsProjection (Completion O) φ) (htf : IsTorsionFreeVia (Completion O) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j))
    (hu : ∀ t, φ (MvPowerSeries.X (Sum.inr t)) = algebraMap O (Completion O) (u t))
    (hsurj : Function.Surjective
      (MvPolynomial.eval₂Hom φ fun i => algebraMap O (Completion O) (x i)))
    (F : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) (Fin m))
    (hchar : IsCharacteristicSystem (Completion O) φ (fun i => algebraMap O (Completion O) (x i)) F)
    (hadm : F.Admissible 0 (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)))
    (hN : 0 < N) (hn : ∀ j, 0 < n j) :
    letI := (vertexRToE x Y N n φ hY).toAlgebra
    Algebra.adjoin (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
      (Set.range (vertexX (fun i => algebraMap O (Completion O) (x i))
        (fun j => algebraMap O (Completion O) (Y j)) N n)) = ⊤ :=
  vertexReesFinite_adjoin_eq_top x Y N n φ hY hsurj

theorem vertexRees_rank_charpoly (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hφ : IsProjection (Completion O) φ) (htf : IsTorsionFreeVia (Completion O) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j))
    (hu : ∀ t, φ (MvPowerSeries.X (Sum.inr t)) = algebraMap O (Completion O) (u t))
    (hsurj : Function.Surjective
      (MvPolynomial.eval₂Hom φ fun i => algebraMap O (Completion O) (x i)))
    (F : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) (Fin m))
    (hchar : IsCharacteristicSystem (Completion O) φ (fun i => algebraMap O (Completion O) (x i)) F)
    (hadm : F.Admissible 0 (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)))
    (hN : 0 < N) (hn : ∀ j, 0 < n j) :
    letI := (vertexRToE x Y N n φ hY).toAlgebra
    letI := vertexRees_finite x Y u N n φ hφ htf hY hu hsurj F hchar hadm hN hn
    letI : IsDomain (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) :=
      NoZeroDivisors.to_isDomain _
    genericRank (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
        (vertexAlgebraE x Y N n) = F.deg ∧
      ∀ i, Polynomial.C (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
          (FractionRing (weightedReesRing (ResidueField (Completion O)) (Fin f) n))
            (weightedReesT (ResidueField (Completion O)) (Fin f) n) ^ (N * F.deg)) *
          genericCharpoly (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
            (vertexAlgebraE x Y N n) (vertexX _ _ N n i) =
        ((F.f i).map ((algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
          (FractionRing (weightedReesRing (ResidueField (Completion O)) (Fin f) n))).comp
            (algebraMap (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))
              (weightedReesRing (ResidueField (Completion O)) (Fin f) n)))).comp
          (Polynomial.C (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
            (FractionRing (weightedReesRing (ResidueField (Completion O)) (Fin f) n))
              (weightedReesT (ResidueField (Completion O)) (Fin f) n) ^ N) * Polynomial.X) := by
  exact vertexReesRank_rank_charpoly x Y N n φ hφ hY F hchar
    (vertexRees_finite x Y u N n φ hφ htf hY hu hsurj F hchar hadm hN hn)

theorem vertex_completion_tensor (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hφ : IsProjection (Completion O) φ) (htf : IsTorsionFreeVia (Completion O) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j))
    (hu : ∀ t, φ (MvPowerSeries.X (Sum.inr t)) = algebraMap O (Completion O) (u t))
    (hsurj : Function.Surjective
      (MvPolynomial.eval₂Hom φ fun i => algebraMap O (Completion O) (x i)))
    (F : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) (Fin m))
    (hchar : IsCharacteristicSystem (Completion O) φ (fun i => algebraMap O (Completion O) (x i)) F)
    (hadm : F.Admissible 0 (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)))
    (hN : 0 < N) (hn : ∀ j, 0 < n j)
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O)
    (o : Ideal (vertexAlgebra x Y N n)) [o.IsPrime] (ho : o = vertexIdealO x Y u N n)
    [IsNoetherianRing (vertexAlgebra x Y N n)] :
    letI := (vertexRToE x Y N n φ hY).toAlgebra
    ∃ Ψ : TensorProduct (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
        (AdicCompletion (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n)
          (weightedReesRing (ResidueField (Completion O)) (Fin f) n))
        (vertexAlgebraE x Y N n) ≃+* Completion (Localization.AtPrime o),
      ∀ z : vertexAlgebra x Y N n, Ψ (1 ⊗ₜ vertexToE x Y N n z) = vertexMap o z := by
  exact vertexCompletionTensor_of x Y u N n φ hY hm o ho
    (vertexRees_finite x Y u N n φ hφ htf hY hu hsurj F hchar hadm hN hn)
    (vertexRees_integral x Y u N n φ hφ htf hY hu F hchar hadm hN).1
    (vertexRees_integral x Y u N n φ hφ htf hY hu F hchar hadm hN).2

end R

end Descent

end LargeCharacteristic

end
