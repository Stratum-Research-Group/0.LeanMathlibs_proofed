import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Foundations.PowerSeriesRing

noncomputable section

namespace LargeCharacteristic

open IsLocalRing
open scoped TensorProduct

namespace LocalInvariant

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem exists_surjective_eval₂Hom {σ : Type*} {φ : MvPowerSeries σ (ResidueField D) →+* D}
    (hφ : IsProjection D φ) :
    ∃ (m : ℕ) (x : Fin m → D), Function.Surjective (MvPolynomial.eval₂Hom φ x) := by
  let _ := φ.toAlgebra
  have : Module.Finite (MvPowerSeries σ (ResidueField D)) D := hφ.finite
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType (MvPowerSeries σ (ResidueField D)) D)
  refine ⟨n, fun i => f (MvPolynomial.X i), fun d => ?_⟩
  obtain ⟨P, rfl⟩ := hf d
  refine ⟨P, ?_⟩
  conv_rhs => rw [MvPolynomial.aeval_unique f, MvPolynomial.aeval_def]
  rfl

private theorem charSystem_charpoly_lifts {V D : Type*} [CommRing V] [IsDomain V]
    [IsIntegrallyClosed V] [CommRing D] [Algebra V D] [Module.Finite V D] (y : D) :
    ∃ P : Polynomial V, P.Monic ∧ P.map (algebraMap V (FractionRing V)) = genericCharpoly V D y := by
  classical
  let K := FractionRing V
  let M := K ⊗[V] D
  let T : Module.End K M := Algebra.lmul K M (1 ⊗ₜ y)
  have hT : genericCharpoly V D y = T.charpoly := rfl
  obtain ⟨P0, hP0m, hP0⟩ := Algebra.IsIntegral.isIntegral (R := V) y
  have h1 : Polynomial.aeval ((1 : K) ⊗ₜ[V] y) (P0.map (algebraMap V K)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have : (1 : K) ⊗ₜ[V] y = (Algebra.TensorProduct.includeRight : D →ₐ[V] M) y := rfl
    rw [this, Polynomial.aeval_algHom_apply, Polynomial.aeval_def, hP0, map_zero]
  have hTP : Polynomial.aeval T (P0.map (algebraMap V K)) = 0 := by
    show Polynomial.aeval (Algebra.lmul K M ((1 : K) ⊗ₜ[V] y)) _ = 0
    rw [Polynomial.aeval_algHom_apply, h1, map_zero]
  let L := AlgebraicClosure K
  let TL : Module.End L (L ⊗[K] M) := Module.End.baseChangeHom K L M T
  have hTL : Polynomial.aeval TL ((P0.map (algebraMap V K)).map (algebraMap K L)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    show Polynomial.aeval (Module.End.baseChangeHom K L M T) _ = 0
    rw [Polynomial.aeval_algHom_apply, hTP, map_zero]
  have hchar : TL.charpoly = T.charpoly.map (algebraMap K L) := LinearMap.charpoly_baseChange T L
  have hroot : ∀ μ : L, (T.charpoly.map (algebraMap K L)).IsRoot μ → IsIntegral V μ := by
    intro μ hμ
    rw [← hchar] at hμ
    have hev : TL.HasEigenvalue μ := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hμ
    obtain ⟨v, hvmem, hv0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hev)
    have hv : TL.HasEigenvector μ v := Module.End.hasEigenvector_iff.mpr ⟨hvmem, hv0⟩
    have h3 := Module.End.aeval_apply_of_hasEigenvector
      (p := (P0.map (algebraMap V K)).map (algebraMap K L)) hv
    rw [hTL, LinearMap.zero_apply] at h3
    have h4 : ((P0.map (algebraMap V K)).map (algebraMap K L)).eval μ = 0 := by
      by_contra hne
      have hvv : v = (((P0.map (algebraMap V K)).map (algebraMap K L)).eval μ)⁻¹ •
          ((((P0.map (algebraMap V K)).map (algebraMap K L)).eval μ) • v) := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [← h3, smul_zero] at hvv
      exact hv0 hvv
    refine ⟨P0, hP0m, ?_⟩
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.eval_map] at h4
    exact h4
  have hcoeff : ∀ i, ∃ v : V, algebraMap V K v = T.charpoly.coeff i := by
    intro i
    have hint : IsIntegral V ((T.charpoly.map (algebraMap K L)).coeff i) :=
      Polynomial.isIntegral_coeff_of_factors _ (by
        rw [(T.charpoly_monic.map (algebraMap K L)).leadingCoeff]
        exact isIntegral_one) (IsAlgClosed.splits _) (fun μ hμ => hroot μ hμ) i
    rw [Polynomial.coeff_map] at hint
    have hint' : IsIntegral V (T.charpoly.coeff i) :=
      (isIntegral_algebraMap_iff).mp hint
    exact IsIntegrallyClosed.isIntegral_iff.mp hint'
  have hlifts : T.charpoly ∈ Polynomial.lifts (algebraMap V K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    obtain ⟨v, hv⟩ := hcoeff i
    exact ⟨v, hv⟩
  obtain ⟨P, hPmap, -, hPm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlifts T.charpoly_monic
  exact ⟨P, hPm, by rw [hPmap, hT]⟩

theorem exists_isCharacteristicSystem {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ) {ι : Type*} (x : ι → D) :
    ∃ f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι, IsCharacteristicSystem D φ x f := by
  classical
  let V := MvPowerSeries σ (ResidueField D)
  let K := FractionRing V
  let _ := φ.toAlgebra
  have hfin : Module.Finite V D := hφ.finite
  have : IsIntegrallyClosed V := mvPowerSeries_isIntegrallyClosed (k := ResidueField D) σ
  have hχ : ∀ y : D, projectionCharpoly D φ y = genericCharpoly V D y := fun y => by
    unfold projectionCharpoly
    rw [dif_pos hfin]
  have hpos : 0 < genericRank V D := by
    unfold genericRank
    have hinj : Function.Injective (LinearMap.lTensor K (Algebra.linearMap V D)) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ hφ.injective
    have : Nontrivial (K ⊗[V] D) := by
      refine ⟨⟨(1 : K) ⊗ₜ[V] (1 : D), 0, fun h => ?_⟩⟩
      have h2 : LinearMap.lTensor K (Algebra.linearMap V D) ((1 : K) ⊗ₜ[V] (1 : V)) =
          LinearMap.lTensor K (Algebra.linearMap V D) 0 := by
        rw [map_zero, LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]
        exact h
      have h4 := congrArg (TensorProduct.rid V K) (hinj h2)
      simp at h4
    exact Module.finrank_pos
  choose P hPm hPχ using fun i => charSystem_charpoly_lifts (V := V) (D := D) (x i)
  refine ⟨⟨genericRank V D, P, hPm, fun i => ?_, hpos⟩, ⟨rfl, fun i => by rw [hχ]; exact hPχ i⟩⟩
  have h := congrArg Polynomial.natDegree (hPχ i)
  rwa [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective V K),
    genericCharpoly_natDegree] at h

theorem card_lt_of_isProjection (_hD : IsClassDD D) {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ) {N : ℕ}
    (hdim : ringKrullDim D < N) : Fintype.card σ < N := by
  let _ := φ.toAlgebra
  have : Module.Finite (MvPowerSeries σ (ResidueField D)) D := hφ.finite
  have h1 := ringKrullDim_eq_of_isIntegral (A := MvPowerSeries σ (ResidueField D)) (B := D)
    hφ.injective
  rw [ringKrullDim_mvPowerSeries] at h1
  rw [← h1] at hdim
  exact_mod_cast hdim

end LocalInvariant

end LargeCharacteristic

end
