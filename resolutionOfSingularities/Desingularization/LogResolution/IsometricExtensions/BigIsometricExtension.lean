import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.LogResolution.IsometricExtensions.ProjectiveTensorNormMultiplicative
import Desingularization.LogResolution.IsometricExtensions.RealHahnSeriesField
open scoped NNReal TensorProduct Cardinal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem tensorNormMultiplicative : TensorNormMultiplicative.{u} := by
  intro P E N _ _ _ _ _ _ i j hP hi hj
  letI : Algebra P E := i.toAlgebra
  letI : Algebra P N := j.toAlgebra
  have hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖ := hi
  have hN : ∀ c : P, ‖algebraMap P N c‖ = ‖c‖ := hj
  haveI := hP.ac
  obtain ⟨H, nH, uH, ψ, hψ, hcard⟩ := exists_normedField_isometric_ringHom_tensorProduct hE hN hP.sph hP.onto
  refine ⟨H, nH, uH, ψ.comp Algebra.TensorProduct.includeLeftRingHom,
    ψ.comp (Algebra.TensorProduct.includeRight (R := P) (A := E) (B := N)).toRingHom,
    fun x => ?_, fun n => ?_, fun c => ?_, hcard, fun r x hx c s => ?_⟩
  · show ‖ψ (x ⊗ₜ[P] 1)‖ = ‖x‖
    rw [hψ, projectiveTensorNorm_tmul hE hN hP.sph hP.onto, norm_one, mul_one]
  · show ‖ψ (1 ⊗ₜ[P] n)‖ = ‖n‖
    rw [hψ, projectiveTensorNorm_tmul hE hN hP.sph hP.onto, norm_one, one_mul]
  · show ψ (i c ⊗ₜ[P] 1) = ψ (1 ⊗ₜ[P] j c)
    congr 1
    rw [show i c = c • (1 : E) from Algebra.algebraMap_eq_smul_one c, TensorProduct.smul_tmul,
      show c • (1 : N) = j c from (Algebra.algebraMap_eq_smul_one c).symm]
  · have hx' : ∀ (c : Fin r → P) s, ‖c s‖ ≤ ‖∑ s', c s' • x s'‖ := fun c s => by
      rw [show (∑ s', c s' • x s') = ∑ s', i (c s') * x s' from
        Finset.sum_congr rfl fun _ _ => Algebra.smul_def _ _]
      exact hx c s
    have h := norm_coeff_le_projectiveTensorNorm_of_lower_bound hE hN hP.sph hP.onto x hx' c s
    rw [← hψ] at h
    convert h using 2
    rw [map_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    show ψ (1 ⊗ₜ[P] c s') * ψ (x s' ⊗ₜ[P] 1) = ψ (x s' ⊗ₜ[P] c s')
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem existsBigIsometricExtension_of_smallExtensionEmbeds {k : Type u} [Field k] (hU : SmallExtensionEmbeds.{u}) : ExistsBigIsometricExtension k := by
  classical
  intro E _ _ _ hE c
  let X := ULift.{u} ℕ ⊕ (E ⊕ Quotient.out c)
  let T := Set X
  let A := MvPolynomial T k
  let κ := AlgebraicClosure (FractionRing A)
  let f : A →ₐ[k] κ := (IsScalarTower.toAlgHom k (FractionRing A) κ).comp
    (IsScalarTower.toAlgHom k A (FractionRing A))
  have hf : Function.Injective f := (algebraMap (FractionRing A) κ).injective.comp
    (IsFractionRing.injective A (FractionRing A))
  have hx : AlgebraicIndependent k (f ∘ MvPolynomial.X) :=
    (MvPolynomial.algebraicIndependent_X T k).map' hf
  have hX0 : ℵ₀ ≤ #X := by
    have := Cardinal.mk_le_of_injective
      (Sum.inl_injective (α := ULift.{u} ℕ) (β := E ⊕ Quotient.out c))
    simpa using this
  have hXE : #E ≤ #X := Cardinal.mk_le_of_injective
    (Sum.inr_injective.comp Sum.inl_injective : Function.Injective
      (fun e : E => (Sum.inr (Sum.inl e) : X)))
  have hXc : c ≤ #X := by
    have := Cardinal.mk_le_of_injective (Sum.inr_injective.comp Sum.inr_injective :
      Function.Injective (fun e : Quotient.out c => (Sum.inr (Sum.inr e) : X)))
    rwa [Cardinal.mk_out] at this
  have hTX : #X < #T := by
    show #X < #(Set X)
    rw [Cardinal.mk_set]; exact Cardinal.cantor _
  have hκ : #T ≤ #κ := Cardinal.mk_le_of_injective hx.injective
  have hR : #κ ≤ #(Desingularization.NonarchimedeanAnalysis.NormResidueField (Desingularization.AbsorbingWords.RealHahnSeries κ)) := card_le_card_normResidueField κ
  have hbig : #X < #(Desingularization.NonarchimedeanAnalysis.NormResidueField (Desingularization.AbsorbingWords.RealHahnSeries κ)) := hTX.trans_le (hκ.trans hR)
  obtain ⟨hac, hsph, hon⟩ := realHahnSeries_isAlgClosed_sphericallyComplete κ
  have hmax : IsMaximalValuedField (Desingularization.AbsorbingWords.RealHahnSeries κ) := ⟨hac, hsph, hon⟩
  let v0 : AbsoluteValue k ℝ := AbsoluteValue.trivial
  let iM : WithAbs v0 →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
    (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ)).comp (WithAbs.equiv v0).toRingHom
  let jM : WithAbs v0 →+* E := (algebraMap k E).comp (WithAbs.equiv v0).toRingHom
  have hv0 : ∀ x : WithAbs v0, ‖x‖ = if WithAbs.equiv v0 x = 0 then 0 else 1 := fun x => by
    rw [WithAbs.norm_eq_apply_ofAbs]; rfl
  have hiM : IsIsometric iM := fun x => by
    rw [hv0]
    show ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) (WithAbs.equiv v0 x)‖ = _
    split_ifs with h
    · rw [h, map_zero, norm_zero]
    · exact norm_algebraMap_realHahnSeries h
  have hjM : IsIsometric jM := fun x => by
    rw [hv0]
    show ‖algebraMap k E (WithAbs.equiv v0 x)‖ = _
    split_ifs with h
    · rw [h, map_zero, norm_zero]
    · exact hE _ h
  obtain ⟨ι, hι, hιc⟩ := hU (Desingularization.AbsorbingWords.RealHahnSeries κ) hmax (WithAbs v0) E iM jM hiM hjM
    (hX0.trans_lt hbig) (hXE.trans_lt hbig)
  let iE : E →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ :=
    { ι with commutes' := fun a => hιc ((WithAbs.equiv v0).symm a) }
  refine ⟨Desingularization.AbsorbingWords.RealHahnSeries κ, inferInstance, inferInstance, inferInstance, iE,
    ⟨hac, hsph, hon, fun a ha => norm_algebraMap_realHahnSeries ha, exists_uncountable_norm_aeval_eq_one_of_algebraicIndependent _ hx (hX0.trans_lt hTX)⟩,
    hι, hXc.trans_lt hbig⟩

end Desingularization.LogResolution.FiberSystems
