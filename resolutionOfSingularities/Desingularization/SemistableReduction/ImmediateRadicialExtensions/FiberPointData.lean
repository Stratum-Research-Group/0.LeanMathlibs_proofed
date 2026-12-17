import Desingularization.SemistableReduction.ImmediateRadicialExtensions.RootProductCoefficients
open scoped TensorProduct
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.OpenFiniteFibers

open Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower

section

theorem norm_map_eq_of_norm_map_algebraMap_eq {B K Ω : Type u} [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    [NormedField K] [NormedAlgebra B K] [FiniteDimensional B K] [NormedField Ω]
    (hB : ∃ c : B, c ≠ 0 ∧ ‖c‖ < 1) (f : K →+* Ω) (hf : ∀ b, ‖f (algebraMap B K b)‖ = ‖b‖)
    (a : K) : ‖f a‖ = ‖a‖ := by
  obtain ⟨c, hc0, hc1⟩ := hB
  letI : NontriviallyNormedField B :=
    { ‹NormedField B› with
      non_trivial := ⟨c⁻¹, by
        rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hc0)).2 hc1⟩ }
  have : Algebra.IsAlgebraic B K := Algebra.IsAlgebraic.of_finite B K
  have h1 := spectralNorm_unique_field_norm_ext (K := B) (L := K)
    (f := (NormedField.toAbsoluteValue Ω).comp f.injective) hf a
  have h2 := spectralNorm_unique_field_norm_ext (K := B) (L := K)
    (f := NormedField.toAbsoluteValue K) (fun b => norm_algebraMap' K b) a
  exact h1.trans h2.symm

end

section
variable {B K Ω : Type u} [Field B] [Field K] [Algebra B K] [Field Ω]

noncomputable def liftRoot (pb : PowerBasis B K) (β : B →+* Ω) (z : Ω)
    (hz : (minpoly B pb.gen).eval₂ β z = 0) : K →+* Ω :=
  letI := β.toAlgebra
  (pb.lift z (by rw [Polynomial.aeval_def]; exact hz)).toRingHom

theorem liftRoot_algebraMap (pb : PowerBasis B K) (β : B →+* Ω) (z : Ω)
    (hz : (minpoly B pb.gen).eval₂ β z = 0) (b : B) : liftRoot pb β z hz (algebraMap B K b) = β b := by
  letI := β.toAlgebra
  exact (pb.lift z (by rw [Polynomial.aeval_def]; exact hz)).commutes b

theorem liftRoot_gen (pb : PowerBasis B K) (β : B →+* Ω) (z : Ω)
    (hz : (minpoly B pb.gen).eval₂ β z = 0) : liftRoot pb β z hz pb.gen = z := by
  letI := β.toAlgebra
  exact pb.lift_gen z _

end

section
variable {C B K N' : Type u} [NormedField C] [NormedField B] [NormedField K] [NormedField N']
  [IsUltrametricDist B] [IsUltrametricDist K] [IsUltrametricDist N'] [NormedAlgebra C B]
  [NormedAlgebra C K] [NormedAlgebra B K] [IsScalarTower C B K] [NormedAlgebra C N']

structure IsFiberPointData (pb : PowerBasis B K) (x : B ⊗[C] N' → ℝ) {Ω : Type u} [NormedField Ω]
    (ψ : B ⊗[C] N' →+* Ω) (ρ : Fin pb.dim → Ω) (φ : Fin pb.dim → (K ⊗[C] N' →+* Ω)) : Prop where
  hψ : ∀ r, ‖ψ r‖ = x r
  inj : Function.Injective ρ
  hι : ∀ j r, φ j (includeTensor C N' r) = ψ r
  gen : ∀ j, φ j (genTensor C N' pb) = ρ j
  iso : ∀ j a, ‖φ j (a ⊗ₜ 1)‖ = ‖a‖
  fac : (minpoly B pb.gen).map (ψ.comp Algebra.TensorProduct.includeLeftRingHom) =
    ∏ j, (X - Polynomial.C (ρ j))

theorem exists_isFiberPointData [CompleteSpace B] [FiniteDimensional B K] [Algebra.IsSeparable B K]
    (hB : ∃ c : B, c ≠ 0 ∧ ‖c‖ < 1) (pb : PowerBasis B K) {x : B ⊗[C] N' → ℝ}
    (hx : x ∈ tensorSpectrum C B N') :
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : CompleteSpace Ω)
      (_ : IsAlgClosed Ω) (ψ : B ⊗[C] N' →+* Ω) (ρ : Fin pb.dim → Ω)
      (φ : Fin pb.dim → (K ⊗[C] N' →+* Ω)), IsFiberPointData pb x ψ ρ φ := by
  classical
  have hx' := isMultiplicativeSeminorm_of_mem_tensorSpectrum hx
  letI : NormedField (FractionRing ((B ⊗[C] N') ⧸ kerIdeal x hx')) := instNormedFieldFractionRing hx'
  haveI : IsUltrametricDist (FractionRing ((B ⊗[C] N') ⧸ kerIdeal x hx')) := instIsUltrametricDistFractionRing hx'
  obtain ⟨Ω, _, _, _, _, f, hf⟩ := exists_ambient_algClosed_valuedField (FractionRing ((B ⊗[C] N') ⧸ kerIdeal x hx'))
  let ψ := f.comp (toFractionRingQuotient hx')
  have hψ : ∀ r, ‖ψ r‖ = x r := fun r => by simp [ψ, hf, norm_toFractionRingQuotient]
  let β := ψ.comp Algebra.TensorProduct.includeLeftRingHom
  have hβ : ∀ b, ‖β b‖ = ‖b‖ := by intro b; simp [β, hψ, apply_tmul_of_mem_tensorSpectrum hx]
  have hsep : ((minpoly B pb.gen).map β).Separable :=
    Polynomial.Separable.map (Algebra.IsSeparable.isSeparable B pb.gen)
  have hspl : ((minpoly B pb.gen).map β).Splits := IsAlgClosed.splits _
  have hcard : ((minpoly B pb.gen).map β).roots.toFinset.card = pb.dim := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), ← hspl.natDegree_eq_card_roots,
      natDegree_map, pb.natDegree_minpoly]
  let e := ((minpoly B pb.gen).map β).roots.toFinset.equivFin
  let ρ : Fin pb.dim → Ω := fun j => (e.symm (Fin.cast hcard.symm j) : Ω)
  have hρ : ∀ j, (minpoly B pb.gen).eval₂ β (ρ j) = 0 := by
    intro j
    have := (e.symm (Fin.cast hcard.symm j)).2
    rw [Multiset.mem_toFinset, mem_roots', IsRoot, eval_map] at this
    exact this.2
  have hcomp : ∀ j, (liftRoot pb β (ρ j) (hρ j)).comp (algebraMap C K) =
      (ψ.comp (Algebra.TensorProduct.includeRight : N' →ₐ[C] B ⊗[C] N').toRingHom).comp
        (algebraMap C N') := by
    intro j
    ext c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    rw [IsScalarTower.algebraMap_apply C B K, liftRoot_algebraMap]
    simp only [β, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    rw [algebraMap_tmul_one_eq_one_tmul_algebraMap]
  let φ : Fin pb.dim → (K ⊗[C] N' →+* Ω) := fun j => tensorLiftRingHom (liftRoot pb β (ρ j) (hρ j))
    (ψ.comp (Algebra.TensorProduct.includeRight : N' →ₐ[C] B ⊗[C] N').toRingHom) (hcomp j)
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, ψ, ρ, φ,
    ⟨hψ, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b hab
    have := e.symm.injective (Subtype.ext hab)
    simpa using this
  · intro j r
    have h : (φ j).comp (includeTensor C N' : B ⊗[C] N' →ₐ[C] K ⊗[C] N').toRingHom = ψ := by
      refine tensorProduct_ringHom_ext fun b m => ?_
      simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq,
        tensorLiftRingHom_tmul, liftRoot_algebraMap, Algebra.TensorProduct.includeRight_apply]
      simp only [β, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    exact RingHom.congr_fun h r
  · intro j
    simp [φ, tensorLiftRingHom_tmul, liftRoot_gen, ← Algebra.TensorProduct.one_def]
  · intro j a
    simp only [φ, tensorLiftRingHom_tmul, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, map_one, mul_one]
    exact norm_map_eq_of_norm_map_algebraMap_eq hB _ (fun b => by rw [liftRoot_algebraMap, hβ]) a
  · change (minpoly B pb.gen).map β = _
    rw [hspl.eq_prod_roots_of_monic ((minpoly.monic (Algebra.IsIntegral.isIntegral pb.gen)).map β)]
    rw [← (nodup_roots hsep).dedup, ← Multiset.toFinset_val, ← Finset.prod_eq_multiset_prod,
      ← Finset.prod_coe_sort]
    exact (Fintype.prod_equiv ((finCongr hcard.symm).trans e.symm) _ _ (fun j => rfl)).symm

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.OpenFiniteFibers
