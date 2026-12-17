import Desingularization.SemistableReduction.WeightedGaussCompletion.TaylorEmbeddingNorm
import Desingularization.SemistableReduction.AdditivePolynomials.IntegralClassesAndOrbits
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries TensorProduct

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P)

noncomputable def tensorLiftTangent : P ⊗[k] K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P :=
  Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) T.Φ fun _ _ => Commute.all _ _

lemma tensorLiftTangent_tmul (c : P) (h : K) : tensorLiftTangent T (c ⊗ₜ h) = c • T.Φ h := by
  simp [tensorLiftTangent, Algebra.smul_def]

lemma isBdd_tensorLiftTangent (x : P ⊗[k] K) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (tensorLiftTangent T x) := by
  induction x using TensorProduct.induction_on with
  | zero => simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  | tmul c h =>
    rw [tensorLiftTangent_tmul]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul c (isBounded_tangent T h)
  | add x y hx hy =>
    rw [map_add]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hx hy

noncomputable def tensorToField : P ⊗[k] K →+* G.E :=
  G.ψ.comp ((tensorLiftTangent T).toRingHom.codRestrict G.O fun x => (G.O_eq _).2 (isBdd_tensorLiftTangent T x))

lemma tensorToField_apply (x : P ⊗[k] K) : tensorToField T G x = G.ψ ⟨tensorLiftTangent T x, (G.O_eq _).2 (isBdd_tensorLiftTangent T x)⟩ := rfl

lemma norm_tensorToField (x : P ⊗[k] K) : ‖tensorToField T G x‖ = Desingularization.NonarchimedeanAnalysis.supNorm (tensorLiftTangent T x) := by
  rw [tensorToField_apply, G.iso]

lemma exists_eq_sum_tmul (x : P ⊗[k] K) : ∃ (r : ℕ) (c : Fin r → P) (h : Fin r → K),
    x = ∑ s, c s ⊗ₜ h s := by
  classical
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset x
  refine ⟨S.card, fun s => (S.equivFin.symm s).1.1, fun s => (S.equivFin.symm s).1.2, ?_⟩
  rw [← Finset.sum_coe_sort S]
  exact (Fintype.sum_equiv S.equivFin _ _ fun _ => by simp).trans rfl

noncomputable def tensorCongrLeft (g : P ≃ₐ[k] P) : P ⊗[k] K ≃ₐ[k] P ⊗[k] K :=
  Algebra.TensorProduct.congr g AlgEquiv.refl

lemma tensorCongrLeft_tmul (g : P ≃ₐ[k] P) (c : P) (h : K) : tensorCongrLeft g (c ⊗ₜ h) = g c ⊗ₜ h := rfl

lemma norm_tensorToField_tensorCongrLeft (g : P ≃ₐ[k] P) (hW : PreservesSupNorm T.Φ g) (x : P ⊗[k] K) :
    ‖tensorToField T G (tensorCongrLeft g x)‖ = ‖tensorToField T G x‖ := by
  obtain ⟨r, c, h, rfl⟩ := exists_eq_sum_tmul x
  rw [norm_tensorToField, norm_tensorToField, map_sum, map_sum, map_sum]
  simp only [tensorCongrLeft_tmul, tensorLiftTangent_tmul]
  exact hW r c h

lemma tensorCongrLeft_mul (g g' : P ≃ₐ[k] P) (x : P ⊗[k] K) :
    tensorCongrLeft (g * g') x = tensorCongrLeft g (tensorCongrLeft g' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c h => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

lemma tensorCongrLeft_one (x : P ⊗[k] K) : tensorCongrLeft (1 : P ≃ₐ[k] P) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c h => rfl
  | add x y hx hy => simp only [map_add, hx, hy]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P)

lemma ker_tensorToField_eq_map_tensorCongrLeft (g : P ≃ₐ[k] P) (hW : PreservesSupNorm T.Φ g) :
    RingHom.ker (tensorToField T G) = (RingHom.ker (tensorToField T G)).map ((tensorCongrLeft (K := K) g).toRingEquiv : P ⊗[k] K →+* P ⊗[k] K) := by
  rw [Ideal.map_comap_of_equiv]
  ext x
  simp only [RingHom.mem_ker, Ideal.mem_comap]
  have key := norm_tensorToField_tensorCongrLeft T G g hW ((tensorCongrLeft (K := K) g).toRingEquiv.symm x)
  have e : tensorCongrLeft g ((tensorCongrLeft (K := K) g).toRingEquiv.symm x) = x :=
    (tensorCongrLeft (K := K) g).toRingEquiv.apply_symm_apply x
  rw [e] at key
  constructor
  · intro h
    rw [← norm_eq_zero, ← key, norm_eq_zero]
    exact h
  · intro h
    change tensorToField T G ((tensorCongrLeft (K := K) g).toRingEquiv.symm x) = 0 at h
    rw [← norm_eq_zero, key, norm_eq_zero]
    exact h

noncomputable def rangeAut (g : P ≃ₐ[k] P) (hW : PreservesSupNorm T.Φ g) : (tensorToField T G).range ≃+* (tensorToField T G).range :=
  (RingHom.quotientKerEquivRange (tensorToField T G)).symm.trans
    ((Ideal.quotientEquiv _ _ (tensorCongrLeft (K := K) g).toRingEquiv (ker_tensorToField_eq_map_tensorCongrLeft T G g hW)).trans
      (RingHom.quotientKerEquivRange (tensorToField T G)))

lemma rangeAut_apply (g : P ≃ₐ[k] P) (hW : PreservesSupNorm T.Φ g) (x : P ⊗[k] K) :
    rangeAut T G g hW ⟨tensorToField T G x, x, rfl⟩ = ⟨tensorToField T G (tensorCongrLeft g x), _, rfl⟩ := by
  have h1 : (RingHom.quotientKerEquivRange (tensorToField T G)).symm ⟨tensorToField T G x, x, rfl⟩ =
      Ideal.Quotient.mk _ x := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  simp only [rangeAut, RingEquiv.trans_apply, h1, Ideal.quotientEquiv_mk]
  rfl

lemma norm_rangeAut (g : P ≃ₐ[k] P) (hW : PreservesSupNorm T.Φ g) (y : (tensorToField T G).range) :
    ‖((rangeAut T G g hW y : (tensorToField T G).range) : G.E)‖ = ‖(y : G.E)‖ := by
  obtain ⟨_, x, rfl⟩ := y
  rw [rangeAut_apply]
  exact norm_tensorToField_tensorCongrLeft T G g hW x

noncomputable def rangeAutHom (Γ : Subgroup (P ≃ₐ[k] P)) (hΓ : ∀ g ∈ Γ, PreservesSupNorm T.Φ g) :
    Γ →* ((tensorToField T G).range ≃+* (tensorToField T G).range) where
  toFun g := rangeAut T G g.1 (hΓ g.1 g.2)
  map_one' := by
    ext ⟨_, x, rfl⟩
    simp only [OneMemClass.coe_one]
    rw [rangeAut_apply]
    simp [tensorCongrLeft_one]
  map_mul' g g' := by
    ext ⟨_, x, rfl⟩
    have hm : ∀ (f f' : (tensorToField T G).range ≃+* (tensorToField T G).range) y, (f * f') y = f (f' y) :=
      fun _ _ _ => rfl
    rw [hm, rangeAut_apply, rangeAut_apply, rangeAut_apply]
    simp only [Subgroup.coe_mul, tensorCongrLeft_mul]
end

section
variable {F : Type u} [Field F] (R : Subring F) (L : Subfield F) (hRL : ∀ x ∈ R, x ∈ L)

noncomputable def subringAlgebra : Algebra R L := (R.subtype.codRestrict L fun r => hRL r.1 r.2).toAlgebra

lemma coe_algebraMap_subringAlgebra (r : R) : ((@algebraMap R L _ _ (subringAlgebra R L hRL) r : L) : F) = r := rfl

lemma isFractionRing_subringAlgebra (hfrac : ∀ z ∈ L, ∃ a ∈ R, ∃ b ∈ R, z = a / b) :
    @IsFractionRing R _ L _ (subringAlgebra R L hRL) := by
  letI := subringAlgebra R L hRL
  haveI : FaithfulSMul R L := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro x y hxy
    apply Subtype.ext
    have hc := congrArg (fun z : L => (z : F)) hxy
    simpa [coe_algebraMap_subringAlgebra] using hc
  refine IsFractionRing.of_field R L fun z => ?_
  obtain ⟨a, ha, b, hb, hz⟩ := hfrac z z.2
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext ?_⟩
  rw [Subfield.coe_div, coe_algebraMap_subringAlgebra, coe_algebraMap_subringAlgebra]
  exact hz

noncomputable def fractionFieldAutHom (hfrac : ∀ z ∈ L, ∃ a ∈ R, ∃ b ∈ R, z = a / b) : (R ≃+* R) →* (L ≃+* L) :=
  @IsFractionRing.ringEquivOfRingEquivHom R L _ _ (subringAlgebra R L hRL) (isFractionRing_subringAlgebra R L hRL hfrac)

lemma fractionFieldAutHom_apply_coe (hfrac : ∀ z ∈ L, ∃ a ∈ R, ∃ b ∈ R, z = a / b) (f : R ≃+* R) (r : R) :
    ((fractionFieldAutHom R L hRL hfrac f ⟨r.1, hRL r.1 r.2⟩ : L) : F) = (f r : F) := by
  letI := subringAlgebra R L hRL
  haveI := isFractionRing_subringAlgebra R L hRL hfrac
  have e : (⟨r.1, hRL r.1 r.2⟩ : L) = algebraMap R L r := rfl
  rw [e]
  change ((IsFractionRing.ringEquivOfRingEquiv f (algebraMap R L r) : L) : F) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

lemma fractionFieldAutHom_apply_div (hfrac : ∀ z ∈ L, ∃ a ∈ R, ∃ b ∈ R, z = a / b) (f : R ≃+* R) (z : L)
    (a b : R) (hz : (z : F) = a / b) :
    ((fractionFieldAutHom R L hRL hfrac f z : L) : F) = (f a : F) / (f b : F) := by
  have e : z = ⟨a.1, hRL a.1 a.2⟩ / ⟨b.1, hRL b.1 b.2⟩ := Subtype.ext (by rw [hz]; rfl)
  rw [e, map_div₀, Subfield.coe_div, fractionFieldAutHom_apply_coe, fractionFieldAutHom_apply_coe]
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
