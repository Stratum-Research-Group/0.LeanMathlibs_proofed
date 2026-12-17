import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.DenseApproximation
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.WoundPresentation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P)

noncomputable def multiplicity : P ⊗[k] K →ₐ[k] series n P :=
  Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k P (series n P)) T.Φ fun _ _ => Commute.all _ _

lemma seriesMap_tmul (c : P) (h : K) : multiplicity T (c ⊗ₜ h) = c • T.Φ h := by
  simp [multiplicity, Algebra.smul_def]

lemma isBounded_seriesMap (x : P ⊗[k] K) : IsBounded (multiplicity T x) := by
  induction x using TensorProduct.induction_on with
  | zero => simpa using hasBoundedCoeffs_zero
  | tmul c h => rw [seriesMap_tmul]; exact hasBoundedCoeffs_smul c (hasBoundedCoeffs_series T h)
  | add x y hx hy => rw [map_add]; exact hasBoundedCoeffs_add hx hy

noncomputable def valuation : P ⊗[k] K →+* G.E :=
  G.ψ.comp ((multiplicity T).toRingHom.codRestrict G.O fun x => (G.O_eq _).2 (isBounded_seriesMap T x))

lemma completedMap_apply (x : P ⊗[k] K) : valuation T G x = G.ψ ⟨multiplicity T x, (G.O_eq _).2 (isBounded_seriesMap T x)⟩ := rfl

lemma norm_completedMap (x : P ⊗[k] K) : ‖valuation T G x‖ = supNorm (multiplicity T x) := by rw [completedMap_apply, G.iso]

lemma exists_finite (x : P ⊗[k] K) : ∃ (r : ℕ) (c : Fin r → P) (h : Fin r → K),
    x = ∑ s, c s ⊗ₜ h s := by
  classical
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset x
  refine ⟨S.card, fun s => (S.equivFin.symm s).1.1, fun s => (S.equivFin.symm s).1.2, ?_⟩
  rw [← Finset.sum_coe_sort S]
  exact (Fintype.sum_equiv S.equivFin _ _ fun _ => by simp).trans rfl

noncomputable def generator (g : P ≃ₐ[k] P) : P ⊗[k] K ≃ₐ[k] P ⊗[k] K :=
  Algebra.TensorProduct.congr g AlgEquiv.refl

lemma tensorHom_tmul (g : P ≃ₐ[k] P) (c : P) (h : K) : generator g (c ⊗ₜ h) = g c ⊗ₜ h := rfl

lemma norm_completedMap_projection (g : P ≃ₐ[k] P) (hW : woundPresentation T.Φ g) (x : P ⊗[k] K) :
    ‖valuation T G (generator g x)‖ = ‖valuation T G x‖ := by
  obtain ⟨r, c, h, rfl⟩ := exists_finite x
  rw [norm_completedMap, norm_completedMap, map_sum, map_sum, map_sum]
  simp only [tensorHom_tmul, seriesMap_tmul]
  exact hW r c h

lemma tensorHom_mul (g g' : P ≃ₐ[k] P) (x : P ⊗[k] K) :
    generator (g * g') x = generator g (generator g' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c h => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

lemma tensorHom_one (x : P ⊗[k] K) : generator (1 : P ≃ₐ[k] P) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c h => rfl
  | add x y hx hy => simp only [map_add, hx, hy]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P)

lemma ker_projection (g : P ≃ₐ[k] P) (hW : woundPresentation T.Φ g) :
    RingHom.ker (valuation T G) = (RingHom.ker (valuation T G)).map ((generator (K := K) g).toRingEquiv : P ⊗[k] K →+* P ⊗[k] K) := by
  rw [Ideal.map_comap_of_equiv]
  ext x
  simp only [RingHom.mem_ker, Ideal.mem_comap]
  have := norm_completedMap_projection T G g hW ((generator (K := K) g).toRingEquiv.symm x)
  have e : generator g ((generator (K := K) g).toRingEquiv.symm x) = x :=
    (generator (K := K) g).toRingEquiv.apply_symm_apply x
  rw [e] at this
  constructor
  · intro h; rw [← norm_eq_zero, ← this, norm_eq_zero]; exact h
  · intro h
    change valuation T G ((generator (K := K) g).toRingEquiv.symm x) = 0 at h
    rw [← norm_eq_zero, this, norm_eq_zero]; exact h

noncomputable def translation (g : P ≃ₐ[k] P) (hW : woundPresentation T.Φ g) : (valuation T G).range ≃+* (valuation T G).range :=
  (RingHom.quotientKerEquivRange (valuation T G)).symm.trans
    ((Ideal.quotientEquiv _ _ (generator (K := K) g).toRingEquiv (ker_projection T G g hW)).trans
      (RingHom.quotientKerEquivRange (valuation T G)))

lemma twistMap_apply (g : P ≃ₐ[k] P) (hW : woundPresentation T.Φ g) (x : P ⊗[k] K) :
    translation T G g hW ⟨valuation T G x, x, rfl⟩ = ⟨valuation T G (generator g x), _, rfl⟩ := by
  have h1 : (RingHom.quotientKerEquivRange (valuation T G)).symm ⟨valuation T G x, x, rfl⟩ =
      Ideal.Quotient.mk _ x := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  simp only [translation, RingEquiv.trans_apply, h1, Ideal.quotientEquiv_mk]
  rfl

lemma norm_twistMap (g : P ≃ₐ[k] P) (hW : woundPresentation T.Φ g) (y : (valuation T G).range) :
    ‖((translation T G g hW y : (valuation T G).range) : G.E)‖ = ‖(y : G.E)‖ := by
  obtain ⟨_, x, rfl⟩ := y
  rw [twistMap_apply]
  exact norm_completedMap_projection T G g hW x

noncomputable def translationHom (Γ : Subgroup (P ≃ₐ[k] P)) (hΓ : ∀ g ∈ Γ, woundPresentation T.Φ g) :
    Γ →* ((valuation T G).range ≃+* (valuation T G).range) where
  toFun g := translation T G g.1 (hΓ g.1 g.2)
  map_one' := by
    ext ⟨_, x, rfl⟩
    simp only [OneMemClass.coe_one]
    rw [twistMap_apply]
    simp [tensorHom_one]
  map_mul' g g' := by
    ext ⟨_, x, rfl⟩
    have hm : ∀ (f f' : (valuation T G).range ≃+* (valuation T G).range) y, (f * f') y = f (f' y) :=
      fun _ _ _ => rfl
    rw [hm, twistMap_apply, twistMap_apply, twistMap_apply]
    simp only [Subgroup.coe_mul, tensorHom_mul]
end

section
variable {F : Type u} [Field F] (R : Subring F) (L : Subfield F) (hRL : ∀ x ∈ R, x ∈ L)

noncomputable def fractionAlgebra : Algebra R L := (R.subtype.codRestrict L fun r => hRL r.1 r.2).toAlgebra

lemma algebraMap_fractionRing_map (r : R) : ((@algebraMap R L _ _ (fractionAlgebra R L hRL) r : L) : F) = r := rfl

lemma isFractionRing_fraction (hfrac : ∀ z ∈ L, ∃ a ∈ R, ∃ b ∈ R, z = a / b) :
    @IsFractionRing R _ L _ (fractionAlgebra R L hRL) := by
  letI := fractionAlgebra R L hRL
  haveI : FaithfulSMul R L := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro x y hxy
    apply Subtype.ext
    have := congrArg (fun z : L => (z : F)) hxy
    simpa [algebraMap_fractionRing_map] using this
  refine IsFractionRing.of_field R L fun z => ?_
  obtain ⟨a, ha, b, hb, hz⟩ := hfrac z z.2
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext ?_⟩
  rw [Subfield.coe_div, algebraMap_fractionRing_map, algebraMap_fractionRing_map]
  exact hz

noncomputable def extensionHom (hfrac : ∀ z ∈ L, ∃ a ∈ R, ∃ b ∈ R, z = a / b) : (R ≃+* R) →* (L ≃+* L) :=
  @IsFractionRing.ringEquivOfRingEquivHom R L _ _ (fractionAlgebra R L hRL) (isFractionRing_fraction R L hRL hfrac)

lemma extendHom_algebraMap (hfrac : ∀ z ∈ L, ∃ a ∈ R, ∃ b ∈ R, z = a / b) (f : R ≃+* R) (r : R) :
    ((extensionHom R L hRL hfrac f ⟨r.1, hRL r.1 r.2⟩ : L) : F) = (f r : F) := by
  letI := fractionAlgebra R L hRL
  haveI := isFractionRing_fraction R L hRL hfrac
  have e : (⟨r.1, hRL r.1 r.2⟩ : L) = algebraMap R L r := rfl
  rw [e]
  change ((IsFractionRing.ringEquivOfRingEquiv f (algebraMap R L r) : L) : F) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

lemma extendHom_div (hfrac : ∀ z ∈ L, ∃ a ∈ R, ∃ b ∈ R, z = a / b) (f : R ≃+* R) (z : L)
    (a b : R) (hz : (z : F) = a / b) :
    ((extensionHom R L hRL hfrac f z : L) : F) = (f a : F) / (f b : F) := by
  have e : z = ⟨a.1, hRL a.1 a.2⟩ / ⟨b.1, hRL b.1 b.2⟩ := Subtype.ext (by rw [hz]; rfl)
  rw [e, map_div₀, Subfield.coe_div, extendHom_algebraMap, extendHom_algebraMap]
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion
