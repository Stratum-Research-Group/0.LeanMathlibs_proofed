import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.InitialFrames.ReductionSubalgebra
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma exists_integral_lift_of_norm_coeff_le_one {τ : Type*} (G : MvPolynomial τ P) (hG : ∀ I, ‖G.coeff I‖ ≤ 1) :
    ∃ G' : MvPolynomial τ (Desingularization.NilpotentDerivations.Reduction.unitBall P), MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype G' = G := by
  obtain ⟨G', -, h, -⟩ := exists_integral_mvPolynomial_and_reduction (⊤ : Subfield P) G fun I => ⟨trivial, hG I⟩
  exact ⟨G', h⟩

lemma reduction_coe_map_subtype (G' : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P)) :
    Desingularization.NilpotentDerivations.Reduction.reduction ((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype G' : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) =
      ((MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) G' : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) :
        MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
  have e : ((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype G' : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) =
      MvPowerSeries.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (G' : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P)) := by
    ext I; simp [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  rw [e, Desingularization.NilpotentDerivations.Reduction.reduction_map_subtype]
  ext I; simp [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]

lemma reduction_zero : Desingularization.NilpotentDerivations.Reduction.reduction (0 : MvPowerSeries (Fin m) P) = 0 :=
  (Desingularization.NilpotentDerivations.Reduction.reduction_eq_zero_iff (fun I => by simp)).2 fun I => by simp

lemma reduction_sum_of_integral {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P) (hf : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (f i)) :
    Desingularization.NilpotentDerivations.Reduction.reduction (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.NilpotentDerivations.Reduction.reduction (f i) ∧ Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using reduction_zero, fun I => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨by rw [Desingularization.NilpotentDerivations.Reduction.reduction_add (hf a) ih.2, ih.1], Desingularization.NilpotentDerivations.Reduction.hasIntegralCoeffs_add (hf a) ih.2⟩

lemma reduction_eval₂_integral {τ : Type*} (c' : MvPolynomial τ (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (f : τ → MvPowerSeries (Fin m) P)
    (hf : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (f i)) (F : τ → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hF : ∀ i, (F i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (f i)) :
    Desingularization.NilpotentDerivations.Reduction.reduction (MvPolynomial.eval₂ ((C : P →+* MvPowerSeries (Fin m) P).comp (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype) f c') =
      ((MvPolynomial.aeval F (MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) c') :
        MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
  rw [reduction_eval₂ c' f hf]
  simp_rw [← hF]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.eval₂_comp_left]
  congr 1
  refine RingHom.ext fun c => ?_
  simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.algebraMap_eq, MvPolynomial.coe_C]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : HullSetting p η n n' j m} {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}

def flagBasis (η : K →ₐ[k] P) (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P) (a : Fin M) : P :=
  ∑ l, A a l * η (h l)

lemma flagBasis_mem_ambientField (hOrthonormalFlag : IsOrthonormalFlag T.toTangentSetting h A) (a : Fin M) : flagBasis η h A a ∈ T.KK :=
  Subfield.sum_mem _ fun l _ => Subfield.mul_mem _ (T.le₂ (hOrthonormalFlag.mem a l)) (T.L_le (h l))

def flagBasisAmbient (hOrthonormalFlag : IsOrthonormalFlag T.toTangentSetting h A) (a : Fin M) : T.KK := ⟨flagBasis η h A a, flagBasis_mem_ambientField hOrthonormalFlag a⟩

lemma flagBasis_mem_generatedSubring (hOrthonormalFlag : IsOrthonormalFlag T.toTangentSetting h A) (a : Fin M) : flagBasis η h A a ∈ generatedSubring T.toTangentSetting :=
  Subring.sum_mem _ fun l _ => Subring.mul_mem _ (mem_generatedSubring_of_mem_coeffField (hOrthonormalFlag.mem a l)) (map_mem_generatedSubring (h l))

lemma flagBasis_mem_adjoinClosure (hOrthonormalFlag : IsOrthonormalFlag T.toTangentSetting h A) (a : Fin M) : flagBasis η h A a ∈ T.toTangentSetting.adjoinClosure :=
  mem_adjoinClosure_of_mem_generatedSubring (flagBasis_mem_generatedSubring hOrthonormalFlag a)

lemma norm_flagBasis_le_one (hOrthonormalFlag : IsOrthonormalFlag T.toTangentSetting h A) (a : Fin M) : ‖flagBasis η h A a‖ ≤ 1 := hOrthonormalFlag.le a

variable (hR : RestrictionProperties T) (hOrthonormalFlag : IsOrthonormalFlag T.toTangentSetting h A)
include hR hOrthonormalFlag

lemma restriction_flagBasisAmbient (a : Fin M) : T.restriction (flagBasisAmbient hOrthonormalFlag a) = T.restrictCoord h A a := by
  rw [← restrictionRingHom_apply hR]
  have : flagBasisAmbient hOrthonormalFlag a = ∑ l, (⟨A a l, T.le₂ (hOrthonormalFlag.mem a l)⟩ : T.KK) * ⟨η (h l), T.L_le (h l)⟩ := by
    apply Subtype.ext; simp [flagBasisAmbient, flagBasis]
  rw [this, map_sum, HullSetting.restrictCoord]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, restrictionRingHom_apply hR, restrictionRingHom_apply hR, hR.cst _ (hOrthonormalFlag.mem a l), restriction_map_eq_hull_expansion hR, smul_eq_C_mul]

noncomputable def flagBasisReduction (a : Fin M) : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P) :=
  Classical.choose (exists_mvPolynomial_eq_reduction_restriction hR (flagBasis_mem_adjoinClosure hOrthonormalFlag a) (norm_flagBasis_le_one hOrthonormalFlag a) (x := flagBasisAmbient hOrthonormalFlag a))

lemma flagBasisReduction_eq_reduction (a : Fin M) :
    (flagBasisReduction hR hOrthonormalFlag a : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction (flagBasisAmbient hOrthonormalFlag a)) :=
  Classical.choose_spec (exists_mvPolynomial_eq_reduction_restriction hR (flagBasis_mem_adjoinClosure hOrthonormalFlag a) (norm_flagBasis_le_one hOrthonormalFlag a) (x := flagBasisAmbient hOrthonormalFlag a))

lemma flagBasisReduction_mem_reductionSubalgebra (a : Fin M) : flagBasisReduction hR hOrthonormalFlag a ∈ reductionSubalgebra hR :=
  ⟨flagBasisAmbient hOrthonormalFlag a, flagBasis_mem_adjoinClosure hOrthonormalFlag a, norm_flagBasis_le_one hOrthonormalFlag a, flagBasisReduction_eq_reduction hR hOrthonormalFlag a⟩

lemma finite_adjoin_flagBasisReduction (hReductionFinite : T.ReductionFinite h A) :
    Module.Finite (Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range (flagBasisReduction hR hOrthonormalFlag)))
      (MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
  classical
  obtain ⟨s, b, hb1, hb⟩ := hReductionFinite
  choose b' hb' using fun i => exists_integral_lift_of_norm_coeff_le_one (b i) (hb1 i)
  let bb : Fin s → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P) := fun i => MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (b' i)
  have hxr : ∀ a, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (T.restrictCoord h A a) := fun a => by rw [← restriction_flagBasisAmbient hR hOrthonormalFlag]; exact isIntegralSeries_restriction hR (norm_flagBasis_le_one hOrthonormalFlag a)
  refine ⟨⟨Finset.univ.image bb, eq_top_iff.2 fun Gb _ => ?_⟩⟩
  obtain ⟨G', rfl⟩ := MvPolynomial.map_surjective _ IsLocalRing.residue_surjective Gb
  obtain ⟨c, hc1, hlt⟩ := hb (MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype G') fun I => by
    rw [MvPolynomial.coeff_map]; exact Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _
  choose c' hc' using fun i => exists_integral_lift_of_norm_coeff_le_one (c i) (hc1 i)
  have e1 : ∀ i, MvPolynomial.aeval (T.restrictCoord h A) (c i) = MvPolynomial.eval₂
      ((C : P →+* MvPowerSeries (Fin m) P).comp (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype) (T.restrictCoord h A) (c' i) := by
    intro i
    rw [← hc' i, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
  have hbi : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs ((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (b' i) : MvPolynomial (Fin m) P) :
      MvPowerSeries (Fin m) P) := fun i I => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]; exact Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _
  have hterm : ∀ i, Desingularization.NilpotentDerivations.Reduction.reduction (MvPolynomial.aeval (T.restrictCoord h A) (c i) * ((b i : MvPolynomial (Fin m) P) :
      MvPowerSeries (Fin m) P)) = ((MvPolynomial.aeval (flagBasisReduction hR hOrthonormalFlag) (MvPolynomial.map
        (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (c' i)) * bb i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) :
          MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
    intro i
    have hF : ∀ a, ((flagBasisReduction hR hOrthonormalFlag a : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) =
        Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictCoord h A a) := fun a => by rw [flagBasisReduction_eq_reduction, restriction_flagBasisAmbient hR hOrthonormalFlag]
    rw [e1 i, ← hb' i, Desingularization.NilpotentDerivations.Reduction.reduction_mul (isIntegralSeries_eval₂ _ _ hxr) (hbi i), reduction_eval₂_integral (c' i) _ hxr _ hF,
      reduction_coe_map_subtype, MvPolynomial.coe_mul]
  have hint : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (MvPolynomial.aeval (T.restrictCoord h A) (c i) * ((b i : MvPolynomial (Fin m) P) :
      MvPowerSeries (Fin m) P)) := by
    intro i
    rw [e1 i, ← hb' i]; exact Desingularization.NilpotentDerivations.Reduction.hasIntegralCoeffs_mul (isIntegralSeries_eval₂ _ _ hxr) (hbi i)
  have hG : Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs ((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype G' : MvPolynomial (Fin m) P) :
      MvPowerSeries (Fin m) P) := fun I => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]; exact Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _
  obtain ⟨hs1, hs2⟩ := reduction_sum_of_integral Finset.univ _ hint
  have hdiff := Desingularization.NilpotentDerivations.Reduction.hasIntegralCoeffs_sub hG hs2
  have h0 := (Desingularization.NilpotentDerivations.Reduction.reduction_eq_zero_iff hdiff).2 fun I =>
    lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ⟨1, hdiff⟩ I) hlt
  rw [Desingularization.NilpotentDerivations.Reduction.reduction_sub hG hs2, sub_eq_zero, reduction_coe_map_subtype, hs1] at h0
  simp_rw [hterm] at h0
  have h0' : ((MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) G' : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) :
      MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = ((∑ i, MvPolynomial.aeval (flagBasisReduction hR hOrthonormalFlag)
        (MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (c' i)) * bb i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) :
          MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
    rw [h0]; exact (map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin m) (R := Desingularization.NilpotentDerivations.Reduction.residueField P)) _ _).symm
  have h1 := MvPolynomial.coe_inj.1 h0'
  rw [h1]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hmem : MvPolynomial.aeval (flagBasisReduction hR hOrthonormalFlag) (MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (c' i)) ∈
      Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range (flagBasisReduction hR hOrthonormalFlag)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
  have : MvPolynomial.aeval (flagBasisReduction hR hOrthonormalFlag) (MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (c' i)) * bb i =
      (⟨_, hmem⟩ : Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range (flagBasisReduction hR hOrthonormalFlag))) • bb i := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : HullSetting p η n n' j m}

lemma exists_mem_coeffField_norm_eq : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ T.K', ‖x‖ = r := fun r hr => by
  obtain ⟨x, hx, hxr⟩ := T.P₀_onto r hr
  exact ⟨x, T.le₁ hx, hxr⟩

lemma algebraicIndependent_of_isGaussVariables {r : ℕ} {z : Fin r → P} (hG : IsGaussVariables T.K' z) : AlgebraicIndependent T.K' z := by
  rw [algebraicIndependent_iff]
  intro Q hQ
  ext I
  have h := hG.2 (MvPolynomial.map T.K'.subtype Q) (fun J => by
    rw [MvPolynomial.coeff_map]; exact (Q.coeff J).2) I
  have h2 : MvPolynomial.eval₂ T.K'.subtype z Q = 0 := hQ
  rw [MvPolynomial.eval_map, h2, norm_zero, MvPolynomial.coeff_map] at h
  have : ((Q.coeff I : T.K') : P) = 0 := norm_le_zero_iff.1 h
  rw [MvPolynomial.coeff_zero_apply]; exact_mod_cast this

lemma eval_mem_generatedSubring_of_coeff_mem {T : TangentSetting p η n n' j} {r : ℕ} (W : MvPolynomial (Fin r) P) (hW : ∀ I, W.coeff I ∈ T.K')
    (xs : Fin r → P) (hxs : ∀ a, xs a ∈ generatedSubring T) : MvPolynomial.eval xs W ∈ generatedSubring T := by
  rw [MvPolynomial.eval_eq']
  exact Subring.sum_mem _ fun I _ => Subring.mul_mem _ (mem_generatedSubring_of_mem_coeffField (hW I))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hxs i) _)

variable (hR : RestrictionProperties T)
include hR

lemma isGaussVariables_of_algebraicIndependent_reduction {r : ℕ} (xs : Fin r → T.KK) (hxs : ∀ a, ‖(xs a : P)‖ ≤ 1)
    (F : Fin r → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hF : ∀ a, (F a : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction (xs a)))
    (hind : AlgebraicIndependent (residueSubfield T.K') F) : IsGaussVariables T.K' (fun a => (xs a : P)) := by
  refine ⟨hxs, fun G hG I => ?_⟩
  have hind' : AlgebraicIndependent (residueSubfield T.K') (fun a => Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction (xs a))) := by
    have := hind.map' (f := ((MvPolynomial.coeToMvPowerSeries.algHom (Desingularization.NilpotentDerivations.Reduction.residueField P)).restrictScalars
      (residueSubfield T.K') : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P) →ₐ[residueSubfield T.K'] MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)))
      (MvPolynomial.coe_injective _ _)
    convert this using 1
    funext a; rw [← hF a]; rfl
  have h := norm_coeff_le_supNorm_eval₂_of_indep_reduction T.K' exists_mem_coeffField_norm_eq (fun a => T.restriction (xs a)) (fun a => isIntegralSeries_restriction hR (hxs a)) hind' G hG I
  rw [← restriction_evalAmbient hR G hG xs, supNorm_restriction_eq_norm hR, coe_evalAmbient] at h
  exact h

end

end Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
