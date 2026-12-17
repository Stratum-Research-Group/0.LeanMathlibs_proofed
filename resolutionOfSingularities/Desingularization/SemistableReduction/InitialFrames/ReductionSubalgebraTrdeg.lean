import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.InitialFrames.FlagBasis
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction Desingularization.SemistableReduction.AffinoidFrames.TateClosure

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : HullSetting p η n n' j m} {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
variable (hR : RestrictionProperties T) (hOrthonormalFlag : IsOrthonormalFlag T.toTangentSetting h A)
include hR hOrthonormalFlag

lemma exists_evalAmbient_lift_of_mem_adjoin_flagBasisReduction {r : ℕ} (wb : Fin r → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hwb : ∀ i, wb i ∈ Algebra.adjoin (residueSubfield T.K') (Set.range (flagBasisReduction hR hOrthonormalFlag))) :
    ∃ (W : Fin r → MvPolynomial (Fin M) P) (hW : ∀ i I, (W i).coeff I ∈ T.K' ∧ ‖(W i).coeff I‖ ≤ 1),
      ∀ i, Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction (evalAmbient (W i) (fun I => (hW i I).1) (flagBasisAmbient hOrthonormalFlag))) =
        (wb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
  have hQ : ∀ i, ∃ Q : MvPolynomial (Fin M) (residueSubfield T.K'), MvPolynomial.aeval (flagBasisReduction hR hOrthonormalFlag) Q = wb i := by
    intro i
    have := hwb i
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose Q hQ using hQ
  choose Q' hQ'K hQ'r using fun i => exists_mvPolynomial_lift_residueSubfield T.K' (Q i)
  refine ⟨fun i => MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (Q' i), fun i I => ⟨?_, ?_⟩, fun i => ?_⟩
  · rw [MvPolynomial.coeff_map]; exact hQ'K i I
  · rw [MvPolynomial.coeff_map]; exact Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _
  · rw [reduction_restriction_evalAmbient hR (flagBasisAmbient hOrthonormalFlag) (norm_flagBasis_le_one hOrthonormalFlag) (flagBasisReduction hR hOrthonormalFlag) (flagBasisReduction_eq_reduction hR hOrthonormalFlag) _
      (fun I => ⟨by rw [MvPolynomial.coeff_map]; exact hQ'K i I,
        by rw [MvPolynomial.coeff_map]; exact Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _⟩) (Q' i) (Q i) rfl (hQ'r i), hQ i]

lemma norm_evalAmbient_flagBasisAmbient_le_one (W : MvPolynomial (Fin M) P) (hW : ∀ I, W.coeff I ∈ T.K' ∧ ‖W.coeff I‖ ≤ 1) :
    ‖(evalAmbient W (fun I => (hW I).1) (flagBasisAmbient hOrthonormalFlag) : P)‖ ≤ 1 := by
  rw [coe_evalAmbient]
  exact norm_eval_le_of_norm_coeff_le (fun a => norm_flagBasis_le_one hOrthonormalFlag a) W zero_le_one fun I => (hW I).2

omit hR in
lemma evalAmbient_flagBasisAmbient_mem_generatedSubring (W : MvPolynomial (Fin M) P) (hW : ∀ I, W.coeff I ∈ T.K') :
    (evalAmbient W hW (flagBasisAmbient hOrthonormalFlag) : P) ∈ generatedSubring T.toTangentSetting := by
  rw [coe_evalAmbient]
  exact eval_mem_generatedSubring_of_coeff_mem W hW _ fun a => flagBasis_mem_generatedSubring hOrthonormalFlag a

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : HullSetting p η n n' j m} {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
variable (hR : RestrictionProperties T) (hOrthonormalFlag : IsOrthonormalFlag T.toTangentSetting h A)
include hR

lemma exists_lift_generatedSubring_of_mem_reductionSubalgebra (G : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) (hG : G ∈ reductionSubalgebra hR) :
    ∃ z : T.KK, (z : P) ∈ generatedSubring T.toTangentSetting ∧ ‖(z : P)‖ ≤ 1 ∧
      Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction z) = (G : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
  obtain ⟨y, hyA, hy1, hyr⟩ := hG
  obtain ⟨z, hzS, hz⟩ := exists_mem_generatedSubring_norm_sub_lt hyA one_pos
  have hzK : z ∈ T.KK := hR.sub z (mem_adjoinClosure_of_mem_generatedSubring hzS)
  have hz1 : ‖z‖ ≤ 1 := by
    have e : z = (y : P) + (z - y) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy1 ?_)
    rw [norm_sub_rev]; exact hz.le
  refine ⟨⟨z, hzK⟩, hzS, hz1, ?_⟩
  rw [hyr]
  exact reduction_restriction_eq_of_norm_sub_lt_one hR hz1 hy1 (by rw [norm_sub_rev]; exact hz)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : HullSetting p η n n' j m} {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
variable (hR : RestrictionProperties T) (hOrthonormalFlag : IsOrthonormalFlag T.toTangentSetting h A)
include hR hOrthonormalFlag

lemma exists_bound_not_linearIndependent_reductionSubalgebra [Algebra.EssFiniteType k K] (wb : Fin m → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hwb : ∀ i, wb i ∈ Algebra.adjoin (residueSubfield T.K') (Set.range (flagBasisReduction hR hOrthonormalFlag)))
    (hind : AlgebraicIndependent (residueSubfield T.K') wb) :
    ∃ D : ℕ, ∀ f : Fin (D + 1) → reductionSubalgebra hR,
      ¬ LinearIndependent (Algebra.adjoin (residueSubfield T.K') (Set.range wb))
        fun i => (f i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
  classical
  obtain ⟨W, hW, hWr⟩ := exists_evalAmbient_lift_of_mem_adjoin_flagBasisReduction hR hOrthonormalFlag wb hwb
  set wK : Fin m → T.KK := fun i => evalAmbient (W i) (fun I => (hW i I).1) (flagBasisAmbient hOrthonormalFlag) with hwK
  have hw1 : ∀ i, ‖(wK i : P)‖ ≤ 1 := fun i => norm_evalAmbient_flagBasisAmbient_le_one hR hOrthonormalFlag (W i) (hW i)
  have hG : IsGaussVariables T.K' (fun i => (wK i : P)) :=
    isGaussVariables_of_algebraicIndependent_reduction hR wK hw1 wb (fun i => (hWr i).symm) hind
  set w : Fin m → P := fun i => (wK i : P) with hw
  have hwFF : ∀ i, w i ∈ compositum η T.K' := fun i => mem_compositum_of_mem_generatedSubring _ _ (evalAmbient_flagBasisAmbient_mem_generatedSubring hOrthonormalFlag (W i) _)
  obtain ⟨y, -, hy⟩ := T.ysep
  obtain ⟨D, θ, hθ⟩ := exists_finite_span_compositum T.B₀ T.B₀_le y hy w hwFF (algebraicIndependent_of_isGaussVariables hG)
  refine ⟨D, fun f hli => ?_⟩
  choose z hzS hz1 hzr using fun i => exists_lift_generatedSubring_of_mem_reductionSubalgebra hR (f i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) (f i).2
  have hdep := not_linearIndependent_of_mem_span (adjoinSubfield T.K' w) θ (fun i => (z i : P))
    (fun i => hθ _ (mem_compositum_of_mem_generatedSubring _ _ (hzS i)))
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hg, i0, hi0⟩ := hdep
  have hq : ∀ i, ∃ a ∈ polynomialValues T.K' w, ∃ b ∈ polynomialValues T.K' w, b ≠ 0 ∧ (g i : P) = a / b := by
    intro i
    by_cases hgi : (g i : P) = 0
    · exact ⟨0, (polynomialValues _ _).zero_mem, 1, (polynomialValues _ _).one_mem, one_ne_zero, by rw [hgi, zero_div]⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := exists_div_eq_of_mem_adjoinSubfield (g i).2
      have hb0 : b ≠ 0 := by rintro rfl; rw [div_zero] at hab; exact hgi hab.symm
      exact ⟨a, ha, b, hb, hb0, hab.symm⟩
  choose a ha b hb hb0 hab using hq
  set B := ∏ i, b i with hBdef
  have hB0 : B ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hb0 i
  have hc : ∀ i, (g i : P) * B ∈ polynomialValues T.K' w := by
    intro i
    rw [hab i, hBdef, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have : a i / b i * (b i * ∏ j ∈ Finset.univ.erase i, b j) = a i * ∏ j ∈ Finset.univ.erase i, b j := by
      field_simp [hb0 i]
    rw [this]
    exact (polynomialValues _ _).mul_mem (ha i) (Subring.prod_mem _ fun j _ => hb j)
  choose Aw hAw using fun i => mem_polynomialValues_iff.1 (hc i)
  have hsum0 : ∑ i, MvPolynomial.eval₂ T.K'.subtype w (Aw i) * (z i : P) = 0 := by
    simp_rw [hAw]
    have : ∑ i, (g i : P) * B * (z i : P) = B * ∑ i, g i • (z i : P) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Subfield.smul_def]; ring
    rw [this, hg, mul_zero]
  have hAi0 : Aw i0 ≠ 0 := by
    intro h0
    have := hAw i0
    rw [h0, MvPolynomial.eval₂_zero] at this
    have hg0 : (g i0 : P) ≠ 0 := fun h' => hi0 (Subtype.ext h')
    exact mul_ne_zero hg0 hB0 this.symm
  obtain ⟨I0, hI0⟩ : ∃ I0, (Aw i0).coeff I0 ≠ 0 := by
    by_contra hc0; push Not at hc0; exact hAi0 (MvPolynomial.ext _ _ hc0)
  obtain ⟨q1, hq1, hmax⟩ := Finset.exists_max_image (Finset.univ.sigma fun i => (Aw i).support)
    (fun q => ‖(((Aw q.1).coeff q.2 : T.K') : P)‖)
    ⟨⟨i0, I0⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, MvPolynomial.mem_support_iff.2 hI0⟩⟩
  set μ := ‖(((Aw q1.1).coeff q1.2 : T.K') : P)‖ with hμ
  have hμ0 : 0 < μ := by
    rw [hμ, norm_pos_iff]
    have := (MvPolynomial.mem_support_iff.1 (Finset.mem_sigma.1 hq1).2)
    exact fun h' => this (Subtype.ext h')
  obtain ⟨l, hlK, hl⟩ := exists_mem_coeffField_norm_eq (T := T) μ⁻¹ (by positivity)
  set A' : Fin (D + 1) → MvPolynomial (Fin m) P := fun i =>
    MvPolynomial.C l * MvPolynomial.map T.K'.subtype (Aw i) with hA'def
  have hA'c : ∀ i I, (A' i).coeff I = l * (((Aw i).coeff I : T.K') : P) := fun i I => by
    rw [hA'def, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]; rfl
  have hA' : ∀ i I, (A' i).coeff I ∈ T.K' ∧ ‖(A' i).coeff I‖ ≤ 1 := by
    intro i I
    rw [hA'c]
    refine ⟨T.K'.mul_mem hlK ((Aw i).coeff I).2, ?_⟩
    rw [norm_mul, hl]
    by_cases hI : I ∈ (Aw i).support
    · rw [inv_mul_le_iff₀ hμ0, mul_one]
      exact hmax ⟨i, I⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, hI⟩)
    · rw [MvPolynomial.notMem_support_iff.1 hI]; simp
  have hA'1 : ‖(A' q1.1).coeff q1.2‖ = 1 := by
    rw [hA'c, norm_mul, hl, ← hμ, inv_mul_cancel₀ hμ0.ne']
  choose A'' A₀ hA''m hA''r using fun i => exists_integral_mvPolynomial_and_reduction T.K' (A' i) (hA' i)
  have hevA : ∀ i, MvPolynomial.eval w (A' i) = l * MvPolynomial.eval₂ T.K'.subtype w (Aw i) := by
    intro i; rw [hA'def, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_map]
  set E' : Fin (D + 1) → T.KK := fun i => evalAmbient (A' i) (fun I => (hA' i I).1) wK with hE'def
  have hE'c : ∀ i, (E' i : P) = MvPolynomial.eval w (A' i) := fun i => coe_evalAmbient _ _ _
  have hE1 : ∀ i, ‖(E' i : P)‖ ≤ 1 := fun i => by
    rw [hE'c]; exact norm_eval_le_of_norm_coeff_le hG.1 (A' i) zero_le_one fun I => (hA' i I).2
  have hrel : ∑ i, E' i * z i = 0 := by
    have e : ∑ i, l * MvPolynomial.eval₂ T.K'.subtype w (Aw i) * (z i : P) =
        l * ∑ i, MvPolynomial.eval₂ T.K'.subtype w (Aw i) * (z i : P) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    apply Subtype.ext
    push_cast
    simp only [hE'c, hevA]
    rw [e, hsum0, mul_zero]
  have hred : ∀ i, Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction (E' i)) =
      ((MvPolynomial.aeval wb (A₀ i) : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) :=
    fun i => reduction_restriction_evalAmbient hR wK hw1 wb (fun a => (hWr a).symm) (A' i) (hA' i) (A'' i) (A₀ i)
      (hA''m i) (hA''r i)
  have hint : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (T.restriction (E' i * z i)) := fun i => isIntegralSeries_restriction hR (by
    show ‖(E' i : P) * (z i : P)‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ (hE1 i) (norm_nonneg _) (hz1 i))
  have h0 : Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction (∑ i, E' i * z i)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction 0) := by rw [hrel]
  rw [← restrictionRingHom_apply hR, map_sum, ← restrictionRingHom_apply hR, map_zero, reduction_zero] at h0
  rw [(reduction_sum_of_integral Finset.univ _ fun i => by rw [restrictionRingHom_apply]; exact hint i).1] at h0
  have h1 : ∀ i, Desingularization.NilpotentDerivations.Reduction.reduction (restrictionRingHom hR (E' i * z i)) =
      ((MvPolynomial.aeval wb (A₀ i) * (f i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) :
        MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
    intro i
    rw [map_mul, restrictionRingHom_apply, restrictionRingHom_apply, Desingularization.NilpotentDerivations.Reduction.reduction_mul (isIntegralSeries_restriction hR (hE1 i)) (isIntegralSeries_restriction hR (hz1 i)),
      hred, hzr, MvPolynomial.coe_mul]
  simp_rw [h1] at h0
  have h2 : (∑ i, MvPolynomial.aeval wb (A₀ i) * (f i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))) = 0 := by
    apply MvPolynomial.coe_inj.1
    rw [MvPolynomial.coe_zero, ← h0]
    exact map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin m) (R := Desingularization.NilpotentDerivations.Reduction.residueField P)) _ _
  have hmem : ∀ i, MvPolynomial.aeval wb (A₀ i) ∈ Algebra.adjoin (residueSubfield T.K') (Set.range wb) := by
    intro i; rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
  have h3 := Fintype.linearIndependent_iff.1 hli (fun i => ⟨_, hmem i⟩) (by
    rw [← h2]; rfl) q1.1
  have h4 : MvPolynomial.aeval wb (A₀ q1.1) = 0 := congrArg Subtype.val h3
  have h5 : A₀ q1.1 = 0 := (injective_iff_map_eq_zero _).1 hind _ h4
  have h6 := congrArg (MvPolynomial.coeff q1.2) (hA''r q1.1)
  rw [h5, map_zero, MvPolynomial.coeff_zero_apply, MvPolynomial.coeff_map] at h6
  have h7 : ‖(((A'' q1.1).coeff q1.2 : Desingularization.NilpotentDerivations.Reduction.unitBall P) : P)‖ = 1 := by
    have := congrArg (MvPolynomial.coeff q1.2) (hA''m q1.1)
    rw [MvPolynomial.coeff_map] at this
    rw [show (((A'' q1.1).coeff q1.2 : Desingularization.NilpotentDerivations.Reduction.unitBall P) : P) = (A' q1.1).coeff q1.2 from this, hA'1]
  exact (Desingularization.NilpotentDerivations.Reduction.residue_ne_zero_iff _).2 h7 h6

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : HullSetting p η n n' j m}

lemma not_algebraicIndependent_succ_reductionSubalgebra (hR : RestrictionProperties T) : ∀ w' : Fin (m + 1) → reductionSubalgebra hR, ¬ AlgebraicIndependent (residueSubfield T.K') w' := by
  intro w' hind
  choose z hzS hz1 hzr using fun i => exists_lift_generatedSubring_of_mem_reductionSubalgebra hR ((w' i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))) (w' i).2
  have hind' : AlgebraicIndependent (residueSubfield T.K') fun i => ((w' i : reductionSubalgebra hR) : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) :=
    hind.map' (f := (reductionSubalgebra hR).val) Subtype.val_injective
  have hG := isGaussVariables_of_algebraicIndependent_reduction hR z hz1 _ (fun i => (hzr i).symm) hind'
  obtain ⟨y, -, hy⟩ := T.ysep
  have := card_le_of_algebraicIndependent_compositum T.B₀ T.B₀_le y hy (fun i => (z i : P)) (fun i => mem_compositum_of_mem_generatedSubring _ _ (hzS i))
    (algebraicIndependent_of_isGaussVariables hG)
  omega

lemma charP_of_charP_base [CharP k p] : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p

lemma charP_residueField [hp : Fact p.Prime] [CharP P p] : CharP (Desingularization.NilpotentDerivations.Reduction.residueField P) p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out]
  have : ((p : Desingularization.NilpotentDerivations.Reduction.unitBall P) : P) = 0 := by push_cast; exact CharP.cast_eq_zero P p
  have h0 : (p : Desingularization.NilpotentDerivations.Reduction.unitBall P) = 0 := Subtype.ext this
  rw [← map_natCast (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)), h0, map_zero]

lemma isFFinite_residueSubfield [hp : Fact p.Prime] [CharP P p] : IsFFinite p (residueSubfield T.K') := by
  classical
  have hopb := T.opb
  let e := Fintype.equivFin (Fin j → Fin p)
  have hmono : ∀ I : Fin j → Fin p, ‖∏ i, ((T.u i : T.K') : P) ^ (I i : ℕ)‖ ≤ 1 := fun I => by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((hopb.2 (fun _ => 0) I).2 i)
  have hmK : ∀ I : Fin j → Fin p, ∏ i, ((T.u i : T.K') : P) ^ (I i : ℕ) ∈ T.K' := fun I =>
    Subfield.prod_mem _ fun i _ => Subfield.pow_mem _ (T.u i).2 _
  let b : Fin (Fintype.card (Fin j → Fin p)) → residueSubfield T.K' := fun i =>
    ⟨IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P) ⟨_, Desingularization.NilpotentDerivations.Reduction.mem_unitBall.2 (hmono (e.symm i))⟩, residue_mem_residueSubfield _ (hmK _)⟩
  refine ⟨_, b, fun x => ?_⟩
  obtain ⟨a, haK, hax⟩ := mem_residueSubfield_iff.1 x.2
  obtain ⟨c, hc⟩ := hopb.1 ⟨a, haK⟩
  have hc1 : ∀ I, ‖((c I : T.K') : P)‖ ≤ 1 := fun I => by
    have h1 := (hopb.2 c I).1
    rw [← hc] at h1
    have h2 : ‖((c I : T.K') : P)‖ ^ p ≤ 1 := h1.trans (Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one a)
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 h2
  refine ⟨fun i => ⟨IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P) ⟨_, Desingularization.NilpotentDerivations.Reduction.mem_unitBall.2 (hc1 (e.symm i))⟩,
    residue_mem_residueSubfield _ (c (e.symm i)).2⟩, ?_⟩
  apply Subtype.ext
  have ha : a = ∑ I, (⟨_, Desingularization.NilpotentDerivations.Reduction.mem_unitBall.2 (hmono I)⟩ : Desingularization.NilpotentDerivations.Reduction.unitBall P) * (⟨_, Desingularization.NilpotentDerivations.Reduction.mem_unitBall.2 (hc1 I)⟩ : Desingularization.NilpotentDerivations.Reduction.unitBall P) ^ p := by
    apply Subtype.ext
    have := congrArg (fun t : T.K' => (t : P)) hc
    simp only at this
    rw [this]
    push_cast
    rfl
  rw [← hax, ha, map_sum]
  push_cast
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]

end

end Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
