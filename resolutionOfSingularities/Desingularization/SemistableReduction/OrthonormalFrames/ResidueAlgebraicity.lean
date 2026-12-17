import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.OrthonormalFrames.BaseElementResidues
import Desingularization.SemistableReduction.OrthonormalFrames.NormLeOneSubring
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ShiftedMonomials
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [LinearOrder σ] [Finite σ]
  {p : ℕ} [Fact p.Prime] [CharP Q p]

lemma charP_residueFractionField : CharP (ResidueFractionField σ Q) p := by
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ?_
  have h0 : (p : integralSeriesSubring σ Q) = 0 := by
    apply Subtype.ext
    show ((p : integralSeriesSubring σ Q) : MvPowerSeries σ Q) = 0
    rw [Subring.coe_natCast, ← map_natCast (C (σ := σ) (R := Q)), CharP.cast_eq_zero, map_zero]
  rw [← map_natCast (reduction σ Q), h0, map_zero]

lemma charP_subfield (S : Subfield (ResidueFractionField σ Q)) : CharP S p := by
  haveI := charP_residueFractionField (σ := σ) (Q := Q) (p := p)
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ?_
  exact S.subtype.injective (by rw [map_natCast, map_zero]; exact CharP.cast_eq_zero _ p)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} [LinearOrder (Fin n ⊕ Fin n')]

set_option maxHeartbeats 1000000 in
theorem isAlgebraic_residue_of_algebraicIndependent (T : HullSetting p η n n' j m) (E : BigIsometricExtension k P) (Y : Fin m → T.KK)
    (hYL : ∀ l, (Y l : P) ∈ T.K' ⊔ η.fieldRange.toSubfield) (hYn : ∀ l, ‖(Y l : P)‖ ≤ 1)
    (hy0 : AlgebraicIndependent (residueSubfield T.toTangentSetting E T.K' T.le₂) (fun l => residue T.toTangentSetting E (Y l)))
    (x : T.KK) (hxL : (x : P) ∈ T.K' ⊔ η.fieldRange.toSubfield) (hx : ‖(x : P)‖ ≤ 1) :
    IsAlgebraic (Algebra.adjoin (residueSubfield T.toTangentSetting E T.K' T.le₂)
      (Set.range fun l => residue T.toTangentSetting E (Y l))) (residue T.toTangentSetting E x) := by
  classical
  by_contra htr
  have hopt := AlgebraicIndependent.option_iff.2 ⟨hy0, htr⟩
  set z : Option (Fin m) → P := fun o => o.elim (x : P) (fun l => (Y l : P)) with hz_def
  have hz : ∀ o, z o ∈ T.K' ⊔ η.fieldRange.toSubfield := by
    rintro (_ | l)
    · exact hxL
    · exact hYL l
  have hnot := not_algebraicIndependent_of_card_eq_succ T (by simp) z hz
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨F, hF0, hFne⟩ := hnot
  obtain ⟨I₁, hI₁s, hI₁⟩ := F.support.exists_max_image
    (fun I => ‖((MvPolynomial.coeff I F : T.K') : P)‖)
    (Finset.nonempty_of_ne_empty (by rwa [Ne, MvPolynomial.support_eq_empty]))
  set c₁ := MvPolynomial.coeff I₁ F
  have hc₁ : c₁ ≠ 0 := MvPolynomial.mem_support_iff.1 hI₁s
  have hc₁P : ((c₁ : T.K') : P) ≠ 0 := fun h => hc₁ (Subtype.ext h)
  set F' := c₁⁻¹ • F with hF'
  have hF'c : ∀ I, MvPolynomial.coeff I F' = c₁⁻¹ * MvPolynomial.coeff I F := fun I =>
    MvPolynomial.coeff_smul _ _ _
  have hF'1 : ∀ I, ‖((MvPolynomial.coeff I F' : T.K') : P)‖ ≤ 1 := fun I => by
    rw [hF'c, Subfield.coe_mul, Subfield.coe_inv, norm_mul, norm_inv]
    by_cases hI : I ∈ F.support
    · exact inv_mul_le_one_of_le₀ (hI₁ I hI) (norm_nonneg _)
    · rw [MvPolynomial.notMem_support_iff.1 hI]; simp
  have hF'I : MvPolynomial.coeff I₁ F' = 1 := by rw [hF'c, inv_mul_cancel₀ hc₁]
  have hF'0 : MvPolynomial.aeval z F' = 0 := by rw [hF', map_smul, hF0, smul_zero]
  set zK : Option (Fin m) → T.KK := fun o => o.elim x Y with hzK
  have hzKn : ∀ o, ‖(zK o : P)‖ ≤ 1 := by
    rintro (_ | l)
    · exact hx
    · exact hYn l
  set cK : (Option (Fin m) →₀ ℕ) → T.KK := fun I =>
    ⟨((MvPolynomial.coeff I F' : T.K') : P), T.le₂ (MvPolynomial.coeff I F').2⟩
  have hmon : ∀ I : Option (Fin m) →₀ ℕ, ‖(((∏ o, zK o ^ I o) : T.KK) : P)‖ ≤ 1 ∧
      residue T.toTangentSetting E (∏ o, zK o ^ I o) = ∏ o, residue T.toTangentSetting E (zK o) ^ I o := fun I => by
    obtain ⟨h1, h2⟩ := norm_prod_le_one_and_residue_prod T.toTangentSetting E Finset.univ (fun o => zK o ^ I o)
      (fun o _ => (norm_pow_le_one_and_residue_pow T.toTangentSetting E _ (hzKn o) _).1)
    exact ⟨h1, by rw [h2]; exact Finset.prod_congr rfl fun o _ => (norm_pow_le_one_and_residue_pow T.toTangentSetting E _ (hzKn o) _).2⟩
  have hterm : ∀ I : Option (Fin m) →₀ ℕ, ‖((cK I * ∏ o, zK o ^ I o : T.KK) : P)‖ ≤ 1 ∧
      residue T.toTangentSetting E (cK I * ∏ o, zK o ^ I o) = residue T.toTangentSetting E (cK I) * ∏ o, residue T.toTangentSetting E (zK o) ^ I o :=
    fun I => ⟨by rw [Subfield.coe_mul]; exact norm_mul_le_one (hF'1 I) (hmon I).1,
      by rw [residue_mul T.toTangentSetting E (hF'1 I) (hmon I).1, (hmon I).2]⟩
  set SK : T.KK := ∑ I ∈ F'.support, cK I * ∏ o, zK o ^ I o
  have hSK0 : SK = 0 := by
    apply Subtype.ext
    show (SK : P) = 0
    rw [← hF'0, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp [SK, cK, zK, z]
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
  have hrtSK : residue T.toTangentSetting E SK = ∑ I ∈ F'.support, residue T.toTangentSetting E (cK I) * ∏ o, residue T.toTangentSetting E (zK o) ^ I o := by
    rw [(norm_sum_le_one_and_residue_sum T.toTangentSetting E F'.support _ fun I _ => (hterm I).1).2]
    exact Finset.sum_congr rfl fun I _ => (hterm I).2
  rw [hSK0, residue_zero] at hrtSK
  have hmemc : ∀ I, residue T.toTangentSetting E (cK I) ∈ residueSubfield T.toTangentSetting E T.K' T.le₂ := fun I =>
    residue_mem_residueSubfield T.toTangentSetting E T.le₂ (MvPolynomial.coeff I F').2 (hF'1 I)
  set Fb : MvPolynomial (Option (Fin m)) (residueSubfield T.toTangentSetting E T.K' T.le₂) :=
    ∑ I ∈ F'.support, MvPolynomial.monomial I ⟨residue T.toTangentSetting E (cK I), hmemc I⟩
  have hFb0 : MvPolynomial.aeval (fun o => o.elim (residue T.toTangentSetting E x) fun l => residue T.toTangentSetting E (Y l)) Fb = 0 := by
    rw [hrtSK]
    simp only [Fb, map_sum, MvPolynomial.aeval_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    cases o <;> rfl
  have hI₁F' : I₁ ∈ F'.support := MvPolynomial.mem_support_iff.2 (by rw [hF'I]; exact one_ne_zero)
  have hcoef : MvPolynomial.coeff I₁ Fb = ⟨residue T.toTangentSetting E (cK I₁), hmemc I₁⟩ := by
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single I₁
      (fun b _ hb => by rw [MvPolynomial.coeff_monomial, if_neg hb])
      (fun h => absurd hI₁F' h), MvPolynomial.coeff_monomial, if_pos rfl]
  have hcK1 : cK I₁ = 1 := Subtype.ext (by simp [cK, hF'I])
  have hFbne : Fb ≠ 0 := by
    intro h
    rw [h, MvPolynomial.coeff_zero_apply] at hcoef
    have h3 : (0 : ResidueFractionField (Fin n ⊕ Fin n') E.Q) = residue T.toTangentSetting E (cK I₁) := congrArg Subtype.val hcoef
    rw [hcK1, residue_one] at h3
    exact zero_ne_one h3
  exact hFbne (algebraicIndependent_iff.1 hopt Fb hFb0)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} [LinearOrder (Fin n ⊕ Fin n')]

theorem linearIndependent_pow_char [Fact p.Prime] (hp : 0 < p) (T : TangentSetting p η n n' j) (E : BigIsometricExtension k P) [CharP E.Q p]
    (hTaylorFactors : TaylorFactors k p) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (hiso : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c → Desingularization.NonarchimedeanAnalysis.supNorm c ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (substSeries T E) c))
    (r : ℕ) (b : Fin r → ResidueFractionField (Fin n ⊕ Fin n') E.Q) (hbB : ∀ i, b i ∈ residueBaseSubfield T E hp)
    (hb : LinearIndependent (residueSubfield T E T.K' T.le₂) b) :
    LinearIndependent (residueSubfield T E T.K' T.le₂) (fun i => b i ^ p) := by
  classical
  haveI := charP_residueFractionField (σ := Fin n ⊕ Fin n') (Q := E.Q) (p := p)
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro g hg i
  choose x hxK hx hxe using fun i => (g i).2
  choose a ha hae using fun i => residue_eq_sum_baseElement_pow_mul_pow_char T E hp (hxK i) (hx i)
  set w : (Fin j → Fin p) → ResidueFractionField (Fin n ⊕ Fin n') E.Q := fun I => ∑ i, residue T E (a i I) * b i with hw_def
  have hw : ∀ I, w I ∈ residueBaseSubfield T E hp := fun I =>
    Subfield.sum_mem _ fun i _ => Subfield.mul_mem _
      (residue_mem_residueBaseSubfield T E hp hTaylorFactors hbig (ha i I).1 (ha i I).2) (hbB i)
  have hg' : ∑ i, ((g i : residueSubfield T E T.K' T.le₂) : ResidueFractionField (Fin n ⊕ Fin n') E.Q) * b i ^ p = 0 := by
    have := hg
    simp only [Algebra.smul_def] at this
    exact this
  have key : ∑ I, (∏ l, residue T E (baseElement T l) ^ (I l : ℕ)) * w I ^ p = 0 := by
    rw [← hg']
    simp only [hw_def, sum_pow_char, mul_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hxe i, hae i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  have hw0 := eq_zero_of_sum_baseElement_pow_mul_pow_char_eq_zero T E hp hiso w hw key
  have hai : ∀ I i, residue T E (a i I) = 0 := fun I => by
    have h := hb (fun i => ⟨residue T E (a i I), residue_mem_residueSubfield T E T.le₂ (ha i I).1 (ha i I).2⟩) (by
      have := hw0 I
      rw [hw_def] at this
      simp only [Algebra.smul_def]
      exact this)
    intro i
    have := congrArg Subtype.val (h i)
    simpa using this
  apply Subtype.ext
  show (g i : ResidueFractionField (Fin n ⊕ Fin n') E.Q) = 0
  rw [← hxe i, hae i]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [hai I i, zero_pow hp.ne', mul_zero]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} [LinearOrder (Fin n ⊕ Fin n')]

lemma hasCoeffNormLeOne_sum {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {ι : Type*}
    (s : Finset ι) (f : ι → MvPowerSeries σ Q) (h : ∀ i ∈ s, HasCoeffNormLeOne (f i)) : HasCoeffNormLeOne (∑ i ∈ s, f i) :=
  fun J => by
    rw [map_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi => h i hi J

theorem supN_le_supN_sum_subst_mul_taylorMap (hp : 0 < p) (T : TangentSetting p η n n' j) (E : BigIsometricExtension k P)
    (hiso : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c → Desingularization.NonarchimedeanAnalysis.supNorm c ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (substSeries T E) c))
    {r : ℕ} (yb : Fin r → T.KK) (hybn : ∀ s, ‖(yb s : P)‖ ≤ 1)
    (hB : ∀ β : Fin r → ResidueFractionField (Fin n ⊕ Fin n') E.Q, (∀ s, β s ∈ residueBaseSubfield T E hp) →
      ∑ s, β s * residue T E (yb s) = 0 → ∀ s, β s = 0)
    (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q) (hc : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) (s₀ : Fin r) :
    Desingularization.NonarchimedeanAnalysis.supNorm (c s₀) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, subst (substSeries T E) (c b) * taylorMap T E (yb b)) := by
  classical
  obtain ⟨s₁, -, hs₁⟩ := Finset.univ.exists_max_image (fun s => Desingularization.NonarchimedeanAnalysis.supNorm (c s)) ⟨s₀, Finset.mem_univ _⟩
  set M := Desingularization.NonarchimedeanAnalysis.supNorm (c s₁)
  set F := ∑ b, subst (substSeries T E) (c b) * taylorMap T E (yb b) with hF
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_substSeries T E)
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun b _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul
    (isBdd_subst _ (constantCoeff_substSeries T E) (hasCoeffNormLeOne_substSeries T E hp) (hc b)) ⟨1, hasCoeffNormLeOne_taylorMap T E (hybn b)⟩
  refine le_trans (hs₁ s₀ (Finset.mem_univ _)) ?_
  by_contra hlt
  push Not at hlt
  have hM0 : 0 < M := lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hlt
  obtain ⟨lam, hlam⟩ := E.big.onto M hM0.le
  have hlam0 : lam ≠ 0 := by intro h; rw [h, norm_zero] at hlam; linarith
  set c' : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun b => lam⁻¹ • c b
  have hc' : ∀ b, HasCoeffNormLeOne (c' b) := fun b I => by
    simp only [c', coeff_smul, norm_mul, norm_inv, hlam]
    rw [inv_mul_le_iff₀ hM0, mul_one]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hc b) I).trans (hs₁ b (Finset.mem_univ _))
  have hsq : ∀ b, HasCoeffNormLeOne (subst (substSeries T E) (c' b)) := fun b => hasCoeffNormLeOne_subst_substSeries T E hp (hc' b)
  have hF' : (∑ b, subst (substSeries T E) (c' b) * taylorMap T E (yb b)) = lam⁻¹ • F := by
    rw [hF, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← smul_mul_assoc, ← coe_substAlgHom hs, map_smul]
  have hF'I : HasCoeffNormLeOne (∑ b, subst (substSeries T E) (c' b) * taylorMap T E (yb b)) :=
    hasCoeffNormLeOne_sum _ _ fun b _ => hasCoeffNormLeOne_mul (hsq b) (hasCoeffNormLeOne_taylorMap T E (hybn b))
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, subst (substSeries T E) (c' b) * taylorMap T E (yb b)) < 1 := by
    rw [hF', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ hFb, norm_inv, hlam, inv_mul_lt_iff₀ hM0, mul_one]; exact hlt
  set Fi : integralSeriesSubring (Fin n ⊕ Fin n') E.Q := ∑ b, (⟨_, hsq b⟩ : integralSeriesSubring _ _) * ⟨_, hasCoeffNormLeOne_taylorMap T E (hybn b)⟩
  have hFi : (Fi : MvPowerSeries (Fin n ⊕ Fin n') E.Q) = ∑ b, subst (substSeries T E) (c' b) * taylorMap T E (yb b) := by
    rw [← (integralSeriesSubring (Fin n ⊕ Fin n') E.Q).subtype_apply, map_sum]
    simp only [map_mul, Subring.subtype_apply]
  have hred : reduction _ _ Fi = 0 := by rw [reduction_eq_zero_iff, hFi]; exact hsup
  have hred' : ∑ b, reduction _ _ ⟨_, hsq b⟩ * residue T E (yb b) = 0 := by
    rw [← hred, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, residue_eq_reduction_taylorMap T E (hybn b)]
  have hβ := hB (fun b => reduction _ _ ⟨_, hsq b⟩) (fun b => Subfield.subset_closure ⟨c' b, hc' b, rfl⟩) hred' s₁
  rw [reduction_eq_zero_iff] at hβ
  have h1 := hiso (c' s₁) ⟨1, hc' s₁⟩
  have h2 : Desingularization.NonarchimedeanAnalysis.supNorm (c' s₁) = 1 := by
    simp only [c']; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (hc s₁), norm_inv, hlam]; exact inv_mul_cancel₀ hM0.ne'
  have : Desingularization.NonarchimedeanAnalysis.supNorm (subst (substSeries T E) (c' s₁)) < 1 := hβ
  linarith

end

end Desingularization.SemistableReduction.AffinoidFrames.ShiftedMonomials
