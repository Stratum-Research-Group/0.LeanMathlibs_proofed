import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.PurelyInseparableApproximation.PBasisResidueExpansion
import Desingularization.LogResolution.PurelyInseparableApproximation.UnitBallResidueRing
import Desingularization.LogResolution.PurelyInseparableApproximation.PBasisDescentData
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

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
theorem isAlgebraic_residue_of_algebraicIndependent [Fact p.Prime] [CharP P p] (T : SettingWithHull p η n n' j m) (E : BigIsometricExtension k P) (Y : Fin m → T.KK)
    (hYL : ∀ l, (Y l : P) ∈ T.K' ⊔ η.fieldRange.toSubfield) (hYn : ∀ l, ‖(Y l : P)‖ ≤ 1)
    (hy0 : AlgebraicIndependent (residueSubfield T.toUltrametricSetting E T.K' T.le₂) (fun l => residue T.toUltrametricSetting E (Y l)))
    (x : T.KK) (hxL : (x : P) ∈ T.K' ⊔ η.fieldRange.toSubfield) (hx : ‖(x : P)‖ ≤ 1) :
    IsAlgebraic (Algebra.adjoin (residueSubfield T.toUltrametricSetting E T.K' T.le₂)
      (Set.range fun l => residue T.toUltrametricSetting E (Y l))) (residue T.toUltrametricSetting E x) := by
  classical
  by_contra htr
  have hopt := AlgebraicIndependent.option_iff.2 ⟨hy0, htr⟩
  set zK : Option (Fin m) → T.KK := fun o => o.elim x Y with hzK
  have hzKn : ∀ o, ‖(zK o : P)‖ ≤ 1 := by
    rintro (_ | l)
    · exact hx
    · exact hYn l
  have hzKL : ∀ o, (zK o : P) ∈ T.K' ⊔ η.fieldRange.toSubfield := by
    rintro (_ | l)
    · exact hxL
    · exact hYL l
  have hopt' : AlgebraicIndependent (residueSubfield T.toUltrametricSetting E T.K' T.le₂) (fun o => residue T.toUltrametricSetting E (zK o)) := by
    convert hopt using 1
    funext o; cases o <;> rfl
  have hind := hopt'.comp (finSuccEquiv m) (finSuccEquiv m).injective
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  haveI : CompleteSpace T.KK := by exact T.closed.completeSpace_coe
  haveI : CharP T.KK p := (RingHom.charP_iff_charP T.KK.subtype p).2 inferInstance
  haveI : CharP K p := (RingHom.charP_iff_charP (η : K →+* P) p).2 inferInstance
  have hK'c : IsClosed ((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) := by
    haveI : CompleteSpace T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.sph
    exact (completeSpace_coe_iff_isComplete.1 inferInstance).isClosed.preimage continuous_subtype_val
  obtain ⟨y, hy⟩ := T.ysep
  set a : Fin (m + 1) → T.KK := fun i => zK (finSuccEquiv m i) with ha
  have han : ∀ i, ‖(a i : P)‖ ≤ 1 := fun i => hzKn _
  have hCT' : ∃ Gp : MvPolynomial (Fin (m + 1)) T.KK,
      (∀ I, Gp.coeff I ∈ T.K'.comap T.KK.subtype ∧ ‖Gp.coeff I‖ ≤ 1) ∧ (∃ I, ‖Gp.coeff I‖ = 1) ∧
        ‖MvPolynomial.eval a Gp‖ < 1 :=
    (existsReductionRelation p) T.KK (T.K'.comap T.KK.subtype) hK'c K (descentDataOfPBasis T y hy) a (fun i => ⟨mem_descentDataOfPBasis_completedCompositum T y hy _ (hzKL _), han i⟩)
  obtain ⟨Gp, hGc, ⟨I₁, hI₁⟩, hGlt⟩ := hCT'
  set cK : (Fin (m + 1) →₀ ℕ) → T.KK := fun I => Gp.coeff I with hcKdef
  have hc1 : ∀ I, ‖(cK I : P)‖ ≤ 1 := fun I => (hGc I).2
  have hcK' : ∀ I, (cK I : P) ∈ T.K' := fun I => (hGc I).1
  have hmon : ∀ I : Fin (m + 1) →₀ ℕ, ‖(((∏ i, a i ^ I i) : T.KK) : P)‖ ≤ 1 ∧
      residue T.toUltrametricSetting E (∏ i, a i ^ I i) = ∏ i, residue T.toUltrametricSetting E (a i) ^ I i := fun I => by
    obtain ⟨h1, h2⟩ := residue_prod T.toUltrametricSetting E Finset.univ (fun i => a i ^ I i)
      (fun i _ => (residue_pow T.toUltrametricSetting E _ (han i) _).1)
    exact ⟨h1, by rw [h2]; exact Finset.prod_congr rfl fun i _ => (residue_pow T.toUltrametricSetting E _ (han i) _).2⟩
  have hterm : ∀ I : Fin (m + 1) →₀ ℕ, ‖((cK I * ∏ i, a i ^ I i : T.KK) : P)‖ ≤ 1 ∧
      residue T.toUltrametricSetting E (cK I * ∏ i, a i ^ I i) = residue T.toUltrametricSetting E (cK I) * ∏ i, residue T.toUltrametricSetting E (a i) ^ I i :=
    fun I => ⟨by rw [Subfield.coe_mul]; exact norm_mul_le_one (hc1 I) (hmon I).1,
      by rw [residue_mul T.toUltrametricSetting E (hc1 I) (hmon I).1, (hmon I).2]⟩
  have hsum := residue_sum T.toUltrametricSetting E Gp.support (fun I => cK I * ∏ i, a i ^ I i) fun I _ => (hterm I).1
  have hSKe : (∑ I ∈ Gp.support, cK I * ∏ i, a i ^ I i) = MvPolynomial.eval a Gp := by
    rw [MvPolynomial.eval_eq']
  have hlt : ‖((∑ I ∈ Gp.support, cK I * ∏ i, a i ^ I i : T.KK) : P)‖ < 1 := by
    rw [hSKe]; exact hGlt
  have hrt0 := (residue_eq_zero_iff T.toUltrametricSetting E hsum.1).2 hlt
  have hrtSK : (0 : ResidueFractionField (Fin n ⊕ Fin n') E.Q) =
      ∑ I ∈ Gp.support, residue T.toUltrametricSetting E (cK I) * ∏ i, residue T.toUltrametricSetting E (a i) ^ I i := by
    rw [← hrt0, hsum.2]; exact Finset.sum_congr rfl fun I _ => (hterm I).2
  have hmemc : ∀ I, residue T.toUltrametricSetting E (cK I) ∈ residueSubfield T.toUltrametricSetting E T.K' T.le₂ := fun I =>
    residue_mem_residueSubfield T.toUltrametricSetting E T.le₂ (hcK' I) (hc1 I)
  set Fb : MvPolynomial (Fin (m + 1)) (residueSubfield T.toUltrametricSetting E T.K' T.le₂) :=
    ∑ I ∈ Gp.support, MvPolynomial.monomial I ⟨residue T.toUltrametricSetting E (cK I), hmemc I⟩ with hFb
  have hFb0 : MvPolynomial.aeval ((fun o => residue T.toUltrametricSetting E (zK o)) ∘ (finSuccEquiv m)) Fb = 0 := by
    rw [hrtSK]
    simp only [Fb, map_sum, MvPolynomial.aeval_monomial, Finsupp.prod_pow]
    exact Finset.sum_congr rfl fun I _ => rfl
  have hI₁s : I₁ ∈ Gp.support := MvPolynomial.mem_support_iff.2 fun h => by
    rw [h, norm_zero] at hI₁; exact zero_ne_one hI₁
  have hcoef : MvPolynomial.coeff I₁ Fb = ⟨residue T.toUltrametricSetting E (cK I₁), hmemc I₁⟩ := by
    rw [hFb, MvPolynomial.coeff_sum, Finset.sum_eq_single I₁
      (fun b _ hb => by rw [MvPolynomial.coeff_monomial, if_neg hb])
      (fun h => absurd hI₁s h), MvPolynomial.coeff_monomial, if_pos rfl]
  have hFbne : Fb ≠ 0 := by
    intro h
    rw [h, MvPolynomial.coeff_zero_apply] at hcoef
    have h3 : (0 : ResidueFractionField (Fin n ⊕ Fin n') E.Q) = residue T.toUltrametricSetting E (cK I₁) := congrArg Subtype.val hcoef
    have h4 := (residue_eq_zero_iff T.toUltrametricSetting E (hc1 I₁)).1 h3.symm
    have h5 : ‖(cK I₁ : P)‖ = 1 := hI₁
    linarith
  exact hFbne (algebraicIndependent_iff.1 hind Fb hFb0)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} [LinearOrder (Fin n ⊕ Fin n')]

theorem linearIndependent_pow_char [Fact p.Prime] (hp : 0 < p) (T : UltrametricSetting p η n n' j) (E : BigIsometricExtension k P) [CharP E.Q p]
    (hTaylorFactors : TaylorFactorsThroughSubst k p) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (hiso : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c → Desingularization.NonarchimedeanAnalysis.supNorm c ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (extendedSubstSeries T E) c))
    (r : ℕ) (b : Fin r → ResidueFractionField (Fin n ⊕ Fin n') E.Q) (hbB : ∀ i, b i ∈ substResidueClosure T E hp)
    (hb : LinearIndependent (residueSubfield T E T.K' T.le₂) b) :
    LinearIndependent (residueSubfield T E T.K' T.le₂) (fun i => b i ^ p) := by
  classical
  haveI := charP_residueFractionField (σ := Fin n ⊕ Fin n') (Q := E.Q) (p := p)
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro g hg i
  choose x hxK hx hxe using fun i => (g i).2
  choose a ha hae using fun i => exists_residue_eq_sum_pBasisElem_mul_pow T E hp (hxK i) (hx i)
  set w : (Fin j → Fin p) → ResidueFractionField (Fin n ⊕ Fin n') E.Q := fun I => ∑ i, residue T E (a i I) * b i with hw_def
  have hw : ∀ I, w I ∈ substResidueClosure T E hp := fun I =>
    Subfield.sum_mem _ fun i _ => Subfield.mul_mem _
      (residue_mem_substResidueClosure T E hp hTaylorFactors hbig (ha i I).1 (ha i I).2) (hbB i)
  have hg' : ∑ i, ((g i : residueSubfield T E T.K' T.le₂) : ResidueFractionField (Fin n ⊕ Fin n') E.Q) * b i ^ p = 0 := by
    have := hg
    simp only [Algebra.smul_def] at this
    exact this
  have key : ∑ I, (∏ l, residue T E (pBasisElem T l) ^ (I l : ℕ)) * w I ^ p = 0 := by
    rw [← hg']
    simp only [hw_def, sum_pow_char, mul_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hxe i, hae i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  have hw0 := eq_zero_of_sum_pBasisElem_mul_pow_eq_zero T E hp hiso w hw key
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

lemma isIntegralSeries_sum {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {ι : Type*}
    (s : Finset ι) (f : ι → MvPowerSeries σ Q) (h : ∀ i ∈ s, IsIntegralSeries (f i)) : IsIntegralSeries (∑ i ∈ s, f i) :=
  fun J => by
    rw [map_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi => h i hi J

theorem supNorm_le_supNorm_sum_mul_taylorOverExtension (hp : 0 < p) (T : UltrametricSetting p η n n' j) (E : BigIsometricExtension k P)
    (hiso : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c → Desingularization.NonarchimedeanAnalysis.supNorm c ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (extendedSubstSeries T E) c))
    {r : ℕ} (yb : Fin r → T.KK) (hybn : ∀ s, ‖(yb s : P)‖ ≤ 1)
    (hB : ∀ β : Fin r → ResidueFractionField (Fin n ⊕ Fin n') E.Q, (∀ s, β s ∈ substResidueClosure T E hp) →
      ∑ s, β s * residue T E (yb s) = 0 → ∀ s, β s = 0)
    (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q) (hc : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) (s₀ : Fin r) :
    Desingularization.NonarchimedeanAnalysis.supNorm (c s₀) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, subst (extendedSubstSeries T E) (c b) * taylorOverExtension T E (yb b)) := by
  classical
  obtain ⟨s₁, -, hs₁⟩ := Finset.univ.exists_max_image (fun s => Desingularization.NonarchimedeanAnalysis.supNorm (c s)) ⟨s₀, Finset.mem_univ _⟩
  set M := Desingularization.NonarchimedeanAnalysis.supNorm (c s₁)
  set F := ∑ b, subst (extendedSubstSeries T E) (c b) * taylorOverExtension T E (yb b) with hF
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_extendedSubstSeries T E)
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun b _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul
    (hasBoundedCoeffs_subst _ (constantCoeff_extendedSubstSeries T E) (isIntegralSeries_extendedSubstSeries T E hp) (hc b)) ⟨1, isIntegralSeries_taylorOverExtension T E (hybn b)⟩
  refine le_trans (hs₁ s₀ (Finset.mem_univ _)) ?_
  by_contra hlt
  push Not at hlt
  have hM0 : 0 < M := lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hlt
  obtain ⟨lam, hlam⟩ := E.big.onto M hM0.le
  have hlam0 : lam ≠ 0 := by intro h; rw [h, norm_zero] at hlam; linarith
  set c' : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun b => lam⁻¹ • c b
  have hc' : ∀ b, IsIntegralSeries (c' b) := fun b I => by
    simp only [c', coeff_smul, norm_mul, norm_inv, hlam]
    rw [inv_mul_le_iff₀ hM0, mul_one]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hc b) I).trans (hs₁ b (Finset.mem_univ _))
  have hsq : ∀ b, IsIntegralSeries (subst (extendedSubstSeries T E) (c' b)) := fun b => isIntegralSeries_subst_extendedSubstSeries T E hp (hc' b)
  have hF' : (∑ b, subst (extendedSubstSeries T E) (c' b) * taylorOverExtension T E (yb b)) = lam⁻¹ • F := by
    rw [hF, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← smul_mul_assoc, ← coe_substAlgHom hs, map_smul]
  have hF'I : IsIntegralSeries (∑ b, subst (extendedSubstSeries T E) (c' b) * taylorOverExtension T E (yb b)) :=
    isIntegralSeries_sum _ _ fun b _ => isIntegralSeries_mul (hsq b) (isIntegralSeries_taylorOverExtension T E (hybn b))
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, subst (extendedSubstSeries T E) (c' b) * taylorOverExtension T E (yb b)) < 1 := by
    rw [hF', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ hFb, norm_inv, hlam, inv_mul_lt_iff₀ hM0, mul_one]; exact hlt
  set Fi : integralSeriesSubring (Fin n ⊕ Fin n') E.Q := ∑ b, (⟨_, hsq b⟩ : integralSeriesSubring _ _) * ⟨_, isIntegralSeries_taylorOverExtension T E (hybn b)⟩
  have hFi : (Fi : MvPowerSeries (Fin n ⊕ Fin n') E.Q) = ∑ b, subst (extendedSubstSeries T E) (c' b) * taylorOverExtension T E (yb b) := by
    rw [← (integralSeriesSubring (Fin n ⊕ Fin n') E.Q).subtype_apply, map_sum]
    simp only [map_mul, Subring.subtype_apply]
  have hred : reduction _ _ Fi = 0 := by rw [reduction_eq_zero_iff, hFi]; exact hsup
  have hred' : ∑ b, reduction _ _ ⟨_, hsq b⟩ * residue T E (yb b) = 0 := by
    rw [← hred, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, residue_eq_reduction T E (hybn b)]
  have hβ := hB (fun b => reduction _ _ ⟨_, hsq b⟩) (fun b => Subfield.subset_closure ⟨c' b, hc' b, rfl⟩) hred' s₁
  rw [reduction_eq_zero_iff] at hβ
  have h1 := hiso (c' s₁) ⟨1, hc' s₁⟩
  have h2 : Desingularization.NonarchimedeanAnalysis.supNorm (c' s₁) = 1 := by
    simp only [c']; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (hc s₁), norm_inv, hlam]; exact inv_mul_cancel₀ hM0.ne'
  have : Desingularization.NonarchimedeanAnalysis.supNorm (subst (extendedSubstSeries T E) (c' s₁)) < 1 := hβ
  linarith

end

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
