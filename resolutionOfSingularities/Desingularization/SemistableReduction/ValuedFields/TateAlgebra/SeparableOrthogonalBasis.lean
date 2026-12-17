import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ResidueFieldPBasis
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.AdmissibleIdeal
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [LinearOrder σ] [Finite σ]
  {p : ℕ} [Fact p.Prime] [CharP Q p]

lemma charP_differentials : CharP (valuationRing σ Q) p := by
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ?_
  have h0 : (p : ringOfIntegers σ Q) = 0 := by
    apply Subtype.ext
    show ((p : ringOfIntegers σ Q) : MvPowerSeries σ Q) = 0
    rw [Subring.coe_natCast, ← map_natCast (C (σ := σ) (R := Q)), CharP.cast_eq_zero, map_zero]
  rw [← map_natCast (reduction σ Q), h0, map_zero]

lemma charP_subring (S : Subfield (valuationRing σ Q)) : CharP S p := by
  haveI := charP_differentials (σ := σ) (Q := Q) (p := p)
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ?_
  exact S.subtype.injective (by rw [map_natCast, map_zero]; exact CharP.cast_eq_zero _ p)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} [LinearOrder (Fin n ⊕ Fin n')]

set_option maxHeartbeats 1000000 in
theorem isAlgebraic_extension (T : LiftedReductionData p η n n' j m) (E : FieldExtensionData k P) (Y : Fin m → T.KK)
    (hYL : ∀ l, (Y l : P) ∈ T.K' ⊔ η.fieldRange.toSubfield) (hYn : ∀ l, ‖(Y l : P)‖ ≤ 1)
    (hy0 : AlgebraicIndependent (residueSubfield T.toReductionSetting E T.K' T.le₂) (fun l => root T.toReductionSetting E (Y l)))
    (x : T.KK) (hxL : (x : P) ∈ T.K' ⊔ η.fieldRange.toSubfield) (hx : ‖(x : P)‖ ≤ 1) :
    IsAlgebraic (Algebra.adjoin (residueSubfield T.toReductionSetting E T.K' T.le₂)
      (Set.range fun l => root T.toReductionSetting E (Y l))) (root T.toReductionSetting E x) := by
  classical
  by_contra htr
  have hopt := AlgebraicIndependent.option_iff.2 ⟨hy0, htr⟩
  set z : Option (Fin m) → P := fun o => o.elim (x : P) (fun l => (Y l : P)) with hz_def
  have hz : ∀ o, z o ∈ T.K' ⊔ η.fieldRange.toSubfield := by
    rintro (_ | l)
    · exact hxL
    · exact hYL l
  have hnot := not_linearIndependent_of_trdeg_le T (by simp) z hz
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
      root T.toReductionSetting E (∏ o, zK o ^ I o) = ∏ o, root T.toReductionSetting E (zK o) ^ I o := fun I => by
    obtain ⟨h1, h2⟩ := residueOfIntegral_prod T.toReductionSetting E Finset.univ (fun o => zK o ^ I o)
      (fun o _ => (residueOfIntegral_pow T.toReductionSetting E _ (hzKn o) _).1)
    exact ⟨h1, by rw [h2]; exact Finset.prod_congr rfl fun o _ => (residueOfIntegral_pow T.toReductionSetting E _ (hzKn o) _).2⟩
  have hterm : ∀ I : Option (Fin m) →₀ ℕ, ‖((cK I * ∏ o, zK o ^ I o : T.KK) : P)‖ ≤ 1 ∧
      root T.toReductionSetting E (cK I * ∏ o, zK o ^ I o) = root T.toReductionSetting E (cK I) * ∏ o, root T.toReductionSetting E (zK o) ^ I o :=
    fun I => ⟨by rw [Subfield.coe_mul]; exact norm_mul_le_one (hF'1 I) (hmon I).1,
      by rw [residue_mul T.toReductionSetting E (hF'1 I) (hmon I).1, (hmon I).2]⟩
  set SK : T.KK := ∑ I ∈ F'.support, cK I * ∏ o, zK o ^ I o
  have hSK0 : SK = 0 := by
    apply Subtype.ext
    show (SK : P) = 0
    rw [← hF'0, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp [SK, cK, zK, z]
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
  have hrtSK : root T.toReductionSetting E SK = ∑ I ∈ F'.support, root T.toReductionSetting E (cK I) * ∏ o, root T.toReductionSetting E (zK o) ^ I o := by
    rw [(residueOfIntegral_sum T.toReductionSetting E F'.support _ fun I _ => (hterm I).1).2]
    exact Finset.sum_congr rfl fun I _ => (hterm I).2
  rw [hSK0, residue_zero] at hrtSK
  have hmemc : ∀ I, root T.toReductionSetting E (cK I) ∈ residueSubfield T.toReductionSetting E T.K' T.le₂ := fun I =>
    mem_residueSubring T.toReductionSetting E T.le₂ (MvPolynomial.coeff I F').2 (hF'1 I)
  set Fb : MvPolynomial (Option (Fin m)) (residueSubfield T.toReductionSetting E T.K' T.le₂) :=
    ∑ I ∈ F'.support, MvPolynomial.monomial I ⟨root T.toReductionSetting E (cK I), hmemc I⟩
  have hFb0 : MvPolynomial.aeval (fun o => o.elim (root T.toReductionSetting E x) fun l => root T.toReductionSetting E (Y l)) Fb = 0 := by
    rw [hrtSK]
    simp only [Fb, map_sum, MvPolynomial.aeval_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    cases o <;> rfl
  have hI₁F' : I₁ ∈ F'.support := MvPolynomial.mem_support_iff.2 (by rw [hF'I]; exact one_ne_zero)
  have hcoef : MvPolynomial.coeff I₁ Fb = ⟨root T.toReductionSetting E (cK I₁), hmemc I₁⟩ := by
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single I₁
      (fun b _ hb => by rw [MvPolynomial.coeff_monomial, if_neg hb])
      (fun h => absurd hI₁F' h), MvPolynomial.coeff_monomial, if_pos rfl]
  have hcK1 : cK I₁ = 1 := Subtype.ext (by simp [cK, hF'I])
  have hFbne : Fb ≠ 0 := by
    intro h
    rw [h, MvPolynomial.coeff_zero_apply] at hcoef
    have h3 : (0 : valuationRing (Fin n ⊕ Fin n') E.Q) = root T.toReductionSetting E (cK I₁) := congrArg Subtype.val hcoef
    rw [hcK1, residue_one] at h3
    exact zero_ne_one h3
  exact hFbne (algebraicIndependent_iff.1 hopt Fb hFb0)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} [LinearOrder (Fin n ⊕ Fin n')]

theorem isSeparable_basis [Fact p.Prime] (hp : 0 < p) (T : ReductionSetting p η n n' j) (E : FieldExtensionData k P) [CharP E.Q p]
    (hTaylorFactorization : TaylorFactorization k p) (hbig : LargeAction k P)
    (hiso : ∀ c : series j E.Q, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded c → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm c ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst (standardQuotient T E) c))
    (r : ℕ) (b : Fin r → valuationRing (Fin n ⊕ Fin n') E.Q) (hbB : ∀ i, b i ∈ basis T E hp)
    (hb : LinearIndependent (residueSubfield T E T.K' T.le₂) b) :
    LinearIndependent (residueSubfield T E T.K' T.le₂) (fun i => b i ^ p) := by
  classical
  haveI := charP_differentials (σ := Fin n ⊕ Fin n') (Q := E.Q) (p := p)
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro g hg i
  choose x hxK hx hxe using fun i => (g i).2
  choose a ha hae using fun i => exists_pBasis_residueField T E hp (hxK i) (hx i)
  set w : (Fin j → Fin p) → valuationRing (Fin n ⊕ Fin n') E.Q := fun I => ∑ i, root T E (a i I) * b i with hw_def
  have hw : ∀ I, w I ∈ basis T E hp := fun I =>
    Subfield.sum_mem _ fun i _ => Subfield.mul_mem _
      (residue_mem_subset T E hp hTaylorFactorization hbig (ha i I).1 (ha i I).2) (hbB i)
  have hg' : ∑ i, ((g i : residueSubfield T E T.K' T.le₂) : valuationRing (Fin n ⊕ Fin n') E.Q) * b i ^ p = 0 := by
    have := hg
    simp only [Algebra.smul_def] at this
    exact this
  have key : ∑ I, (∏ l, root T E (uniformizer T l) ^ (I l : ℕ)) * w I ^ p = 0 := by
    rw [← hg']
    simp only [hw_def, sum_pow_char, mul_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hxe i, hae i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  have hw0 := pIndependent T E hp hiso w hw key
  have hai : ∀ I i, root T E (a i I) = 0 := fun I => by
    have h := hb (fun i => ⟨root T E (a i I), mem_residueSubring T E T.le₂ (ha i I).1 (ha i I).2⟩) (by
      have := hw0 I
      rw [hw_def] at this
      simp only [Algebra.smul_def]
      exact this)
    intro i
    have := congrArg Subtype.val (h i)
    simpa using this
  apply Subtype.ext
  show (g i : valuationRing (Fin n ⊕ Fin n') E.Q) = 0
  rw [← hxe i, hae i]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [hai I i, zero_pow hp.ne', mul_zero]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} [LinearOrder (Fin n ⊕ Fin n')]

lemma mem_integers_sum {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {ι : Type*}
    (s : Finset ι) (f : ι → MvPowerSeries σ Q) (h : ∀ i ∈ s, integralElements (f i)) : integralElements (∑ i ∈ s, f i) :=
  fun J => by
    rw [map_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi => h i hi J

theorem norm_le_of_sum_orthogonal (hp : 0 < p) (T : ReductionSetting p η n n' j) (E : FieldExtensionData k P)
    (hiso : ∀ c : series j E.Q, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded c → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm c ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst (standardQuotient T E) c))
    {r : ℕ} (yb : Fin r → T.KK) (hybn : ∀ s, ‖(yb s : P)‖ ≤ 1)
    (hB : ∀ β : Fin r → valuationRing (Fin n ⊕ Fin n') E.Q, (∀ s, β s ∈ basis T E hp) →
      ∑ s, β s * root T E (yb s) = 0 → ∀ s, β s = 0)
    (c : Fin r → series j E.Q) (hc : ∀ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (c s)) (s₀ : Fin r) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c s₀) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ b, subst (standardQuotient T E) (c b) * quotientHom T E (yb b)) := by
  classical
  obtain ⟨s₁, -, hs₁⟩ := Finset.univ.exists_max_image (fun s => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c s)) ⟨s₀, Finset.mem_univ _⟩
  set M := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c s₁)
  set F := ∑ b, subst (standardQuotient T E) (c b) * quotientHom T E (yb b) with hF
  have hs := hasSubst_of_constantCoeff_zero (scaledTruncation_const T E)
  have hFb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded F := hasBoundedCoeffs_sum _ _ fun b _ => hasBoundedCoeffs_mul
    (hasBoundedCoeffs_subst _ (scaledTruncation_const T E) (scaledTruncation_mem_integers T E hp) (hc b)) ⟨1, truncation_mem_integers T E (hybn b)⟩
  refine le_trans (hs₁ s₀ (Finset.mem_univ _)) ?_
  by_contra hlt
  push Not at hlt
  have hM0 : 0 < M := lt_of_le_of_lt (supNorm_nonneg _) hlt
  obtain ⟨lam, hlam⟩ := E.big.onto M hM0.le
  have hlam0 : lam ≠ 0 := by intro h; rw [h, norm_zero] at hlam; linarith
  set c' : Fin r → series j E.Q := fun b => lam⁻¹ • c b
  have hc' : ∀ b, integralElements (c' b) := fun b I => by
    simp only [c', coeff_smul, norm_mul, norm_inv, hlam]
    rw [inv_mul_le_iff₀ hM0, mul_one]
    exact (norm_coeff_le_supNorm (hc b) I).trans (hs₁ b (Finset.mem_univ _))
  have hsq : ∀ b, integralElements (subst (standardQuotient T E) (c' b)) := fun b => sq_mem_integers T E hp (hc' b)
  have hF' : (∑ b, subst (standardQuotient T E) (c' b) * quotientHom T E (yb b)) = lam⁻¹ • F := by
    rw [hF, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← smul_mul_assoc, ← coe_substAlgHom hs, map_smul]
  have hF'I : integralElements (∑ b, subst (standardQuotient T E) (c' b) * quotientHom T E (yb b)) :=
    mem_integers_sum _ _ fun b _ => integralSubring_mul (hsq b) (truncation_mem_integers T E (hybn b))
  have hsup : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ b, subst (standardQuotient T E) (c' b) * quotientHom T E (yb b)) < 1 := by
    rw [hF', supNorm_smul _ hFb, norm_inv, hlam, inv_mul_lt_iff₀ hM0, mul_one]; exact hlt
  set Fi : ringOfIntegers (Fin n ⊕ Fin n') E.Q := ∑ b, (⟨_, hsq b⟩ : ringOfIntegers _ _) * ⟨_, truncation_mem_integers T E (hybn b)⟩
  have hFi : (Fi : MvPowerSeries (Fin n ⊕ Fin n') E.Q) = ∑ b, subst (standardQuotient T E) (c' b) * quotientHom T E (yb b) := by
    rw [← (ringOfIntegers (Fin n ⊕ Fin n') E.Q).subtype_apply, map_sum]
    simp only [map_mul, Subring.subtype_apply]
  have hred : reduction _ _ Fi = 0 := by rw [reduction_eq_zero_iff, hFi]; exact hsup
  have hred' : ∑ b, reduction _ _ ⟨_, hsq b⟩ * root T E (yb b) = 0 := by
    rw [← hred, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, residue_algebraMap T E (hybn b)]
  have hβ := hB (fun b => reduction _ _ ⟨_, hsq b⟩) (fun b => Subfield.subset_closure ⟨c' b, hc' b, rfl⟩) hred' s₁
  rw [reduction_eq_zero_iff] at hβ
  have h1 := hiso (c' s₁) ⟨1, hc' s₁⟩
  have h2 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c' s₁) = 1 := by
    simp only [c']; rw [supNorm_smul _ (hc s₁), norm_inv, hlam]; exact inv_mul_cancel₀ hM0.ne'
  have : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst (standardQuotient T E) (c' s₁)) < 1 := hβ
  linarith

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation
