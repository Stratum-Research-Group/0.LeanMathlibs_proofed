import Desingularization.LogResolution.FFiniteResolution.GroundChange.GroupAlgebraFractionMap
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameValues
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PivotBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.FormallySmoothOfPBasis
import Desingularization.CompleteValuedFields.PolynomialApprox
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.IntegralSeriesReduction
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type}

lemma norm_sub_le_max (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max x (-y)

lemma norm_coeff_mul_le (f g : MvPowerSeries σ E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ I, ‖MvPowerSeries.coeff I f‖ ≤ a) (hg : ∀ I, ‖MvPowerSeries.coeff I g‖ ≤ b) (I : σ →₀ ℕ) :
    ‖MvPowerSeries.coeff I (f * g)‖ ≤ a * b := by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun x _ => by
    rw [norm_mul]; exact mul_le_mul (hf _) (hg _) (norm_nonneg _) ha

def integralSeries : Subring (MvPowerSeries σ E) where
  carrier := {f | ∀ I, ‖MvPowerSeries.coeff I f‖ ≤ 1}
  mul_mem' {f g} hf hg I := by simpa using norm_coeff_mul_le f g zero_le_one zero_le_one hf hg I
  one_mem' I := by
    classical
    show ‖MvPowerSeries.coeff I (1 : MvPowerSeries σ E)‖ ≤ 1
    rw [MvPowerSeries.coeff_one]; split_ifs <;> simp
  add_mem' {f g} hf hg I := by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))
  zero_mem' I := by simp
  neg_mem' {f} hf I := by rw [map_neg, norm_neg]; exact hf I

noncomputable def supNorm (f : integralSeries (σ := σ) (E := E)) : NNReal :=
  ⟨⨆ I, ‖MvPowerSeries.coeff I f.1‖, Real.iSup_nonneg fun _ => norm_nonneg _⟩

lemma norm_coeff_le_supNorm (f : integralSeries (σ := σ) (E := E)) (I : σ →₀ ℕ) : ‖MvPowerSeries.coeff I f.1‖ ≤ (supNorm f : ℝ) :=
  le_ciSup (f := fun I => ‖MvPowerSeries.coeff I f.1‖) ⟨1, by rintro _ ⟨J, rfl⟩; exact f.2 J⟩ I

lemma supNorm_le (f : integralSeries (σ := σ) (E := E)) {c : ℝ} (h : ∀ I, ‖MvPowerSeries.coeff I f.1‖ ≤ c) :
    (supNorm f : ℝ) ≤ c := ciSup_le h

theorem ringHom_eq_of_isPBasis_of_norm_coeff_sub_le {p : ℕ} [Fact p.Prime] [CharP E p] {κ : Type u} [CommRing κ] [CharP κ p] {ι : Type} [Fintype ι]
    [DecidableEq ι] (t : ι → κ) (ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) (φ ψ : κ →+* MvPowerSeries σ E)
    (hφ : ∀ c I, ‖MvPowerSeries.coeff I (φ c)‖ ≤ 1) (hψ : ∀ c I, ‖MvPowerSeries.coeff I (ψ c)‖ ≤ 1) {r : ℝ}
    (hr : r < 1) (hd : ∀ c I, ‖MvPowerSeries.coeff I (φ c - ψ c)‖ ≤ r) (h1 : ∀ i, φ (t i) = ψ (t i)) : φ = ψ := by
  haveI : CharP (MvPowerSeries σ E) p :=
    charP_of_injective_algebraMap (algebraMap E (MvPowerSeries σ E)).injective p
  let φ' : κ →+* integralSeries (σ := σ) (E := E) := φ.codRestrict _ (fun c => hφ c)
  let ψ' : κ →+* integralSeries (σ := σ) (E := E) := ψ.codRestrict _ (fun c => hψ c)
  let ρ : NNReal := ⟨max r 0, le_max_right _ _⟩
  have hρ : ρ < 1 := by
    rw [← NNReal.coe_lt_coe]; exact max_lt hr one_pos
  have hadd : ∀ x y : integralSeries (σ := σ) (E := E), supNorm (x + y) ≤ max (supNorm x) (supNorm y) := fun x y => by
    rw [← NNReal.coe_le_coe, NNReal.coe_max]
    refine supNorm_le _ fun I => ?_
    show ‖MvPowerSeries.coeff I (x.1 + y.1)‖ ≤ _
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_coeff_le_supNorm x I) (norm_coeff_le_supNorm y I))
  have hmul : ∀ x y : integralSeries (σ := σ) (E := E), supNorm (x * y) ≤ supNorm x * supNorm y := fun x y => by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul]
    exact supNorm_le _ fun I => norm_coeff_mul_le x.1 y.1 (supNorm x).2 (supNorm y).2 (norm_coeff_le_supNorm x) (norm_coeff_le_supNorm y) I
  have hpow' : ∀ (x : integralSeries (σ := σ) (E := E)) (n : ℕ), supNorm (x ^ n) ≤ supNorm x ^ n := fun x n => by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, ← NNReal.coe_le_coe, NNReal.coe_one]
      exact supNorm_le _ fun I => (1 : integralSeries (σ := σ) (E := E)).2 I
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (hmul _ _).trans (mul_le_mul_of_nonneg_right ih (by positivity))
  have h0 : ∀ x : integralSeries (σ := σ) (E := E), supNorm x = 0 → x = 0 := fun x h => by
    apply Subtype.ext
    ext I
    have := norm_coeff_le_supNorm x I
    rw [h, NNReal.coe_zero] at this
    simpa using norm_le_zero_iff.1 this
  have key := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.ringHomEqOfUltrametricNormCloseOnPBasis p κ (integralSeries (σ := σ) (E := E)) t ht supNorm hadd hmul
    (fun x => hpow' x p) h0 φ' ψ' ρ hρ
    (fun c => by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact supNorm_le _ (hφ c))
    (fun c => by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact supNorm_le _ (hψ c))
    (fun c => by
      rw [← NNReal.coe_le_coe]
      exact supNorm_le _ fun I => (hd c I).trans (le_max_left _ _))
    (fun i => Subtype.ext (h1 i))
  ext c : 1
  exact congrArg Subtype.val (RingHom.congr_fun key c)

theorem exists_polynomial_multipliers_isReduction {ι : Type} [Fintype ι] (Q : ι → MvPolynomial σ E) (q : ι → MvPowerSeries σ E)
    (hq : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q i)) {Gb : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField E)}
    (hI : CoeffNormLeOne (∑ i, q i * (Q i : MvPowerSeries σ E))) (hR : Desingularization.NonarchimedeanAnalysis.IsReduction (∑ i, q i * (Q i : MvPowerSeries σ E)) Gb) :
    ∃ tq : ι → MvPolynomial σ E, Desingularization.NonarchimedeanAnalysis.IsReduction ((∑ i, tq i * Q i : MvPolynomial σ E) : MvPowerSeries σ E) Gb := by
  classical
  set B : ℝ := 1 + ∑ i, ∑ J ∈ (Q i).support, ‖(Q i).coeff J‖ with hB
  have hS0 : 0 ≤ ∑ i, ∑ J ∈ (Q i).support, ‖(Q i).coeff J‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun J _ => norm_nonneg _
  have hB1 : 1 ≤ B := by rw [hB]; linarith
  have hQB : ∀ i J, ‖MvPowerSeries.coeff J (Q i : MvPowerSeries σ E)‖ ≤ B := fun i J => by
    rw [MvPolynomial.coeff_coe]
    by_cases hJ : J ∈ (Q i).support
    · have h1 : ‖(Q i).coeff J‖ ≤ ∑ J ∈ (Q i).support, ‖(Q i).coeff J‖ :=
        Finset.single_le_sum (f := fun J => ‖(Q i).coeff J‖) (fun _ _ => norm_nonneg _) hJ
      have h2 : ∑ J ∈ (Q i).support, ‖(Q i).coeff J‖ ≤ ∑ i, ∑ J ∈ (Q i).support, ‖(Q i).coeff J‖ :=
        Finset.single_le_sum (f := fun i => ∑ J ∈ (Q i).support, ‖(Q i).coeff J‖)
          (fun i _ => Finset.sum_nonneg fun J _ => norm_nonneg _) (Finset.mem_univ i)
      rw [hB]; linarith
    · rw [MvPolynomial.notMem_support_iff.1 hJ, norm_zero]; linarith
  set ε : ℝ := 1 / (2 * B) with hεdef
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hεB : ε * B < 1 := by
    rw [hεdef, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
  let S : ι → Finset (σ →₀ ℕ) := fun i => (hq i ε hε).toFinset
  let tq : ι → MvPolynomial σ E := fun i => ∑ J ∈ S i, MvPolynomial.monomial J (MvPowerSeries.coeff J (q i))
  have htq : ∀ i J, MvPowerSeries.coeff J (tq i : MvPowerSeries σ E) =
      if J ∈ S i then MvPowerSeries.coeff J (q i) else 0 := fun i J => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have htail : ∀ i J, ‖MvPowerSeries.coeff J (q i - (tq i : MvPowerSeries σ E))‖ ≤ ε := fun i J => by
    rw [map_sub, htq]
    split_ifs with hJ
    · rw [sub_self, norm_zero]; exact hε.le
    · have : ¬ ε ≤ ‖MvPowerSeries.coeff J (q i)‖ := fun h => hJ ((hq i ε hε).mem_toFinset.2 h)
      rw [sub_zero]; exact (not_le.1 this).le
  refine ⟨tq, ?_⟩
  set g := ∑ i, q i * (Q i : MvPowerSeries σ E)
  have hcoe : ((∑ i, tq i * Q i : MvPolynomial σ E) : MvPowerSeries σ E) =
      ∑ i, (tq i : MvPowerSeries σ E) * (Q i : MvPowerSeries σ E) := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    simp only [map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  have hD : ∀ I, ‖MvPowerSeries.coeff I g - MvPowerSeries.coeff I
      ((∑ i, tq i * Q i : MvPolynomial σ E) : MvPowerSeries σ E)‖ < 1 := fun I => by
    rw [hcoe, ← map_sub, ← Finset.sum_sub_distrib]
    simp only [← sub_mul]
    rw [map_sum]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hε.le (by linarith)) fun i _ => ?_) hεB
    exact norm_coeff_mul_le _ _ hε.le (by linarith) (htail i) (hQB i) I
  refine ResidualIndependence.PivotBasisDehomogenization.isReduction_of_norm_coeff_sub_lt_one hR (fun I => ?_) (fun I => ?_)
  · have e : MvPowerSeries.coeff I ((∑ i, tq i * Q i : MvPolynomial σ E) : MvPowerSeries σ E) =
        MvPowerSeries.coeff I g - (MvPowerSeries.coeff I g - MvPowerSeries.coeff I
          ((∑ i, tq i * Q i : MvPolynomial σ E) : MvPowerSeries σ E)) := by ring
    rw [e]
    refine (norm_sub_le_max _ _).trans (max_le (hI I) (hD I).le)
  · rw [← norm_neg, neg_sub]; exact hD I

theorem isReduction_rename_finCast {m m' : ℕ} (h : m = m') (Q : MvPolynomial (Fin m) E) (Gb : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E))
    (hR : Desingularization.NonarchimedeanAnalysis.IsReduction (Q : MvPowerSeries (Fin m) E) Gb) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((MvPolynomial.rename (Fin.cast h) Q : MvPolynomial (Fin m') E) : MvPowerSeries (Fin m') E)
      (MvPolynomial.rename (Fin.cast h) Gb) := by
  subst h
  have hc : (Fin.cast (rfl : m = m)) = id := funext fun a => Fin.ext rfl
  rw [hc, MvPolynomial.rename_id, MvPolynomial.rename_id]
  exact hR

lemma isRestricted_coe (Q : MvPolynomial σ E) : Desingularization.NonarchimedeanAnalysis.IsRestricted (Q : MvPowerSeries σ E) := by
  classical
  intro δ hδ
  refine (Q.support.finite_toSet).subset fun I hI => ?_
  have h1 : δ ≤ ‖MvPowerSeries.coeff I (Q : MvPowerSeries σ E)‖ := hI
  rw [MvPolynomial.coeff_coe] at h1
  rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
  intro h0; rw [h0, norm_zero] at h1; linarith

end
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.IntegralSeriesReduction

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.PowerSeriesHomomorphisms Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.AdditivePolynomials.PivotBasis

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

set_option maxHeartbeats 2000000 in
theorem existsBoundedDegreeLiftOfReducedIdeal [CharP k p] : ExistsBoundedDegreeLiftOfReducedIdeal k p := by
  classical
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y he hjs hjn hDk F Δ hO hW B K₂ θ aK haK hB hcl hsep hK₂ hkap
    haK2 AK hAK
  haveI hCP : CharP P p := charPBigField k p K P v G η n t s e' j hj hη hF hsj Y
  haveI hCK : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI hCK' : CharP Y.T.K' p := WeightedFrameDistance.charP_of_ringHom p Y.T.K'.subtype
  haveI hCkst : CharP Y.T.an.kst p := RingHom.charP Y.T.an.kst.subtype Subtype.val_injective p
  have he'' : Δ.Fr.e'' = 0 := by
    rw [Δ.e''_eq]; exact (numVarPBasisEq k p K P v G η n t s e' j hj hη hF hsj Y hjs hjn).trans he
  have hal : ∀ c : Y.T.an.kst, ((Δ.Fr.al c : Y.T.K') : P) = η (c : K) := by
    have hadd : ∀ a b : P, ‖a + b‖₊ ≤ max ‖a‖₊ ‖b‖₊ := fun a b => by
      rw [← NNReal.coe_le_coe, NNReal.coe_max]
      simpa using IsUltrametricDist.norm_add_le_max a b
    let ρ : NNReal := ⟨max Y.T.an.ρ0 0, le_max_right _ _⟩
    have hρ : ρ < 1 := by rw [← NNReal.coe_lt_coe]; exact max_lt Y.T.an.ρ0_lt one_pos
    have h1 : ∀ g, ‖(Y.T.K'.subtype.comp Δ.Fr.al) g‖₊ ≤ 1 := fun g => by
      rw [← NNReal.coe_le_coe]
      show ‖((Δ.Fr.al g : Y.T.K') : P)‖ ≤ 1
      rw [Δ.al_eq]; exact Y.T.an.al_le g
    have h2 : ∀ g, ‖(η.toRingHom.comp Y.T.an.kst.subtype) g‖₊ ≤ 1 := fun g => by
      rw [← NNReal.coe_le_coe]
      show ‖η.toRingHom (g : K)‖ ≤ 1
      by_cases hg : (g : K) = 0
      · rw [hg, map_zero, norm_zero]; exact zero_le_one
      · rw [Y.T.an.triv _ g.2 hg]
    have h3 : ∀ g, ‖(Y.T.K'.subtype.comp Δ.Fr.al) g - (η.toRingHom.comp Y.T.an.kst.subtype) g‖₊ ≤ ρ := fun g => by
      rw [← NNReal.coe_le_coe]
      show ‖((Δ.Fr.al g : Y.T.K') : P) - η.toRingHom (g : K)‖ ≤ max Y.T.an.ρ0 0
      rw [norm_sub_rev, Δ.al_eq]; exact (Y.T.an.al_lnk g).trans (le_max_left _ _)
    have h4 : ∀ i, (Y.T.K'.subtype.comp Δ.Fr.al) (Sum.elim Δ.Fr.s0 Δ.Fr.ss i) =
        (η.toRingHom.comp Y.T.an.kst.subtype) (Sum.elim Δ.Fr.s0 Δ.Fr.ss i) := by
      intro i
      cases i with
      | inl i =>
        have hs : Δ.Fr.s0 i = Y.T.an.s0 (Fin.cast Δ.e0_eq i) := by
          have := Δ.s0_eq (Fin.cast Δ.e0_eq i)
          rwa [show Fin.cast Δ.e0_eq.symm (Fin.cast Δ.e0_eq i) = i from Fin.ext rfl] at this
        show ((Δ.Fr.al (Δ.Fr.s0 i) : Y.T.K') : P) = η.toRingHom (Δ.Fr.s0 i : K)
        rw [Δ.al_eq, hs, Y.T.an.al_s0]
      | inr b => exact (Fin.cast he'' b).elim0
    have key := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.ringHomEqOfUltrametricNormCloseOnPBasis p Y.T.an.kst P (Sum.elim Δ.Fr.s0 Δ.Fr.ss) Δ.Fr.pbst
      (fun y => ‖y‖₊) hadd (fun a b => (nnnorm_mul a b).le) (fun a => (nnnorm_pow a p).le)
      (fun a h => nnnorm_eq_zero.1 h) _ _ ρ hρ h1 h2 h3 h4
    intro c; exact RingHom.congr_fun key c
  have halK : ∀ c : Y.T.an.kst, Δ.Fr.al c ∈ K₂ := fun c => by
    obtain ⟨y, hy, hyη⟩ := hkap (c : K) (by have h := Y.T.an.kst_le_kap c.2; rwa [Y.T.kapG] at h)
    have : y = Δ.Fr.al c := Subtype.ext (hyη.trans (hal c).symm)
    exact this ▸ hy
  let al₂ : Y.T.an.kst →+* K₂ := Δ.Fr.al.codRestrict K₂ halK
  let kYH : MvPowerSeries (Fin Δ.Fr.m ⊕ Fin Δ.Fr.M1) Y.T.K' →+* MvPowerSeries (Fin Δ.Fr.m) Y.T.K' :=
    { toFun := restrictYZero, map_one' := ResidualIndependence.WeightedTateMembership.restrictYZero_one, map_mul' := ResidualIndependence.WeightedTateMembership.restrictYZero_mul,
      map_zero' := FrameEvaluation.restrictYZero_zero, map_add' := ResidualIndependence.WeightedTateMembership.restrictYZero_add }
  have hkA : kYH.comp Δ.Fr.alT = MvPowerSeries.C.comp Δ.Fr.al := by
    obtain ⟨r, hr1, hr⟩ := Δ.Fr.alT_cong 1 0 le_rfl le_rfl zero_lt_one (by simpa using Δ.Fr.ρ_lt)
    refine ResidualIndependence.IntegralSeriesReduction.ringHom_eq_of_isPBasis_of_norm_coeff_sub_le (p := p) (Sum.elim Δ.Fr.s0 Δ.Fr.ss) Δ.Fr.pbst _ _ (fun c I => ?_) (fun c I => ?_) hr1
      (fun c I => ?_) (fun i => ?_)
    · show ‖MvPowerSeries.coeff I (restrictYZero (Δ.Fr.alT c))‖ ≤ 1
      rw [ResidualIndependence.WeightedTateMembership.coeff_restrictYZero]; exact Δ.Fr.alT_le c _
    · show ‖MvPowerSeries.coeff I (MvPowerSeries.C (Δ.Fr.al c))‖ ≤ 1
      rw [MvPowerSeries.coeff_C]; split_ifs
      · show ‖((Δ.Fr.al c : Y.T.K') : P)‖ ≤ 1
        rw [Δ.al_eq]; exact Y.T.an.al_le c
      · rw [norm_zero]; exact zero_le_one
    · show ‖MvPowerSeries.coeff I (restrictYZero (Δ.Fr.alT c) - MvPowerSeries.C (Δ.Fr.al c))‖ ≤ r
      have := hr c (ResidualIndependence.WeightedTateMembership.inlMultiIndex I)
      change ‖_‖ * 1 ^ ResidualIndependence.WeightedTateMembership.degreeX (ResidualIndependence.WeightedTateMembership.inlMultiIndex I) * 0 ^ ResidualIndependence.WeightedTateMembership.degreeY (ResidualIndependence.WeightedTateMembership.inlMultiIndex I) ≤ r at this
      rw [one_pow, mul_one, ResidualIndependence.WeightedTateMembership.degreeY_inlMultiIndex, pow_zero, mul_one] at this
      rw [← FrameEvaluation.restrictYZero_C (M1 := Δ.Fr.M1), ← ResidualIndependence.WeightedTateMembership.restrictYZero_sub, ResidualIndependence.WeightedTateMembership.coeff_restrictYZero]
      exact this
    · cases i with
      | inl i =>
        show restrictYZero (Δ.Fr.alT (Δ.Fr.s0 i)) = MvPowerSeries.C (Δ.Fr.al (Δ.Fr.s0 i))
        rw [Δ.Fr.alT_s0, FrameEvaluation.restrictYZero_C]
      | inr b => exact (Fin.cast he'' b).elim0
  let Lf : Fin Δ.Fr.m ⊕ Fin Δ.Fr.M1 → MvPolynomial (Fin Δ.Fr.m) Y.T.K' :=
    Sum.elim (fun l => ∑ l', MvPolynomial.C (Δ.Fr.M⁻¹ l l') * ResidualIndependence.PivotBasisDehomogenization.dehomogVar l')
      (fun r => ∑ l, MvPolynomial.C (Δ.Fr.a r l) * ∑ l', MvPolynomial.C (Δ.Fr.M⁻¹ l l') * ResidualIndependence.PivotBasisDehomogenization.dehomogVar l')
  let cR : MvPolynomial (Fin Δ.Fr.m) Y.T.K' →+* MvPowerSeries (Fin Δ.Fr.m) Y.T.K' :=
    MvPolynomial.coeToMvPowerSeries.ringHom
  have hkC : ∀ c, kYH (MvPowerSeries.C c) = MvPowerSeries.C c := fun c => FrameEvaluation.restrictYZero_C c
  have hcC : ∀ c, cR (MvPolynomial.C c) = MvPowerSeries.C c := fun c => MvPolynomial.coe_C c
  have hcX : ∀ l, cR (ResidualIndependence.PivotBasisDehomogenization.dehomogVar l) = frameCoord l := fun l => ResidualIndependence.PivotBasisDehomogenization.coe_dehomogVar l
  have hkX : ∀ l, kYH (frameCoordInl l) = frameCoord l := fun l => by
    show restrictYZero (frameCoordInl l) = frameCoord l
    unfold frameCoordInl frameCoord; split_ifs
    · exact ResidualIndependence.WeightedTateMembership.restrictYZero_one
    · exact ResidualIndependence.WeightedTateMembership.restrictYZero_X_inl l
  have hkY : ∀ r, kYH (MvPowerSeries.X (Sum.inr r)) = 0 := fun r => by
    change restrictYZero (MvPowerSeries.X (Sum.inr r) : MvPowerSeries (Fin Δ.Fr.m ⊕ Fin Δ.Fr.M1) Y.T.K') = 0
    ext J
    rw [ResidualIndependence.WeightedTateMembership.coeff_restrictYZero, MvPowerSeries.coeff_X, map_zero, if_neg]
    intro h
    have := congrArg (fun f => f (Sum.inr r)) h
    simp [ResidualIndependence.WeightedTateMembership.inlMultiIndex_apply_inr] at this
  have hLf : ∀ q, cR (Lf q) = kYH (frameLinearForms Δ.Fr.M Δ.Fr.a q) := by
    intro q
    cases q with
    | inl l =>
      simp only [Lf, frameLinearForms, Sum.elim_inl, map_sum, map_mul, hkC, hcC, hcX, hkX]
    | inr r =>
      simp only [Lf, frameLinearForms, Sum.elim_inr, map_add, map_sum, map_mul, hkC, hcC, hcX, hkX, hkY, zero_add]
  let PF : Fin Δ.Fr.nf → MvPolynomial (Fin Δ.Fr.m) Y.T.K' := fun i =>
    MvPolynomial.eval₂ (MvPolynomial.C.comp Δ.Fr.al) Lf (Δ.Fr.f i)
  have hPF : ∀ i, cR (PF i) = Δ.Fr.relationsAtZero i := fun i => by
    change _ = kYH (MvPolynomial.eval₂ Δ.Fr.alT (frameLinearForms Δ.Fr.M Δ.Fr.a) (Δ.Fr.f i))
    rw [MvPolynomial.eval₂_comp_left cR, MvPolynomial.eval₂_comp_left kYH, hkA]
    have e1 : cR.comp (MvPolynomial.C.comp Δ.Fr.al) = MvPowerSeries.C.comp Δ.Fr.al :=
      RingHom.ext fun c => hcC _
    have e2 : (⇑cR ∘ Lf) = (⇑kYH ∘ frameLinearForms Δ.Fr.M Δ.Fr.a) := funext hLf
    rw [e1, e2]
  obtain ⟨d, Gbs, β, hGbs, -, hsp⟩ := ResidualIndependence.PivotBasisDehomogenization.exists_pivotBasis_reducedIdeal Δ.Fr Δ.Ibar_eq
  let Qg : Option (Fin Δ.Fr.nf) → MvPolynomial (Fin Δ.Fr.m) Y.T.K' := fun o =>
    o.elim (MvPolynomial.X ⟨0, Δ.Fr.m_pos⟩ - 1) PF
  have hlift : ∀ s, ∃ tq : Option (Fin Δ.Fr.nf) → MvPolynomial (Fin Δ.Fr.m) Y.T.K',
      Desingularization.NonarchimedeanAnalysis.IsReduction ((∑ o, tq o * Qg o : MvPolynomial (Fin Δ.Fr.m) Y.T.K') : MvPowerSeries (Fin Δ.Fr.m) Y.T.K') (Gbs s) := by
    intro s
    obtain ⟨-, g, hgI, -, hgF, hgRed⟩ := (Δ.Ibar_eq (Gbs s)).1 (hGbs s)
    obtain ⟨q, q0, hq, hq0, hgq⟩ := hgF
    let qq : Option (Fin Δ.Fr.nf) → MvPowerSeries (Fin Δ.Fr.m) Y.T.K' := fun o => o.elim q0 q
    have e1 : qq none * ((Qg none : MvPolynomial (Fin Δ.Fr.m) Y.T.K') : MvPowerSeries (Fin Δ.Fr.m) Y.T.K') =
        q0 * (MvPowerSeries.X ⟨0, Δ.Fr.m_pos⟩ - 1) := by
      rw [show qq none = q0 from rfl,
        show Qg none = (MvPolynomial.X ⟨0, Δ.Fr.m_pos⟩ - 1 : MvPolynomial (Fin Δ.Fr.m) Y.T.K') from rfl,
        ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
    have e2 : ∀ i, qq (some i) * ((Qg (some i) : MvPolynomial (Fin Δ.Fr.m) Y.T.K') :
        MvPowerSeries (Fin Δ.Fr.m) Y.T.K') = q i * Δ.Fr.relationsAtZero i := fun i => by
      rw [show qq (some i) = q i from rfl, show Qg (some i) = PF i from rfl, ← hPF i,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply]
    have hg : ∑ o, qq o * ((Qg o : MvPolynomial (Fin Δ.Fr.m) Y.T.K') : MvPowerSeries (Fin Δ.Fr.m) Y.T.K') =
        ∑ i, q i * Δ.Fr.relationsAtZero i + q0 * (MvPowerSeries.X ⟨0, Δ.Fr.m_pos⟩ - 1) := by
      rw [Fintype.sum_option, e1, Finset.sum_congr rfl fun i _ => e2 i, add_comm]
    have hg' := hgq.trans hg.symm
    rw [hg'] at hgI hgRed
    exact ResidualIndependence.IntegralSeriesReduction.exists_polynomial_multipliers_isReduction Qg qq (fun o => match o with | none => hq0 | some i => hq i) hgI hgRed
  choose tq htq using hlift
  have hMpos : 0 < F.M := Δ.em ▸ Δ.Fr.m_pos
  let X0F : Fin F.M := ⟨0, hMpos⟩
  let ι₂ : K₂ →+* P := Y.T.K'.subtype.comp K₂.subtype
  let y : Fin F.M → P := fun l => η (F.h l)
  let evy : MvPolynomial (Fin F.M) K₂ →+* P := MvPolynomial.eval₂Hom ι₂ y
  let aK₂ : Matrix (Fin F.M1) (Fin F.M) K₂ := fun r l => ⟨aK r l, haK2 r l⟩
  let Lt : Fin F.M ⊕ Fin F.M1 → MvPolynomial (Fin F.M) K₂ :=
    Sum.elim (fun l => MvPolynomial.X l) (fun r => ∑ l, MvPolynomial.C (aK₂ r l) * MvPolynomial.X l)
  let Rt : Option (Fin Δ.Fr.nf) → MvPolynomial (Fin F.M) K₂ := fun o =>
    o.elim (MvPolynomial.X X0F - 1)
      (fun i => MvPolynomial.eval₂ (MvPolynomial.C.comp al₂) Lt (F.f (Fin.cast Δ.nf_eq i)))
  have hh0 : F.h X0F = 1 := by
    obtain ⟨a, ha, h1⟩ := F.one
    have : a = X0F := Fin.ext ha
    rw [← this]; exact h1
  have hevLt : ∀ q, evy (Lt q) = η (Sum.elim F.h F.h1 q) := by
    intro q
    cases q with
    | inl l => exact MvPolynomial.eval₂Hom_X' _ _ _
    | inr r =>
      show evy (∑ l, MvPolynomial.C (aK₂ r l) * MvPolynomial.X l) = η (F.h1 r)
      rw [F.a_eq r, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
      show (aK r l : P) * _ = _
      rw [haK r l]
  have hRt0 : ∀ o, evy (Rt o) = 0 := by
    intro o
    cases o with
    | none =>
      show evy (MvPolynomial.X X0F - 1) = 0
      rw [map_sub, map_one, MvPolynomial.eval₂Hom_X']
      show η (F.h X0F) - 1 = 0
      rw [hh0, map_one, sub_self]
    | some i =>
      show evy (MvPolynomial.eval₂ (MvPolynomial.C.comp al₂) Lt (F.f (Fin.cast Δ.nf_eq i))) = 0
      rw [MvPolynomial.eval₂_comp_left evy]
      have e1 : evy.comp (MvPolynomial.C.comp al₂) = η.toRingHom.comp Y.T.an.kst.subtype :=
        RingHom.ext fun c => by
          show evy (MvPolynomial.C (al₂ c)) = η (c : K)
          rw [MvPolynomial.eval₂Hom_C]
          exact hal c
      have e2 : (⇑evy ∘ Lt) = ⇑η.toRingHom ∘ Sum.elim F.h F.h1 := funext hevLt
      rw [e1, e2, ← MvPolynomial.eval₂_comp_left, (F.f_ker _).2 (Ideal.subset_span ⟨_, rfl⟩), map_zero]
  have hAKM : ∀ a b, AK (Fin.cast Δ.em a) (Fin.cast Δ.em b) = Δ.Fr.M a b := fun a b =>
    Subtype.ext ((hAK _ _).trans (Δ.M_eq a b).symm)
  have hAK0 : ∀ l, AK X0F l = if l = X0F then 1 else 0 := by
    intro l
    split_ifs with hl
    · subst hl
      have := hAKM ⟨0, Δ.Fr.m_pos⟩ ⟨0, Δ.Fr.m_pos⟩
      rw [Δ.Fr.M00] at this
      exact this
    · have hlt : X0F < l := Fin.lt_iff_val_lt_val.2 (Nat.pos_of_ne_zero fun h => hl (Fin.ext h))
      exact Subtype.ext ((hAK _ _).trans (F.tri _ _ hlt))
  let vF : Fin Δ.Fr.m → MvPolynomial (Fin F.M) Y.T.K' := fun a =>
    ∑ l, MvPolynomial.C (AK (Fin.cast Δ.em a) l) * ResidualIndependence.PivotBasisDehomogenization.dehomogVar l
  have hΦ : ∀ Q, ResidualIndependence.PivotBasisDehomogenization.dehomogenize (linearSubst AK (MvPolynomial.rename (Fin.cast Δ.em) Q)) = MvPolynomial.aeval vF Q :=
    fun Q => by rw [ResidualIndependence.PivotBasisDehomogenization.dehomogenize_linearSubst, MvPolynomial.aeval_rename]; rfl
  have hXcp0 : (ResidualIndependence.PivotBasisDehomogenization.dehomogVar X0F : MvPolynomial (Fin F.M) Y.T.K') = 1 := by
    unfold ResidualIndependence.PivotBasisDehomogenization.dehomogVar; rw [if_pos rfl]
  have hvF0 : vF ⟨0, Δ.Fr.m_pos⟩ = 1 := by
    show ∑ l, MvPolynomial.C (AK X0F l) * ResidualIndependence.PivotBasisDehomogenization.dehomogVar l = 1
    rw [Finset.sum_eq_single X0F (fun b _ hb => by rw [hAK0, if_neg hb, map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), hAK0, if_pos rfl, map_one, one_mul, hXcp0]
  have hvX : ∀ l, MvPolynomial.aeval vF (ResidualIndependence.PivotBasisDehomogenization.dehomogVar l : MvPolynomial (Fin Δ.Fr.m) Y.T.K') = vF l := fun l => by
    unfold ResidualIndependence.PivotBasisDehomogenization.dehomogVar; split_ifs with hl
    · rw [map_one, show l = ⟨0, Δ.Fr.m_pos⟩ from Fin.ext hl, hvF0]
    · rw [MvPolynomial.aeval_X]
  have hdet : IsUnit Δ.Fr.M.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_of_lowerTriangular _ (fun i j hij => Δ.Fr.tri _ _ hij)]
    exact Finset.prod_ne_zero_iff.2 fun a _ => (Δ.Fr.diag a).2
  have hinv : Δ.Fr.M⁻¹ * Δ.Fr.M = 1 := Matrix.nonsing_inv_mul _ hdet
  have hcomb : ∀ w : Fin Δ.Fr.m → Y.T.K', MvPolynomial.aeval vF (∑ l', MvPolynomial.C (w l') * ResidualIndependence.PivotBasisDehomogenization.dehomogVar l') =
      ∑ b, MvPolynomial.C (∑ l', w l' * Δ.Fr.M l' (Fin.cast Δ.em.symm b)) * ResidualIndependence.PivotBasisDehomogenization.dehomogVar b := by
    intro w
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hvX, vF, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l' _ => ?_
    have hb : Fin.cast Δ.em (Fin.cast Δ.em.symm b) = b := Fin.ext rfl
    rw [← hAKM l' (Fin.cast Δ.em.symm b), hb]; ring
  have hinl : ∀ l, MvPolynomial.aeval vF (Lf (Sum.inl l)) = ResidualIndependence.PivotBasisDehomogenization.dehomogVar (Fin.cast Δ.em l) := by
    intro l
    show MvPolynomial.aeval vF (∑ l', MvPolynomial.C (Δ.Fr.M⁻¹ l l') * ResidualIndependence.PivotBasisDehomogenization.dehomogVar l') = _
    rw [hcomb]
    have hc : ∀ b, ∑ l', Δ.Fr.M⁻¹ l l' * Δ.Fr.M l' (Fin.cast Δ.em.symm b) =
        if b = Fin.cast Δ.em l then 1 else 0 := by
      intro b
      have := congrFun (congrFun hinv l) (Fin.cast Δ.em.symm b)
      rw [Matrix.mul_apply] at this
      rw [this, Matrix.one_apply]
      by_cases hb : b = Fin.cast Δ.em l
      · rw [if_pos hb, if_pos (by rw [hb]; exact Fin.ext rfl)]
      · rw [if_neg hb, if_neg (fun h => hb (by rw [h]; exact Fin.ext rfl))]
    simp only [hc]
    rw [Finset.sum_eq_single (Fin.cast Δ.em l) (fun b _ hb => by rw [if_neg hb, map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, map_one, one_mul]
  have hinr : ∀ r, MvPolynomial.aeval vF (Lf (Sum.inr r)) =
      ∑ l, MvPolynomial.C (Δ.Fr.a r l) * ResidualIndependence.PivotBasisDehomogenization.dehomogVar (Fin.cast Δ.em l) := by
    intro r
    show MvPolynomial.aeval vF (∑ l, MvPolynomial.C (Δ.Fr.a r l) * Lf (Sum.inl l)) = _
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hinl]
  have hev1C : ∀ c : Y.T.K', ResidualIndependence.PivotBasisDehomogenization.dehomogenize (MvPolynomial.C c : MvPolynomial (Fin F.M) Y.T.K') = MvPolynomial.C c :=
    fun c => by rw [ResidualIndependence.PivotBasisDehomogenization.dehomogenize, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hev1X : ∀ l, ResidualIndependence.PivotBasisDehomogenization.dehomogenize (MvPolynomial.X l : MvPolynomial (Fin F.M) Y.T.K') = ResidualIndependence.PivotBasisDehomogenization.dehomogVar l :=
    fun l => by rw [ResidualIndependence.PivotBasisDehomogenization.dehomogenize, MvPolynomial.aeval_X]
  have hEV : ∀ o, ResidualIndependence.PivotBasisDehomogenization.dehomogenize (linearSubst AK (MvPolynomial.rename (Fin.cast Δ.em) (Qg o))) =
      ResidualIndependence.PivotBasisDehomogenization.dehomogenize (MvPolynomial.map K₂.subtype (Rt o)) := by
    intro o
    rw [hΦ]
    cases o with
    | none =>
      rw [show Qg none = (MvPolynomial.X ⟨0, Δ.Fr.m_pos⟩ - 1 : MvPolynomial (Fin Δ.Fr.m) Y.T.K') from rfl,
        show Rt none = (MvPolynomial.X X0F - 1 : MvPolynomial (Fin F.M) K₂) from rfl]
      rw [map_sub, map_one, MvPolynomial.aeval_X, hvF0, map_sub, map_one, MvPolynomial.map_X, map_sub, map_one,
        hev1X, hXcp0]
    | some i =>
      rw [show Qg (some i) = MvPolynomial.eval₂ (MvPolynomial.C.comp Δ.Fr.al) Lf (Δ.Fr.f i) from rfl,
        show Rt (some i) = MvPolynomial.eval₂ (MvPolynomial.C.comp al₂) Lt (F.f (Fin.cast Δ.nf_eq i)) from rfl]
      have l1 := MvPolynomial.eval₂_comp_left (MvPolynomial.aeval vF).toRingHom (MvPolynomial.C.comp Δ.Fr.al) Lf
        (Δ.Fr.f i)
      let ev' : MvPolynomial (Fin F.M) K₂ →+* MvPolynomial (Fin F.M) Y.T.K' :=
        (ResidualIndependence.PivotBasisDehomogenization.dehomogenize (H := Y.T.K') (m := F.M)).toRingHom.comp (MvPolynomial.map K₂.subtype)
      have l2 := MvPolynomial.eval₂_comp_left ev' (MvPolynomial.C.comp al₂) Lt (F.f (Fin.cast Δ.nf_eq i))
      refine l1.trans (Eq.trans ?_ l2.symm)
      have e1 : (MvPolynomial.aeval vF).toRingHom.comp (MvPolynomial.C.comp Δ.Fr.al) =
          MvPolynomial.C.comp Δ.Fr.al := RingHom.ext fun c => by
        show MvPolynomial.aeval vF (MvPolynomial.C (Δ.Fr.al c)) = _
        rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]; rfl
      have e2 : ev'.comp (MvPolynomial.C.comp al₂) = MvPolynomial.C.comp Δ.Fr.al := RingHom.ext fun c => by
        show ResidualIndependence.PivotBasisDehomogenization.dehomogenize (MvPolynomial.map K₂.subtype (MvPolynomial.C (al₂ c))) = _
        rw [MvPolynomial.map_C, hev1C]; rfl
      rw [e1, e2, Δ.f_eq i, MvPolynomial.eval₂_rename]
      congr 1
      funext q
      cases q with
      | inl l =>
        show MvPolynomial.aeval vF (Lf (Sum.inl (Fin.cast Δ.em.symm l))) =
          ResidualIndependence.PivotBasisDehomogenization.dehomogenize (MvPolynomial.map K₂.subtype (MvPolynomial.X l))
        rw [hinl, MvPolynomial.map_X, hev1X]
        exact congrArg _ (Fin.ext rfl)
      | inr r =>
        show MvPolynomial.aeval vF (Lf (Sum.inr (Fin.cast Δ.M1_eq.symm r))) =
          ResidualIndependence.PivotBasisDehomogenization.dehomogenize (MvPolynomial.map K₂.subtype (∑ l, MvPolynomial.C (aK₂ r l) * MvPolynomial.X l))
        rw [hinr]
        simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, hev1C, hev1X]
        refine Fintype.sum_equiv (finCongr Δ.em) _ _ fun l => ?_
        have ha : Δ.Fr.a (Fin.cast Δ.M1_eq.symm r) l = aK r (Fin.cast Δ.em l) := by
          apply Subtype.ext
          rw [Δ.a_eq, haK]
          rfl
        rw [ha]; rfl
  have hS1 : ∀ o, ∃ e : MvPolynomial (Fin F.M) Y.T.K', linearSubst AK (MvPolynomial.rename (Fin.cast Δ.em) (Qg o)) =
      MvPolynomial.map K₂.subtype (Rt o) + e * (MvPolynomial.X X0F - 1) := by
    intro o
    obtain ⟨Q1, hQ1⟩ := ResidualIndependence.PivotBasisDehomogenization.exists_sub_dehomogenize_eq_mul_X_zero_sub_one hMpos (linearSubst AK (MvPolynomial.rename (Fin.cast Δ.em) (Qg o)))
    obtain ⟨Q2, hQ2⟩ := ResidualIndependence.PivotBasisDehomogenization.exists_sub_dehomogenize_eq_mul_X_zero_sub_one hMpos (MvPolynomial.map K₂.subtype (Rt o))
    refine ⟨Q1 - Q2, ?_⟩
    rw [sub_mul, ← hQ1, ← hQ2, hEV o]; ring
  choose eo heo using hS1
  let degA : Fin d → Option (Fin Δ.Fr.nf) → ℕ := fun s o =>
    ((linearSubst AK (MvPolynomial.rename (Fin.cast Δ.em) (tq s o))).totalDegree + (Rt o).totalDegree) +
    ((linearSubst AK (MvPolynomial.rename (Fin.cast Δ.em) (tq s o)) * eo o).totalDegree +
      (MvPolynomial.X X0F - 1 : MvPolynomial (Fin F.M) K₂).totalDegree)
  let N : ℕ := ∑ s, ∑ o, degA s o
  have hN : ∀ s o, degA s o ≤ N := fun s o =>
    (Finset.single_le_sum (f := fun o => degA s o) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans
      (Finset.single_le_sum (f := fun s => ∑ o, degA s o) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
  let I₂ : Set (MvPolynomial (Fin F.M) K₂) := {Q | Q.totalDegree ≤ N ∧ evy Q = 0}
  have hterm : ∀ (r : MvPolynomial (Fin F.M) Y.T.K') (V : MvPolynomial (Fin F.M) K₂), evy V = 0 →
      r.totalDegree + V.totalDegree ≤ N →
      r * MvPolynomial.map K₂.subtype V ∈ Submodule.span Y.T.K' (MvPolynomial.map K₂.subtype '' I₂) := by
    intro r V hV hdeg
    rw [r.as_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun α hα => ?_
    have e : MvPolynomial.monomial α (r.coeff α) * MvPolynomial.map K₂.subtype V =
        r.coeff α • MvPolynomial.map K₂.subtype (MvPolynomial.monomial α (1 : K₂) * V : MvPolynomial (Fin F.M) K₂) := by
      rw [map_mul, MvPolynomial.map_monomial, map_one, MvPolynomial.smul_eq_C_mul, ← mul_assoc,
        MvPolynomial.C_mul_monomial, mul_one]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨?_, ?_⟩, rfl⟩)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
      have := MvPolynomial.le_totalDegree hα
      omega
    · rw [map_mul, hV, mul_zero]
  refine ⟨I₂, ⟨N, fun Q hQ => hQ.1⟩, ?_, ?_⟩
  · have hbasis : ∀ s, MvPolynomial.rename (Fin.cast Δ.em) (Gbs s) ∈
        frameReduction AK (MvPolynomial.map K₂.subtype '' I₂) := by
      intro s
      refine ⟨MvPolynomial.rename (Fin.cast Δ.em) (∑ o, tq s o * Qg o), ?_,
        ResidualIndependence.IntegralSeriesReduction.isReduction_rename_finCast Δ.em _ _ (htq s)⟩
      rw [map_sum, map_sum]
      refine Submodule.sum_mem _ fun o _ => ?_
      rw [map_mul, map_mul, heo o, mul_add, ← mul_assoc]
      have hd := hN s o
      refine Submodule.add_mem _ (hterm _ _ (hRt0 o) (le_trans (Nat.le_add_right _ _) hd)) ?_
      have h := hterm (linearSubst AK (MvPolynomial.rename (Fin.cast Δ.em) (tq s o)) * eo o) (MvPolynomial.X X0F - 1)
        (hRt0 none) (le_trans (Nat.le_add_left _ _) hd)
      rwa [map_sub, map_one, MvPolynomial.map_X] at h
    intro Gb hGb
    apply GroupAlgebraFrameReduction.mem_frameReduction_of_mem_span
    rw [hsp Gb hGb, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hbasis s))
  · intro Gb hGb hdeg
    obtain ⟨G0, hGs, hGR⟩ := hGb
    let evK : MvPolynomial (Fin F.M) Y.T.K' →+* P := MvPolynomial.eval₂Hom Y.T.K'.subtype y
    have hspan : ∀ Q ∈ Submodule.span Y.T.K' (MvPolynomial.map K₂.subtype '' I₂), evK Q = 0 := by
      intro Q hQ
      induction hQ using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨V, hV, rfl⟩ := hx
        show MvPolynomial.eval₂ Y.T.K'.subtype y (MvPolynomial.map K₂.subtype V) = 0
        rw [MvPolynomial.eval₂_map]; exact hV.2
      | zero => exact map_zero _
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul c a _ ha => rw [MvPolynomial.smul_eq_C_mul, map_mul, ha, mul_zero]
    have hcomp : evK.comp (linearSubst AK).toRingHom = MvPolynomial.eval₂Hom Y.T.K'.subtype F.x := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun a => ?_)
      · show evK (linearSubst AK (MvPolynomial.C c)) = _
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
        simp only [evK, MvPolynomial.eval₂Hom_C]
      · show evK (linearSubst AK (MvPolynomial.X a)) = _
        rw [linearSubst_X, MvPolynomial.eval₂Hom_X', F.x_eq a, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
        show (AK a l : P) * _ = _
        rw [hAK a l]
    have hxG : MvPolynomial.eval₂ Y.T.K'.subtype F.x G0 = 0 := by
      have h1 := hspan _ hGs
      have h2 := congrArg (fun f : MvPolynomial (Fin F.M) Y.T.K' →+* P => f G0) hcomp
      simp only [RingHom.comp_apply] at h2
      rw [← MvPolynomial.coe_eval₂Hom, ← h2]
      exact h1
    have hnorm := Δ.normal ((MvPolynomial.rename (Fin.cast Δ.em.symm) G0 : MvPolynomial (Fin Δ.Fr.m) Y.T.K') :
        MvPowerSeries (Fin Δ.Fr.m) Y.T.K') (ResidualIndependence.IntegralSeriesReduction.isRestricted_coe _) (by
      show Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => F.x (Fin.cast Δ.em l))
        (MvPowerSeries.map (algebraMap Y.T.K' P) ((MvPolynomial.rename (Fin.cast Δ.em.symm) G0 :
          MvPolynomial (Fin Δ.Fr.m) Y.T.K') : MvPowerSeries (Fin Δ.Fr.m) Y.T.K')) = 0
      rw [Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.evalTsum_map_coe_eq_aeval, MvPolynomial.aeval_rename, MvPolynomial.aeval_def]
      have hf : (fun l => F.x (Fin.cast Δ.em l)) ∘ Fin.cast Δ.em.symm = F.x :=
        funext fun b => congrArg F.x (Fin.ext rfl)
      rw [hf]
      exact hxG)
    have hR' := ResidualIndependence.IntegralSeriesReduction.isReduction_rename_finCast Δ.em.symm G0 Gb hGR
    have hI : CoeffNormLeOne ((MvPolynomial.rename (Fin.cast Δ.em.symm) G0 : MvPolynomial (Fin Δ.Fr.m) Y.T.K') :
        MvPowerSeries (Fin Δ.Fr.m) Y.T.K') := by
      intro I
      obtain ⟨a, ha, -⟩ := hR' I
      rw [← ha]; exact mem_normValuationSubring_iff.1 a.2
    have hmem : MvPolynomial.rename (Fin.cast Δ.em.symm) Gb ∈ Δ.Fr.Ibar :=
      (Δ.Ibar_eq _).2 ⟨(MvPolynomial.totalDegree_rename_le _ _).trans hdeg, _, hI, ResidualIndependence.IntegralSeriesReduction.isRestricted_coe _,
        hnorm, hR'⟩
    refine ⟨_, hmem, ?_⟩
    rw [MvPolynomial.rename_rename]
    have : Fin.cast Δ.em ∘ Fin.cast Δ.em.symm = id := funext fun b => Fin.ext rfl
    rw [this, MvPolynomial.rename_id]; rfl

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
