import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallInvariance
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionLocalUniformization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GroupLawSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.PureTranscendentalExtensions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree
import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionBallInvariance
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PushedValuationIsInvariant
universe u

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {σ σ' : Type}

lemma apply_eq_C_mul_one_add_X_inl (τ₁ : PowerSeriesHom k L σ) (τ₂ : L → MvPowerSeries σ' L) (g : L) (a : σ) (h2 : τ₂ g = C g)
    (h1 : τ₁ g = C g * (1 + X a)) : compExpansion τ₁ τ₂ g = C g * (1 + X (Sum.inl a)) := by
  classical
  ext d
  obtain ⟨⟨a', b'⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective d
  rw [coeff_compExpansion, h2, coeff_C]
  simp only [coeff_C_mul, map_add, coeff_one, coeff_X, sumFinsuppEquivProdFinsupp_symm_eq_zero_iff, sumFinsuppEquivProdFinsupp_symm_eq_single_inl_iff]
  by_cases hb : b' = 0
  · subst hb
    simp [h1, coeff_C_mul, coeff_one, coeff_X]
  · simp [hb]

lemma apply_eq_C_add_X_inl (τ₁ : PowerSeriesHom k L σ) (τ₂ : L → MvPowerSeries σ' L) (g : L) (a : σ) (h2 : τ₂ g = C g)
    (h1 : τ₁ g = C g + X a) : compExpansion τ₁ τ₂ g = C g + X (Sum.inl a) := by
  classical
  ext d
  obtain ⟨⟨a', b'⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective d
  rw [coeff_compExpansion, h2, coeff_C]
  simp only [map_add, coeff_C, coeff_X, sumFinsuppEquivProdFinsupp_symm_eq_zero_iff, sumFinsuppEquivProdFinsupp_symm_eq_single_inl_iff]
  by_cases hb : b' = 0
  · subst hb
    simp [h1, coeff_C, coeff_X]
  · simp [hb]

lemma apply_eq_C_mul_one_add_X_inr (τ₁ : PowerSeriesHom k L σ) (τ₂ : L → MvPowerSeries σ' L) (g : L) (b : σ') (h2 : τ₂ g = C g * (1 + X b))
    (h1 : τ₁ g = C g) : compExpansion τ₁ τ₂ g = C g * (1 + X (Sum.inr b)) := by
  classical
  ext d
  obtain ⟨⟨a', b'⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective d
  have hs : (Finsupp.single b 1 : σ' →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  rw [coeff_compExpansion, h2]
  simp only [coeff_C_mul, map_add, coeff_one, coeff_X, sumFinsuppEquivProdFinsupp_symm_eq_zero_iff, sumFinsuppEquivProdFinsupp_symm_eq_single_inr_iff]
  by_cases hb : b' = 0
  · subst hb
    simp [h1, coeff_C, Ne.symm hs]
  · by_cases hb' : b' = Finsupp.single b 1
    · subst hb'
      simp [h1, coeff_C, hs]
    · simp [hb, hb']

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasCoeffsIn_add {R : Type*} [CommRing R] [Algebra R K] {σ : Type} {S : Subalgebra R K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F + G) := fun d => by
  rw [map_add]; exact S.add_mem (hF d) (hG d)

theorem hasCoeffsIn_X {R : Type*} [CommRing R] [Algebra R K] {σ : Type} (S : Subalgebra R K) (j : σ) : HasCoeffsIn (S : Set K) (X j : MvPowerSeries σ K) := by
  classical
  intro d; rw [coeff_X]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem mem_adjoin_fieldRange_range (i : K →ₐ[k] K') {ι : Type} (v : ι → K') (hV : IsPureTranscendentalBy i v) (x : K') :
    x ∈ IntermediateField.adjoin i.fieldRange (Set.range v) := by
  have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by rw [hV.2]; trivial
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤
      (IntermediateField.adjoin i.fieldRange (Set.range v)).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (⟨y, rfl⟩ | ⟨a, rfl⟩)
    · exact (IntermediateField.adjoin i.fieldRange (Set.range v)).algebraMap_mem (⟨i y, y, rfl⟩ : i.fieldRange)
    · exact IntermediateField.subset_adjoin i.fieldRange _ ⟨a, rfl⟩
  exact hle hx

theorem trdeg_fieldRange_eq_card (i : K →ₐ[k] K') {ι : Type} [Fintype ι] (v : ι → K') (hV : IsPureTranscendentalBy i v) :
    Algebra.trdeg i.fieldRange K' = Fintype.card ι := by
  set L := i.fieldRange with hL
  have halg : Algebra.IsAlgebraic (Algebra.adjoin L (Set.range v)) K' := by
    refine ⟨fun x => ?_⟩
    obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (mem_adjoin_fieldRange_range i v hV x)
    by_cases ht0 : t = 0
    · rw [ht0, div_zero]; exact isAlgebraic_zero
    refine ⟨Polynomial.C (⟨t, ht⟩ : Algebra.adjoin L (Set.range v)) * Polynomial.X -
      Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
    · intro h
      have := congrArg (fun p => Polynomial.coeff p 1) h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C, Polynomial.coeff_zero] at this
      simp at this
      exact ht0 (congrArg Subtype.val this)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show t * (r / t) - r = 0
      field_simp; ring
  have hT : IsTranscendenceBasis L v := hV.1.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have := hT.lift_cardinalMk_eq_trdeg
  simpa using this.symm

theorem pDegree_add_card (i : K →ₐ[k] K') {ι : Type} [Fintype ι] (v : ι → K') (hV : IsPureTranscendentalBy i v) {n : ℕ}
    (h : HasPDegree (ringExpChar K) K n) : HasPDegree (ringExpChar K') K' (n + Fintype.card ι) := by
  classical
  have hpe : ringExpChar K' = ringExpChar K :=
    (Desingularization.LogResolution.ringExpChar_eq_of_algebra k K').trans (Desingularization.LogResolution.ringExpChar_eq_of_algebra k K).symm
  have hpL : ringExpChar i.fieldRange = ringExpChar K :=
    (Desingularization.LogResolution.ringExpChar_eq_of_algebra k i.fieldRange).trans (Desingularization.LogResolution.ringExpChar_eq_of_algebra k K).symm
  have hLn : HasPDegree (ringExpChar i.fieldRange) i.fieldRange n :=
    IsPDegree.of_ringEquiv (AlgEquiv.ofInjectiveField i).toRingEquiv h
  obtain ⟨hp, -⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K h.1
  haveI : Fact (ringExpChar K).Prime := ⟨hp⟩
  have hc1 := (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K' (by rw [hpe]; exact h.1)).2
  rw [hpe] at hc1
  haveI := hc1
  have hc2 := (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt i.fieldRange (by rw [hpL]; exact h.1)).2
  rw [hpL] at hc2
  haveI := hc2
  have hL2 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar K) i.fieldRange n := by
    have := hLn.2; rwa [hpL] at this
  have htop : IntermediateField.adjoin i.fieldRange ((Finset.univ.image v : Finset K') : Set K') = ⊤ := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact top_unique fun x _ => mem_adjoin_fieldRange_range i v hV x
  have hM := Desingularization.LogResolution.PBasisDegree.PDegree.hasPDegree_add_trdeg_of_adjoin_finset_eq_top (ringExpChar K) _ i.fieldRange K' _ rfl htop n (Fintype.card ι) hL2
    (trdeg_fieldRange_eq_card i v hV)
  refine ⟨by rw [hpe]; exact h.1, ?_⟩
  rw [hpe]; exact hM

end

variable (k : Type u) [Field k]

theorem gaussExtensionInvariantUnderBall_of_gaussBoundRules (hGaussBoundRules : GaussBoundRules k) (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (hGE : GaussExtensionProperties k) : GaussExtensionInvariantUnderBall k := by
  intro K K' _ _ _ _ ι _ i v c η η' hV hc hG hR hball
  refine ⟨((hGE.top hV hG hc).1).2 hR, ?_⟩
  obtain ⟨n, q, x, ε, r, hr, hb, hfix⟩ := hball
  classical
  obtain ⟨qe, hqe, hqeE⟩ := (hGE.extM hV).1 q hb.1
  let ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries ι K' := (IsScalarTower.toAlgHom (⊥ : Subfield k) K' (MvPowerSeries ι K')).comp (i.restrictScalars (⊥ : Subfield k))
  have hψ : ∀ f, ψ f = MvPowerSeries.C (i f) := fun f => by simp [ψ, MvPowerSeries.algebraMap_apply]
  obtain ⟨tor, htm, hti, htv⟩ := hPowerSeriesHomExtensionLaws.ext i v ψ (fun a => MvPowerSeries.C (v a) * (1 + X a)) hV.1 hV.2
    (fun f => by rw [hψ, constantCoeff_C]) (fun a => by simp)
  have hti' : ∀ f, tor (i f) = MvPowerSeries.C (i f) := fun f => by rw [hti, hψ]
  have hfe : IsInvariantUnderPolydisc η' (fun _ => r) qe :=
    (hGE.fixesRadius_extension_iff q qe hV hG (fun a => (hc a).le) (fun _ => hr.le) hb.1 hqeE).2 hfix
  have hft : IsInvariantUnderUnitPolydisc η' tor := by
    refine hGE.tor tor hV hG (fun a => (hc a).le) hti' (fun a => ⟨1 + X a, ?_, by simp, htv a⟩)
    refine hasCoeffsIn_add (fun d => ?_) (hasCoeffsIn_X ⊥ a)
    rw [coeff_one]; split_ifs
    · exact (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K').one_mem
    · exact (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K').zero_mem
  obtain ⟨D, hD⟩ := hSA.exists_powerSeriesHom_compose qe tor
  have hDm : IsConstantCoeffSection D := fun f => by rw [hD]; exact hSA.dbl_move hqe htm f
  let e : Fin n ⊕ ι ≃ Fin (n + Fintype.card ι) :=
    (Equiv.sumCongr (Equiv.refl (Fin n)) (Fintype.equivFin ι)).trans finSumFinEquiv
  let cX : Fin n ⊕ ι → MvPowerSeries (Fin (n + Fintype.card ι)) K' := fun j => X (e j)
  have hcX0 : ∀ j, constantCoeff (cX j) = 0 := fun j => by simp [cX]
  have hcX : HasSubst cX := hasSubst_of_constantCoeff_zero hcX0
  let Q : PowerSeriesHom k K' (Fin (n + Fintype.card ι)) := ((substAlgHom hcX).restrictScalars (⊥ : Subfield k)).comp D
  have hQ : ∀ f, Q f = subst cX (D f) := fun f => by simp [Q]
  have hr'0 : (0 : ℝ) ≤ min r 1 := le_min hr.le zero_le_one
  have hsub1 : ∀ y : K', ∀ j, subst cX (MvPowerSeries.C y * (1 + X j)) = MvPowerSeries.C y * (1 + X (e j)) := by
    intro y j
    rw [subst_mul hcX, subst_C, subst_add hcX, subst_X hcX, ← map_one (MvPowerSeries.C (σ := Fin n ⊕ ι) (R := K')),
      subst_C]
    simp [cX]
  have hsub2 : ∀ y : K', ∀ j, subst cX (MvPowerSeries.C y + X j) = MvPowerSeries.C y + X (e j) := by
    intro y j
    rw [subst_add hcX, subst_C, subst_X hcX]
  refine ⟨n + Fintype.card ι, Q, fun j => Sum.elim (fun a => i (x a)) v (e.symm j), fun j => Sum.elim ε (fun _ => true) (e.symm j),
    min r 1, lt_min hr one_pos, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f; rw [hQ, constantCoeff_subst_of_constantCoeff_eq_zero hcX hcX0, hDm f]
  · have h1 := Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ExistsIndependentGaussLift.generatesOverPthPowers_sumElim_of_isPureTranscendentalBy i v x hV hb.2.1
    have hrg : Set.range (fun j => Sum.elim (fun a => i (x a)) v (e.symm j)) = Set.range (Sum.elim (fun a => i (x a)) v) := by
      ext y; constructor
      · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨j', rfl⟩; exact ⟨e j', by simp⟩
    show IsPGenerating (⊤ : Subalgebra k K') _
    rw [hrg]; exact h1
  · rw [Fintype.card_fin]
    exact pDegree_add_card i v hV (by simpa using hb.2.2.1)
  · intro j
    obtain ⟨j', rfl⟩ := e.surjective j
    simp only [Equiv.symm_apply_apply]
    rcases j' with a | b
    · simp only [Sum.elim_inl]
      have hq := hb.2.2.2.1 a
      have hqa : qe (i (x a)) = MvPowerSeries.map (i : K →+* K') (q (x a)) := by
        ext d; rw [hqeE.1 (x a) d, coeff_map]; rfl
      rw [hQ, hD]
      split_ifs at hq ⊢ with he
      · have h1 : qe (i (x a)) = MvPowerSeries.C (i (x a)) * (1 + X a) := by
          rw [hqa, hq]; simp [map_C, map_X]
        rw [apply_eq_C_mul_one_add_X_inl qe tor _ a (hti' _) h1, hsub1, map_one, one_mul]
        simp [he]
      · have h1 : qe (i (x a)) = MvPowerSeries.C (i (x a)) + X a := by
          rw [hqa, hq]; simp [map_C, map_X]
        rw [apply_eq_C_add_X_inl qe tor _ a (hti' _) h1, hsub2, map_one, one_mul]
        simp [he]
    · simp only [Sum.elim_inr, if_true]
      rw [hQ, hD, apply_eq_C_mul_one_add_X_inr qe tor (v b) b (htv b) (hqeE.2 b), hsub1, map_one, one_mul]
  · intro j hj
    obtain ⟨j', rfl⟩ := e.surjective j
    simp only [Equiv.symm_apply_apply] at hj ⊢
    rcases j' with a | b
    · exact (map_ne_zero i).2 (hb.2.2.2.2 a hj)
    · exact hV.1.ne_zero b
  · intro f hf
    rw [hQ]
    have hρ : ∀ j : Fin n ⊕ ι, 0 ≤ Sum.elim (fun _ => r) (fun _ => (1 : ℝ)) j := by
      rintro (j | j)
      · exact hr.le
      · exact zero_le_one
    have b1 : IsBoundedOnPolydisc η' (Sum.elim (fun _ => r) (fun _ => (1 : ℝ))) (D f) (η'.v f) := by
      rw [hD]; exact hGaussBoundRules.double_of_fixes (fun _ => zero_le_one) hfe (hft f hf)
    refine hGaussBoundRules.subst hρ (fun _ => hr'0) b1 (fun j => ⟨hcX0 j, ?_⟩)
    refine hGaussBoundRules.mono ((hGaussBoundRules.const (w := η') (ρ := fun _ : Fin (n + Fintype.card ι) => min r 1) (fun _ => hr'0)).2 (e j))
      (fun _ => ⟨hr'0, le_rfl⟩) ?_
    rcases j with a | b
    · exact min_le_left _ _
    · exact min_le_right _ _

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionBallInvariance
