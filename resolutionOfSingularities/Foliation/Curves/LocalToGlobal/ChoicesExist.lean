import Foliation.Curves.LocalToGlobal.HenselChartStatements
import Foliation.Curves.LocalToGlobal.FinSumExpansion

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem isStandard_ev_zero (hS : S.IsStandard) : S.residueEval 0 = 0 := by
  have h := hS.residueEval_add 0 S.strictHenselization.zero_mem 0 S.strictHenselization.zero_mem
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem isStandard_ev_one (hS : S.IsStandard) : S.residueEval 1 = 1 := by
  have h := hS.residueEval_algebraMap 1
  rwa [map_one, map_one] at h

theorem isStandard_ev_neg (hS : S.IsStandard) {a : E} (ha : a ∈ S.strictHenselization) : S.residueEval (-a) = -S.residueEval a := by
  have h := hS.residueEval_add a ha (-a) (S.strictHenselization.neg_mem ha)
  rw [add_neg_cancel, isStandard_ev_zero hS] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem isStandard_ev_sub (hS : S.IsStandard) {a b : E} (ha : a ∈ S.strictHenselization) (hb : b ∈ S.strictHenselization) :
    S.residueEval (a - b) = S.residueEval a - S.residueEval b := by
  rw [sub_eq_add_neg, hS.residueEval_add a ha _ (S.strictHenselization.neg_mem hb), isStandard_ev_neg hS hb, ← sub_eq_add_neg]

theorem isStandard_O_subset_K (hS : S.IsStandard) : (S.localRing : Set E) ⊆ S.functionField := by
  intro z hz
  rw [hS.localRing_eq] at hz
  obtain ⟨a, b, -, rfl⟩ := hz
  exact S.functionField.div_mem (hS.affineRing_le a.2) (hS.affineRing_le b.2)

theorem isStandard_O_le_Osharp (hS : S.IsStandard) : S.localRing ≤ S.kummerNormalization := by
  intro z hz
  have : z ∈ (S.kummerNormalization : Set E) := by
    rw [hS.kummerNormalization_eq]
    refine ⟨?_, ?_⟩
    · have hzK : z ∈ S.functionField := isStandard_O_subset_K hS hz
      rw [show z = algebraMap S.functionField E ⟨z, hzK⟩ from rfl]
      exact IntermediateField.algebraMap_mem _ _
    · exact isIntegral_algebraMap (x := (⟨z, hz⟩ : S.localRing))
  exact this

theorem isStandard_O_le_Osh (hS : S.IsStandard) : S.localRing ≤ S.strictHenselization := (isStandard_O_le_Osharp hS).trans hS.kummerNormalization_le

theorem isStandard_A_le_O (hS : S.IsStandard) : S.affineRing ≤ S.localRing := by
  intro a ha
  have : a ∈ (S.localRing : Set E) := by
    rw [hS.localRing_eq]
    refine ⟨⟨a, ha⟩, 1, ?_, by simp⟩
    exact fun h => hS.centrePrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  exact this

theorem liftFieldAlgClosure_subset_Osh : S.liftFieldAlgClosure ⊆ S.strictHenselization := fun _ h => h.1

theorem up_mem_liftFieldAlgClosure_ev_up_eq (hL1 : CoefficientFieldLifts S) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.residueEvalInv a) = a := by
  classical
  have hex : ∃ b, b ∈ S.liftFieldAlgClosure ∧ S.residueEval b = a := by
    obtain ⟨h, hh, he⟩ := hL1.2.2.2.2.2.1 a ha
    exact ⟨h, hh, he⟩
  unfold residueEvalInv
  rw [dif_pos hex]
  exact hex.choose_spec

theorem isStandard_n_mem_Osh (hS : S.IsStandard) (i : Fin S.dim) : S.regularParams i ∈ S.strictHenselization := hS.kummerNormalization_le (hS.regularParams_mem i)

theorem div_mem_O_of_not_mem_centrePrime' (hS : S.IsStandard) (a b : S.affineRing) (hb : b ∉ S.centrePrime) : (a : E) / b ∈ S.localRing := by
  have : (a : E) / b ∈ (S.localRing : Set E) := by rw [hS.localRing_eq]; exact ⟨a, b, hb, rfl⟩
  exact this

theorem coe_ne_zero_of_not_mem_centrePrime' (hS : S.IsStandard) (a : S.affineRing) (ha : a ∉ S.centrePrime) : (a : E) ≠ 0 := by
  intro h
  apply ha
  have : a = 0 := Subtype.ext h
  rw [this]; exact S.centrePrime.zero_mem

theorem residueCoordLift_mem_O_inv_mem_O' (hS : S.IsStandard) (p : S.CoordIndex) :
    S.residueCoordLift p ∈ S.localRing ∧ (S.residueCoordLift p)⁻¹ ∈ S.localRing ∧ S.residueCoordLift p ≠ 0 := by
  obtain ⟨a, b, ha, hb, he⟩ := hS.residueCoordLift_fraction p
  have ha0 := coe_ne_zero_of_not_mem_centrePrime' hS a ha
  have hb0 := coe_ne_zero_of_not_mem_centrePrime' hS b hb
  refine ⟨he ▸ div_mem_O_of_not_mem_centrePrime' hS a b hb, ?_, ?_⟩
  · rw [he, inv_div]; exact div_mem_O_of_not_mem_centrePrime' hS b a ha
  · rw [he]; exact div_ne_zero ha0 hb0

theorem isStandard_fp_mem_Osharp (hS : S.IsStandard) (p : S.CoordIndex) : S.derivCoordCoeff p ∈ S.kummerNormalization := by
  have hO := isStandard_O_le_Osharp hS
  rcases p with i | j | q
  · have h := residueCoordLift_mem_O_inv_mem_O' hS (.inl i)
    show S.normalizedDerivation (S.monomialCoordLift i) / S.monomialCoordLift i ∈ S.kummerNormalization
    rw [div_eq_mul_inv]
    exact S.kummerNormalization.mul_mem (hS.normalizedDerivation_mem _ (hO h.1)) (hO h.2.1)
  · exact hS.normalizedDerivation_mem _ (hO (residueCoordLift_mem_O_inv_mem_O' hS (.inr (.inl j))).1)
  · exact hS.normalizedDerivation_mem _ (hO (residueCoordLift_mem_O_inv_mem_O' hS (.inr (.inr q))).1)

theorem isStandard_ai_mem_Osharp (hS : S.IsStandard) (i : Fin S.dim) (hi : (i : ℕ) < S.numRoots) : S.derivParamLogCoeff i ∈ S.kummerNormalization := by
  obtain ⟨g, hg, he⟩ := hS.normalizedDerivation_logarithmic i hi
  show S.normalizedDerivation (S.regularParams i) / S.regularParams i ∈ S.kummerNormalization
  by_cases h0 : S.regularParams i = 0
  · rw [h0, div_zero]; exact S.kummerNormalization.zero_mem
  · rw [he, mul_div_cancel_left₀ _ h0]; exact hg

theorem isStandard_el_mem_Osharp (hS : S.IsStandard) (l : Fin S.dim) : S.derivParam l ∈ S.kummerNormalization :=
  hS.normalizedDerivation_mem _ (hS.regularParams_mem l)

def KerEvSpannedByN (S : StrictHenselianSetting k Ω E) : Prop :=
  ∀ h ∈ S.strictHenselization, S.residueEval h = 0 → ∃ c : Fin S.dim → E, (∀ i, c i ∈ S.strictHenselization) ∧ h = ∑ i, S.regularParams i * c i

theorem exists_firstOrder_expansion (hS : S.IsStandard) (hL1 : CoefficientFieldLifts S) (hmax : KerEvSpannedByN S) {h : E} (hh : h ∈ S.strictHenselization) :
    ∃ c : Fin S.dim → E, (∀ i, c i ∈ S.strictHenselization) ∧ h = S.residueEvalInv (S.residueEval h) + ∑ i, S.regularParams i * c i := by
  obtain ⟨hu, hev⟩ := up_mem_liftFieldAlgClosure_ev_up_eq hL1 (hS.residueEval_mem h hh)
  have hm : h - S.residueEvalInv (S.residueEval h) ∈ S.strictHenselization := S.strictHenselization.sub_mem hh (liftFieldAlgClosure_subset_Osh hu)
  have h0 : S.residueEval (h - S.residueEvalInv (S.residueEval h)) = 0 := by rw [isStandard_ev_sub hS hh (liftFieldAlgClosure_subset_Osh hu), hev, sub_self]
  obtain ⟨c, hc, he⟩ := hmax _ hm h0
  exact ⟨c, hc, by rw [← he]; ring⟩

theorem exists_expansions (hS : S.IsStandard) (hL1 : CoefficientFieldLifts S) (hmax : KerEvSpannedByN S) :
    ∃ (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E) (Bco eli : Fin S.dim → Fin S.dim → E)
      (elll : Fin S.dim → Fin S.dim → Fin S.dim → E),
      (∀ p, S.derivCoordCoeff p = S.residueEvalInv (S.residueEval (S.derivCoordCoeff p)) + ∑ i, S.regularParams i * fpc p i) ∧
      (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → S.derivParamLogCoeff i = S.residueEvalInv (S.derivParamLogResidue i) + ∑ j, S.regularParams j * aij i j) ∧
      (∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.derivParam l = S.residueEvalInv (S.derivParamResidue l) +
        (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then Bco l l' * S.regularParams l' else 0) +
        (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then S.regularParams i * eli l i else 0) +
        ∑ l' : Fin S.dim, ∑ l'' : Fin S.dim,
          if S.numRoots ≤ (l' : ℕ) ∧ S.numRoots ≤ (l'' : ℕ) then S.regularParams l' * S.regularParams l'' * elll l l' l'' else 0) ∧
      ((∀ p i, fpc p i ∈ S.strictHenselization) ∧ (∀ i j, aij i j ∈ S.strictHenselization) ∧ (∀ l i, eli l i ∈ S.strictHenselization) ∧
        (∀ l l' l'', elll l l' l'' ∈ S.strictHenselization) ∧ ∀ l l', Bco l l' ∈ S.liftFieldAlgClosure) := by
  classical
  choose fpc hfpc1 hfpc2 using fun p => exists_firstOrder_expansion hS hL1 hmax (hS.kummerNormalization_le (isStandard_fp_mem_Osharp hS p))
  have haij : ∀ i : Fin S.dim, ∃ c : Fin S.dim → E, (∀ j, c j ∈ S.strictHenselization) ∧
      ((i : ℕ) < S.numRoots → S.derivParamLogCoeff i = S.residueEvalInv (S.derivParamLogResidue i) + ∑ j, S.regularParams j * c j) := by
    intro i
    by_cases hi : (i : ℕ) < S.numRoots
    · obtain ⟨c, hc, he⟩ := exists_firstOrder_expansion hS hL1 hmax (hS.kummerNormalization_le (isStandard_ai_mem_Osharp hS i hi))
      exact ⟨c, hc, fun _ => he⟩
    · exact ⟨0, fun _ => S.strictHenselization.zero_mem, fun h => absurd h hi⟩
  choose aij haij1 haij2 using haij

  have hel : ∀ l : Fin S.dim, ∃ (B ei : Fin S.dim → E) (ell : Fin S.dim → Fin S.dim → E),
      (∀ i, ei i ∈ S.strictHenselization) ∧ (∀ i j, ell i j ∈ S.strictHenselization) ∧ (∀ i, B i ∈ S.liftFieldAlgClosure) ∧
      S.derivParam l = S.residueEvalInv (S.derivParamResidue l) +
        (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then B l' * S.regularParams l' else 0) +
        (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then S.regularParams i * ei i else 0) +
        ∑ l' : Fin S.dim, ∑ l'' : Fin S.dim,
          if S.numRoots ≤ (l' : ℕ) ∧ S.numRoots ≤ (l'' : ℕ) then S.regularParams l' * S.regularParams l'' * ell l' l'' else 0 := by
    intro l
    obtain ⟨c, hc, he⟩ := exists_firstOrder_expansion hS hL1 hmax (hS.kummerNormalization_le (isStandard_el_mem_Osharp hS l))
    choose d hd1 hd2 using fun j => exists_firstOrder_expansion hS hL1 hmax (hc j)
    refine ⟨fun j => S.residueEvalInv (S.residueEval (c j)), fun i => c i + ∑ j : Fin S.dim, if S.numRoots ≤ (j : ℕ) then S.regularParams j * d j i else 0,
      d, ?_, fun i j => hd1 i j, fun i => (up_mem_liftFieldAlgClosure_ev_up_eq hL1 (hS.residueEval_mem _ (hc i))).1, ?_⟩
    · intro i
      refine S.strictHenselization.add_mem (hc i) (S.strictHenselization.sum_mem fun j _ => ?_)
      split_ifs
      · exact S.strictHenselization.mul_mem (isStandard_n_mem_Osh hS j) (hd1 j i)
      · exact S.strictHenselization.zero_mem
    · have h2 := sum_mul_secondOrder_expansion S.numRoots S.regularParams c (fun j => S.residueEvalInv (S.residueEval (c j))) d (fun j _ => hd2 j)
      show S.derivParam l = S.residueEvalInv (S.residueEval (S.derivParam l)) + _ + _ + _
      refine he.trans ?_
      rw [h2]
      ring
  choose B ei ell hei hell hB he using hel
  exact ⟨fpc, aij, B, ei, ell, hfpc2, fun i hi => haij2 i hi, fun l _ => he l,
    hfpc1, haij1, hei, hell, hB⟩

theorem ev_ne_zero_of_mem_A_not_mem_centrePrime (hS : S.IsStandard) (a : S.affineRing) (ha : a ∉ S.centrePrime) : S.residueEval a ≠ 0 := by
  have hO : (a : E) ∈ S.localRing := isStandard_A_le_O hS a.2
  rw [hS.residueEval_eq_residueMap _ hO]
  intro h
  rcases (hS.residueMap_eq_zero_iff _ hO).mp h with h0 | hinv
  · exact coe_ne_zero_of_not_mem_centrePrime' hS a ha h0
  · apply hinv
    have := div_mem_O_of_not_mem_centrePrime' hS 1 a ha
    rwa [OneMemClass.coe_one, one_div] at this

theorem exists_mul_n_isIntegral' (hS : S.IsStandard) (i : Fin S.dim) :
    ∃ s ∈ S.affineRing, S.residueEval s ≠ 0 ∧ IsIntegral S.affineRing (s * S.regularParams i) := by
  classical
  haveI := hS.centrePrime_isPrime
  letI : Algebra S.affineRing S.localRing := (Subalgebra.inclusion (isStandard_A_le_O hS)).toRingHom.toAlgebra
  haveI : IsScalarTower S.affineRing S.localRing E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization S.centrePrime.primeCompl S.localRing := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      have hinv : ((y : E))⁻¹ ∈ S.localRing := by
        have := div_mem_O_of_not_mem_centrePrime' hS 1 y hy
        rwa [OneMemClass.coe_one, one_div] at this
      refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : S.localRing) (Subtype.ext ?_)
      show (y : E) * (y : E)⁻¹ = 1
      exact mul_inv_cancel₀ (coe_ne_zero_of_not_mem_centrePrime' hS y hy)
    · intro z
      have hz : (z : E) ∈ (S.localRing : Set E) := z.2
      rw [hS.localRing_eq] at hz
      obtain ⟨a, b', hb, he⟩ := hz
      refine ⟨⟨a, ⟨b', hb⟩⟩, Subtype.ext ?_⟩
      show (z : E) * b' = a
      rw [he, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem_centrePrime' hS b' hb)]
    · intro x y hxy
      refine ⟨1, ?_⟩
      have : x = y := Subtype.ext (congrArg Subtype.val hxy : _)
      rw [this]
  have hint : IsIntegral S.localRing (S.regularParams i) := by
    have h := hS.regularParams_mem i
    have : S.regularParams i ∈ (S.kummerNormalization : Set E) := h
    rw [hS.kummerNormalization_eq] at this
    exact this.2
  obtain ⟨⟨m, hm⟩, hmi⟩ := IsIntegral.exists_multiple_integral_of_isLocalization S.centrePrime.primeCompl (S.regularParams i) hint
  refine ⟨m, m.2, ev_ne_zero_of_mem_A_not_mem_centrePrime hS m hm, ?_⟩
  exact hmi

open IntermediateField.algebraAdjoinAdjoin in

theorem exists_towerDenominator (S : StrictHenselianSetting k Ω E) (p : S.extendedTower.Index) (a : Ω) :
    ∃ d : Ω, d ∈ Algebra.adjoin k ((S.lowerTowerField p.1.val : Set Ω) ∩
      (Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪ {v | ∃ q : S.extendedTower.Index, q.1.val < p.1.val ∧ S.extendedTower.elemAt q = v})) ∧
    d ≠ 0 ∧ (IsAlgebraic (S.lowerTowerField p.1.val) a →
      IsIntegral (Algebra.adjoin k (Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪
        {v | ∃ q : S.extendedTower.Index, q.1.val < p.1.val ∧ S.extendedTower.elemAt q = v})) (d * a)) := by
  classical
  set G : Set Ω := Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪ {v | ∃ q : S.extendedTower.Index, q.1.val < p.1.val ∧ S.extendedTower.elemAt q = v}
    with hG
  have hGF : (S.lowerTowerField p.1.val : Set Ω) ∩ G = G :=
    Set.inter_eq_right.mpr (IntermediateField.subset_adjoin k G)
  rw [hGF]
  by_cases halg : IsAlgebraic (S.lowerTowerField p.1.val) a
  · have h1 : IsAlgebraic (IntermediateField.adjoin k G) a := halg
    have h2 : IsAlgebraic (Algebra.adjoin k G) a := h1.restrictScalars (Algebra.adjoin k G)
    obtain ⟨y, hy0, hy⟩ := h2.exists_integral_multiple
    refine ⟨y, y.2, fun h => hy0 (Subtype.ext h), fun _ => ?_⟩
    rw [Algebra.smul_def] at hy
    exact hy
  · exact ⟨1, Subalgebra.one_mem _, one_ne_zero, fun h => absurd h halg⟩

theorem nu_nonneg_of_eq_zero_or_addValReal_nonneg' (a : Ω) (h : a = 0 ∨ 0 ≤ addValReal a) : 0 ≤ addVal a := by
  classical
  unfold addVal
  by_cases ha : a = 0
  · rw [if_pos ha]; exact le_top
  · rw [if_neg ha]
    rcases h with h | h
    · exact absurd h ha
    · exact EReal.coe_nonneg.mpr h

theorem addValReal_mul {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0) : addValReal (a * b) = addValReal a + addValReal b := by
  unfold addValReal
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]; ring

theorem X_mem_Osh_ev_X_eq (hS : S.IsStandard) (hL1 : CoefficientFieldLifts S) {C : ℝ} (hC : C ∈ divisibleValueGroup S.residueField) :
    S.liftedMonomial C ∈ S.strictHenselization ∧ S.residueEval (S.liftedMonomial C) = S.frame.valuePow C := by
  obtain ⟨h1, h2⟩ := up_mem_liftFieldAlgClosure_ev_up_eq hL1 (hS.frame_standard.2.valuePow_mem C hC)
  exact ⟨liftFieldAlgClosure_subset_Osh h1, h2⟩

theorem exists_pos_mem_divisibleValueGroup' (hS : S.IsStandard) : ∃ γ ∈ divisibleValueGroup S.residueField, 0 < γ := by
  obtain ⟨a, haK, ha0, ha1⟩ := hS.frame_standard.1.2.2.exists_norm_ne_one
  have hv : addValReal a ∈ divisibleValueGroup S.residueField := Submodule.subset_span ⟨a, ⟨haK, ha0⟩, rfl⟩
  have hv0 : addValReal a ≠ 0 := by
    unfold addValReal
    intro h
    have : Real.log ‖a‖ = 0 := by linarith
    rcases Real.log_eq_zero.mp this with h' | h' | h'
    · exact ha0 (norm_eq_zero.mp h')
    · exact ha1 h'
    · linarith [norm_nonneg a]
  rcases lt_or_gt_of_ne hv0 with h | h
  · exact ⟨-addValReal a, Submodule.neg_mem _ hv, by linarith⟩
  · exact ⟨addValReal a, hv, h⟩

theorem exists_const_w_xpow_mul_nonneg (hS : S.IsStandard) (hL1 : CoefficientFieldLifts S) (F : Finset E) (hF : ∀ h ∈ F, h ∈ S.strictHenselization) :
    ∃ C ∈ divisibleValueGroup S.residueField, 0 ≤ C ∧ ∀ h ∈ F, 0 ≤ S.residueValuation (S.liftedMonomial C * h) := by
  classical
  obtain ⟨γ, hγ, hγ0⟩ := exists_pos_mem_divisibleValueGroup' hS
  set B : ℝ := ∑ h ∈ F, |addValReal (S.residueEval h)| with hB
  obtain ⟨N, hN⟩ := exists_nat_ge (B / γ)
  have hNγ : B ≤ (N : ℝ) * γ := by rwa [div_le_iff₀ hγ0] at hN
  refine ⟨(N : ℝ) * γ, ?_, by positivity, fun h hh => ?_⟩
  · have : ((N : ℚ) • γ) = (N : ℝ) * γ := by rw [Rat.smul_def]; push_cast; ring
    rw [← this]; exact Submodule.smul_mem _ _ hγ
  · have hC : (N : ℝ) * γ ∈ divisibleValueGroup S.residueField := by
      have : ((N : ℚ) • γ) = (N : ℝ) * γ := by rw [Rat.smul_def]; push_cast; ring
      rw [← this]; exact Submodule.smul_mem _ _ hγ
    obtain ⟨hX, hXe⟩ := X_mem_Osh_ev_X_eq hS hL1 hC
    unfold residueValuation
    rw [hS.residueEval_mul _ hX _ (hF h hh), hXe]
    apply nu_nonneg_of_eq_zero_or_addValReal_nonneg'
    by_cases h0 : S.residueEval h = 0
    · left; rw [h0, mul_zero]
    · right
      have hx0 : S.frame.valuePow ((N : ℝ) * γ) ≠ 0 := hS.frame_standard.2.valuePow_ne_zero _ hC
      rw [addValReal_mul hx0 h0, hS.frame_standard.2.addValReal_valuePow _ hC]
      have h1 : |addValReal (S.residueEval h)| ≤ B := by
        rw [hB]
        exact Finset.single_le_sum (f := fun h => |addValReal (S.residueEval h)|) (fun _ _ => abs_nonneg _) hh
      have h2 := neg_abs_le (addValReal (S.residueEval h))
      linarith

theorem exists_lower_bound_mem_valuationRingScaledHenselization (hL3 : MemScaledHenselizationForLargeExponents S) (F : Finset E) (hF : ∀ h ∈ F, h ∈ S.strictHenselization ∧ 0 ≤ S.residueValuation h) :
    ∃ M0 ∈ divisibleValueGroup S.residueField, 0 ≤ M0 ∧ ∀ h ∈ F, ∀ M : Fin S.dim → ℝ,
      (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M0 ≤ M i) → h ∈ S.valuationRingScaledHenselization M := by
  classical
  let g : E → ℝ := fun h => if hh : h ∈ S.strictHenselization ∧ 0 ≤ S.residueValuation h then (hL3 h hh.1 hh.2).choose else 0
  have hg : ∀ h ∈ F, g h ∈ divisibleValueGroup S.residueField ∧ 0 ≤ g h ∧ ∀ M : Fin S.dim → ℝ,
      (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ g h ≤ M i) → h ∈ S.valuationRingScaledHenselization M := by
    intro h hh
    have hc := (hL3 h (hF h hh).1 (hF h hh).2).choose_spec
    simp only [g, dif_pos (hF h hh)]
    exact ⟨hc.1, hc.2.1, fun M hM => (hc.2.2 M hM).1⟩
  refine ⟨∑ h ∈ F, g h, Submodule.sum_mem _ fun h hh => (hg h hh).1,
    Finset.sum_nonneg fun h hh => (hg h hh).2.1, fun h hh M hM => (hg h hh).2.2 M fun i => ⟨(hM i).1, ?_⟩⟩
  exact (Finset.single_le_sum (f := g) (fun h' hh' => (hg h' hh').2.1) hh).trans (hM i).2

theorem exists_finset_mem_BqO (hL4 : ScaledHenselizationPassesDown S) {M0 : ℝ} (hM0 : M0 ∈ divisibleValueGroup S.residueField) (F : Finset E)
    (hF : ∀ h ∈ F, h ∈ S.valuationRingScaledHenselization (S.constExponent M0)) :
    ∃ S0 : Finset Ω, (S0 : Set Ω) ⊆ normLeOneIn (algClosureInCompletion S.residueField) ∧ ∀ h ∈ F, ∀ Bq : Subalgebra k Ω, IsHenselianNormalSubring S Bq →
      (S0 : Set Ω) ⊆ Bq → h ∈ S.subringScaledHenselization Bq (S.constExponent M0) := by
  classical
  let g : E → Finset Ω := fun h => if hh : h ∈ S.valuationRingScaledHenselization (S.constExponent M0) then (hL4.1 M0 hM0 h hh).choose else ∅
  have hg : ∀ h ∈ F, ((g h : Finset Ω) : Set Ω) ⊆ normLeOneIn (algClosureInCompletion S.residueField) ∧ ∀ Bq : Subalgebra k Ω, IsHenselianNormalSubring S Bq →
      ((g h : Finset Ω) : Set Ω) ⊆ Bq → h ∈ S.subringScaledHenselization Bq (S.constExponent M0) := by
    intro h hh
    have hc := (hL4.1 M0 hM0 h (hF h hh)).choose_spec
    simp only [g, dif_pos (hF h hh)]
    exact hc
  refine ⟨F.biUnion g, ?_, fun h hh Bq hBq hsub => (hg h hh).2 Bq hBq ?_⟩
  · intro x hx
    rw [Finset.coe_biUnion] at hx
    obtain ⟨h, hh, hx⟩ := Set.mem_iUnion₂.mp hx
    exact (hg h hh).1 hx
  · intro x hx
    apply hsub
    rw [Finset.coe_biUnion]
    exact Set.mem_iUnion₂.mpr ⟨h, hh, hx⟩

theorem residueEvalInv_mem_strictHenselization (a : Ω) : S.residueEvalInv a ∈ S.strictHenselization := by
  classical
  unfold residueEvalInv
  split_ifs with h
  · exact liftFieldAlgClosure_subset_Osh h.choose_spec.1
  · exact S.strictHenselization.zero_mem

theorem div_up_ev_mem_Osh_w_nonneg' (hS : S.IsStandard) (hL1 : CoefficientFieldLifts S) {s : E} (hs : s ∈ S.strictHenselization) (h0 : S.residueEval s ≠ 0) :
    s / S.residueEvalInv (S.residueEval s) ∈ S.strictHenselization ∧ 0 ≤ S.residueValuation (s / S.residueEvalInv (S.residueEval s)) := by
  obtain ⟨L, hL⟩ := hL1.2.2.2.1
  obtain ⟨hu, hue⟩ := up_mem_liftFieldAlgClosure_ev_up_eq hL1 (hS.residueEval_mem s hs)
  have huL : S.residueEvalInv (S.residueEval s) ∈ L := by rw [← SetLike.mem_coe, hL]; exact hu
  have hu0 : S.residueEvalInv (S.residueEval s) ≠ 0 := by
    intro h; apply h0; rw [← hue, h, isStandard_ev_zero hS]
  have hiL : (S.residueEvalInv (S.residueEval s))⁻¹ ∈ L := L.inv_mem huL
  have hi : (S.residueEvalInv (S.residueEval s))⁻¹ ∈ S.liftFieldAlgClosure := by rw [← hL]; exact hiL
  have hiO := liftFieldAlgClosure_subset_Osh hi
  have hev_i : S.residueEval (S.residueEvalInv (S.residueEval s))⁻¹ = (S.residueEval s)⁻¹ := by
    have h1 := hS.residueEval_mul _ (liftFieldAlgClosure_subset_Osh hu) _ hiO
    rw [mul_inv_cancel₀ hu0, isStandard_ev_one hS, hue] at h1
    exact (eq_inv_of_mul_eq_one_right h1.symm)
  refine ⟨by rw [div_eq_mul_inv]; exact S.strictHenselization.mul_mem hs hiO, ?_⟩
  unfold residueValuation
  rw [div_eq_mul_inv, hS.residueEval_mul _ hs _ hiO, hev_i, mul_inv_cancel₀ h0]
  exact nu_nonneg_of_eq_zero_or_addValReal_nonneg' 1 (Or.inr (by simp [addValReal]))

theorem ev_ne_zero_of_isUnit_Osharp' (hS : S.IsStandard) {v : E} (hv : v ∈ S.kummerNormalization) (hv' : v⁻¹ ∈ S.kummerNormalization) (h0 : v ≠ 0) :
    S.residueEval v ≠ 0 := by
  intro h
  have h1 := hS.residueEval_mul _ (hS.kummerNormalization_le hv) _ (hS.kummerNormalization_le hv')
  rw [mul_inv_cancel₀ h0, isStandard_ev_one hS, h, zero_mul] at h1
  exact one_ne_zero h1

end StrictHenselianSetting

open StrictHenselianSetting in

theorem exists_choices_isValid {S : StrictHenselianSetting k Ω E} (hS : S.IsStandard) (hL1 : CoefficientFieldLifts S) (hL3 : MemScaledHenselizationForLargeExponents S) (hL4 : ScaledHenselizationPassesDown S)
    (hmax : S.KerEvSpannedByN) {nb : ℕ} (beta : Fin nb → E) (hbA : ∀ j, beta j ∈ S.affineRing)
    (hbn : (∀ j, (1 : EReal) ≤ S.residueValuation (beta j)) ∧ ∃ j, S.residueValuation (beta j) = 1)
    (fpi : E) (hfpiA : fpi ∈ S.affineRing)
    (hfpiβ : ∃ N : ℕ, 0 < N ∧ ∃ a : Fin nb → E, (∀ j, a j ∈ S.affineRing) ∧ fpi ^ N = ∑ j, a j * beta j)
    (api : Fin S.dim → ℕ)
    (hv3 : (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → 0 < api i) ∧ (∀ i : Fin S.dim, S.numRoots ≤ (i : ℕ) → api i = 0) ∧
      fpi / ∏ i, S.regularParams i ^ api i ∈ S.kummerNormalization ∧ fpi / ∏ i, S.regularParams i ^ api i ≠ 0 ∧
      (fpi / ∏ i, S.regularParams i ^ api i)⁻¹ ∈ S.kummerNormalization) :
    ∃ Ch : ExpansionChoices S, ∃ h : Ch.numIdealGenerators = nb, Ch.IsValid ∧ (∀ j, Ch.idealGenerators j = beta (Fin.cast h j)) ∧ Ch.boundaryEquation = fpi ∧
      Ch.boundaryExponent = api := by
  classical
  obtain ⟨fpc, aij, Bco, eli, elll, hexp_fp, hexp_a, hexp_e, hcoef⟩ := StrictHenselianSetting.exists_expansions hS hL1 hmax
  obtain ⟨genA, hgenA⟩ := hS.affineRing_fg
  have hbc : ∀ j, ∃ c : Fin S.dim → E, (∀ i, c i ∈ S.strictHenselization) ∧
      (S.residueEval (beta j) = 0 → beta j = ∑ i, S.regularParams i * c i) := by
    intro j
    by_cases h0 : S.residueEval (beta j) = 0
    · obtain ⟨c, hc, he⟩ := hmax _ (StrictHenselianSetting.isStandard_O_le_Osh hS (StrictHenselianSetting.isStandard_A_le_O hS (hbA j))) h0
      exact ⟨c, hc, fun _ => he⟩
    · exact ⟨0, fun _ => S.strictHenselization.zero_mem, fun h => absurd h h0⟩
  choose betaCo hbc1 hbc2 using hbc
  choose sI hsI1 hsI2 hsI3 using StrictHenselianSetting.exists_mul_n_isIntegral' hS
  choose na nb' hna hnb he using hS.residueCoordLift_fraction
  let nd : Finset E := Finset.univ.image (fun p => (na p : E)) ∪ Finset.univ.image (fun p => (nb' p : E))
  choose Dn hDn1 hDn2 hDn3 using StrictHenselianSetting.exists_towerDenominator S
  let Mx : ℕ := ⌈∑ i, |addValReal (S.frame.valueCoord i)|⌉₊ + 1
  let Ch0 : ExpansionChoices S := ⟨fpc, aij, Bco, eli, elll, genA, nb, beta, betaCo, fpi, api, sI, nd, Dn, Mx, 0, 0, ∅⟩

  have hsr_fin : Ch0.scaledListRaw.Finite := by
    refine Set.Finite.subset ((((((((Set.finite_range (fun p => S.residueEvalInv (S.residueEval (S.derivCoordCoeff p)))).union
      (Set.finite_range (fun q : S.CoordIndex × Fin S.dim => fpc q.1 q.2))).union
      (Set.finite_range (fun i => S.residueEvalInv (S.derivParamLogResidue i)))).union
      (Set.finite_range (fun q : Fin S.dim × Fin S.dim => aij q.1 q.2))).union
      (Set.finite_range (fun l => S.residueEvalInv (S.derivParamResidue l)))).union
      (Set.finite_range (fun q : Fin S.dim × Fin S.dim => Bco q.1 q.2))).union
      (Set.finite_range (fun q : Fin S.dim × Fin S.dim => eli q.1 q.2))).union
      ((Set.finite_range (fun q : Fin S.dim × Fin S.dim × Fin S.dim => elll q.1 q.2.1 q.2.2)).union
        (Set.finite_range (fun q : Fin nb × Fin S.dim => betaCo q.1 q.2)))) ?_
    intro h hh
    rcases hh with ⟨p, rfl⟩ | ⟨p, i, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, j, rfl⟩ | ⟨l, -, rfl⟩ | ⟨l, l', rfl⟩ |
      ⟨l, i, rfl⟩ | ⟨l, l', l'', rfl⟩ | ⟨j, i, -, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, rfl⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(p, i), rfl⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨(l, l'), rfl⟩))
    · exact Or.inl (Or.inr ⟨(l, i), rfl⟩)
    · exact Or.inr (Or.inl ⟨(l, l', l''), rfl⟩)
    · exact Or.inr (Or.inr ⟨(j, i), rfl⟩)
  have hsr_mem : ∀ h ∈ Ch0.scaledListRaw, h ∈ S.strictHenselization := by
    intro h hh
    rcases hh with ⟨p, rfl⟩ | ⟨p, i, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, j, rfl⟩ | ⟨l, -, rfl⟩ | ⟨l, l', rfl⟩ |
      ⟨l, i, rfl⟩ | ⟨l, l', l'', rfl⟩ | ⟨j, i, -, rfl⟩
    · exact StrictHenselianSetting.residueEvalInv_mem_strictHenselization _
    · exact hcoef.1 p i
    · exact StrictHenselianSetting.residueEvalInv_mem_strictHenselization _
    · exact hcoef.2.1 i j
    · exact StrictHenselianSetting.residueEvalInv_mem_strictHenselization _
    · exact StrictHenselianSetting.liftFieldAlgClosure_subset_Osh (hcoef.2.2.2.2 l l')
    · exact hcoef.2.2.1 l i
    · exact hcoef.2.2.2.1 l l' l''
    · exact hbc1 j i
  obtain ⟨C, hCΓ, hC0, hCw⟩ := StrictHenselianSetting.exists_const_w_xpow_mul_nonneg hS hL1 hsr_fin.toFinset (fun h hh => hsr_mem h (hsr_fin.mem_toFinset.mp hh))
  let Ch1 : ExpansionChoices S := { Ch0 with scaleConstant := C }
  have hsl_fin : Ch1.residueNormalizedElements.Finite :=
    (((Set.finite_singleton _).union ((Set.finite_range beta).subset (by
      rintro _ ⟨j, rfl, -⟩; exact ⟨j, rfl⟩))).union (Set.finite_range _)).union nd.finite_toSet
  have hsl_mem : ∀ s ∈ Ch1.residueNormalizedElements, s ∈ S.strictHenselization ∧ S.residueEval s ≠ 0 := by
    intro s hs
    rcases hs with ((hs | ⟨j, rfl, hj⟩) | ⟨i, rfl⟩) | hs
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      exact ⟨hS.kummerNormalization_le hv3.2.2.1, StrictHenselianSetting.ev_ne_zero_of_isUnit_Osharp' hS hv3.2.2.1 hv3.2.2.2.2 hv3.2.2.2.1⟩
    · exact ⟨StrictHenselianSetting.isStandard_O_le_Osh hS (StrictHenselianSetting.isStandard_A_le_O hS (hbA j)), hj⟩
    · exact ⟨StrictHenselianSetting.isStandard_O_le_Osh hS (StrictHenselianSetting.isStandard_A_le_O hS (hsI1 i)), hsI2 i⟩
    · have hs' : s ∈ nd := hs
      simp only [nd, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hs'
      rcases hs' with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨StrictHenselianSetting.isStandard_O_le_Osh hS (StrictHenselianSetting.isStandard_A_le_O hS (na p).2), StrictHenselianSetting.ev_ne_zero_of_mem_A_not_mem_centrePrime hS _ (hna p)⟩
      · exact ⟨StrictHenselianSetting.isStandard_O_le_Osh hS (StrictHenselianSetting.isStandard_A_le_O hS (nb' p).2), StrictHenselianSetting.ev_ne_zero_of_mem_A_not_mem_centrePrime hS _ (hnb p)⟩
  have hl_fin : Ch1.requiredList.Finite :=
    ((genA.finite_toSet).union (hsl_fin.image _)).union (hsr_fin.image _)
  have hl_mem : ∀ h ∈ Ch1.requiredList, h ∈ S.strictHenselization ∧ 0 ≤ S.residueValuation h := by
    intro h hh
    rcases hh with (hh | ⟨s, hs, rfl⟩) | ⟨g, hg, rfl⟩
    · have hA : h ∈ S.affineRing := by rw [← hgenA]; exact Algebra.subset_adjoin hh
      exact ⟨StrictHenselianSetting.isStandard_O_le_Osh hS (StrictHenselianSetting.isStandard_A_le_O hS hA), hS.residueValuation_nonneg_of_mem_affineRing h hA⟩
    · exact StrictHenselianSetting.div_up_ev_mem_Osh_w_nonneg' hS hL1 (hsl_mem s hs).1 (hsl_mem s hs).2
    · refine ⟨S.strictHenselization.mul_mem (StrictHenselianSetting.X_mem_Osh_ev_X_eq hS hL1 hCΓ).1 (hsr_mem g hg), ?_⟩
      exact hCw g (hsr_fin.mem_toFinset.mpr hg)
  obtain ⟨M0, hM0Γ, hM00, hM0⟩ := StrictHenselianSetting.exists_lower_bound_mem_valuationRingScaledHenselization hL3 hl_fin.toFinset
    (fun h hh => hl_mem h (hl_fin.mem_toFinset.mp hh))
  let Ch2 : ExpansionChoices S := { Ch1 with minScale := M0 }
  obtain ⟨S0, hS0O, hS0⟩ := StrictHenselianSetting.exists_finset_mem_BqO hL4 hM0Γ hl_fin.toFinset
    (fun h hh => hM0 h hh _ fun _ => ⟨hM0Γ, le_rfl⟩)
  let Ch3 : ExpansionChoices S := { Ch2 with requiredConstants := S0 }
  refine ⟨Ch3, rfl, ?_, fun j => rfl, rfl, rfl⟩
  refine ⟨hexp_fp, hexp_a, hexp_e, hcoef, ⟨?_, hgenA⟩, hbA, hbn, fun j h0 => ⟨hbc2 j h0, hbc1 j⟩, hfpiA,
    hfpiβ, hv3, fun i => ⟨hsI1 i, hsI2 i, hsI3 i⟩, ?_, fun p a => ⟨hDn1 p a, hDn2 p a, hDn3 p a⟩, ?_,
    ⟨hCΓ, hC0, fun h hh => hCw h (hsr_fin.mem_toFinset.mpr hh)⟩,
    ⟨hM0Γ, hM00, fun h hh => hM0 h (hl_fin.mem_toFinset.mpr hh)⟩,
    ⟨hS0O, fun h hh => hS0 h (hl_fin.mem_toFinset.mpr hh)⟩⟩
  · rw [← hgenA]; exact Algebra.subset_adjoin
  · refine ⟨?_, ?_, fun p => ⟨na p, ?_, nb' p, ?_, he p⟩⟩
    · intro s hs
      have hs' : s ∈ nd := hs
      simp only [nd, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hs'
      rcases hs' with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact (na p).2
      · exact (nb' p).2
    · intro s hs
      have hs' : s ∈ nd := hs
      simp only [nd, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hs'
      rcases hs' with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact StrictHenselianSetting.ev_ne_zero_of_mem_A_not_mem_centrePrime hS _ (hna p)
      · exact StrictHenselianSetting.ev_ne_zero_of_mem_A_not_mem_centrePrime hS _ (hnb p)
    · show (na p : E) ∈ nd
      simp [nd]
    · show (nb' p : E) ∈ nd
      simp [nd]
  · refine ⟨Nat.succ_pos _, ?_⟩
    show ∑ i, |addValReal (S.frame.valueCoord i)| < ((⌈∑ i, |addValReal (S.frame.valueCoord i)|⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil (∑ i, |addValReal (S.frame.valueCoord i)|)]

end Foliation.Curves.LocalToGlobal
