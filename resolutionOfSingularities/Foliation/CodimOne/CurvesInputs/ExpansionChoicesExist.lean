import Foliation.Curves.LocalToGlobal.HenselChartStatements
import Foliation.Curves.LocalToGlobal.FinSumExpansion
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem ev_zero_of_isStandardRings (hS : S.IsStandardRings) : S.residueEval 0 = 0 := by
  have h := hS.residueEval_add 0 S.strictHenselization.zero_mem 0 S.strictHenselization.zero_mem
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem ev_one_of_isStandardRings (hS : S.IsStandardRings) : S.residueEval 1 = 1 := by
  have h := hS.residueEval_algebraMap 1
  rwa [map_one, map_one] at h

theorem ev_neg_of_isStandardRings (hS : S.IsStandardRings) {a : E} (ha : a ∈ S.strictHenselization) : S.residueEval (-a) = -S.residueEval a := by
  have h := hS.residueEval_add a ha (-a) (S.strictHenselization.neg_mem ha)
  rw [add_neg_cancel, ev_zero_of_isStandardRings hS] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem ev_sub_of_isStandardRings (hS : S.IsStandardRings) {a b : E} (ha : a ∈ S.strictHenselization) (hb : b ∈ S.strictHenselization) :
    S.residueEval (a - b) = S.residueEval a - S.residueEval b := by
  rw [sub_eq_add_neg, hS.residueEval_add a ha _ (S.strictHenselization.neg_mem hb), ev_neg_of_isStandardRings hS hb, ← sub_eq_add_neg]

theorem O_subset_K_of_isStandardRings (hS : S.IsStandardRings) : (S.localRing : Set E) ⊆ S.functionField := by
  intro z hz
  rw [hS.localRing_eq] at hz
  obtain ⟨a, b, -, rfl⟩ := hz
  exact S.functionField.div_mem (hS.affineRing_le a.2) (hS.affineRing_le b.2)

theorem O_le_Osharp_of_isStandardRings (hS : S.IsStandardRings) : S.localRing ≤ S.kummerNormalization := by
  intro z hz
  have : z ∈ (S.kummerNormalization : Set E) := by
    rw [hS.kummerNormalization_eq]
    refine ⟨?_, ?_⟩
    · have hzK : z ∈ S.functionField := O_subset_K_of_isStandardRings hS hz
      rw [show z = algebraMap S.functionField E ⟨z, hzK⟩ from rfl]
      exact IntermediateField.algebraMap_mem _ _
    · exact isIntegral_algebraMap (x := (⟨z, hz⟩ : S.localRing))
  exact this

theorem O_le_Osh_of_isStandardRings (hS : S.IsStandardRings) : S.localRing ≤ S.strictHenselization := (O_le_Osharp_of_isStandardRings hS).trans hS.kummerNormalization_le

theorem A_le_O_of_isStandardRings (hS : S.IsStandardRings) : S.affineRing ≤ S.localRing := by
  intro a ha
  have : a ∈ (S.localRing : Set E) := by
    rw [hS.localRing_eq]
    refine ⟨⟨a, ha⟩, 1, ?_, by simp⟩
    exact fun h => hS.centrePrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  exact this

theorem liftFieldAlgClosure_subset_Osh_of_isStandardRings : S.liftFieldAlgClosure ⊆ S.strictHenselization := fun _ h => h.1

theorem up_mem_liftFieldAlgClosure_and_ev_up_eq (hL1 : CoefficientFieldLifts S) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.residueEvalInv a) = a := by
  classical
  have hex : ∃ b, b ∈ S.liftFieldAlgClosure ∧ S.residueEval b = a := by
    obtain ⟨h, hh, he⟩ := hL1.2.2.2.2.2.1 a ha
    exact ⟨h, hh, he⟩
  unfold residueEvalInv
  rw [dif_pos hex]
  exact hex.choose_spec

theorem n_mem_Osh_of_isStandardRings (hS : S.IsStandardRings) (i : Fin S.dim) : S.regularParams i ∈ S.strictHenselization := hS.kummerNormalization_le (hS.regularParams_mem i)

theorem div_mem_O_of_not_mem_centrePrime (hS : S.IsStandardRings) (a b : S.affineRing) (hb : b ∉ S.centrePrime) : (a : E) / b ∈ S.localRing := by
  have : (a : E) / b ∈ (S.localRing : Set E) := by rw [hS.localRing_eq]; exact ⟨a, b, hb, rfl⟩
  exact this

theorem coe_ne_zero_of_not_mem_centrePrime (hS : S.IsStandardRings) (a : S.affineRing) (ha : a ∉ S.centrePrime) : (a : E) ≠ 0 := by
  intro h
  apply ha
  have : a = 0 := Subtype.ext h
  rw [this]; exact S.centrePrime.zero_mem

theorem residueCoordLift_mem_O_inv_mem_O (hS : S.IsStandardRings) (p : S.CoordIndex) :
    S.residueCoordLift p ∈ S.localRing ∧ (S.residueCoordLift p)⁻¹ ∈ S.localRing ∧ S.residueCoordLift p ≠ 0 := by
  obtain ⟨a, b, ha, hb, he⟩ := hS.residueCoordLift_fraction p
  have ha0 := coe_ne_zero_of_not_mem_centrePrime hS a ha
  have hb0 := coe_ne_zero_of_not_mem_centrePrime hS b hb
  refine ⟨he ▸ div_mem_O_of_not_mem_centrePrime hS a b hb, ?_, ?_⟩
  · rw [he, inv_div]; exact div_mem_O_of_not_mem_centrePrime hS b a ha
  · rw [he]; exact div_ne_zero ha0 hb0

def KerEvGeneratedByParams (S : StrictHenselianSetting k Ω E) : Prop :=
  ∀ h ∈ S.strictHenselization, S.residueEval h = 0 → ∃ c : Fin S.dim → E, (∀ i, c i ∈ S.strictHenselization) ∧ h = ∑ i, S.regularParams i * c i

theorem eq_up_ev_add_sum_n_mul (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S) (hmax : KerEvGeneratedByParams S) {h : E} (hh : h ∈ S.strictHenselization) :
    ∃ c : Fin S.dim → E, (∀ i, c i ∈ S.strictHenselization) ∧ h = S.residueEvalInv (S.residueEval h) + ∑ i, S.regularParams i * c i := by
  obtain ⟨hu, hev⟩ := StrictHenselianSetting.up_mem_liftFieldAlgClosure_and_ev_up_eq hL1 (hS.residueEval_mem h hh)
  have hm : h - S.residueEvalInv (S.residueEval h) ∈ S.strictHenselization := S.strictHenselization.sub_mem hh (liftFieldAlgClosure_subset_Osh_of_isStandardRings hu)
  have h0 : S.residueEval (h - S.residueEvalInv (S.residueEval h)) = 0 := by rw [ev_sub_of_isStandardRings hS hh (liftFieldAlgClosure_subset_Osh_of_isStandardRings hu), hev, sub_self]
  obtain ⟨c, hc, he⟩ := hmax _ hm h0
  exact ⟨c, hc, by rw [← he]; ring⟩

theorem ev_ne_zero_of_not_mem_centrePrime (hS : S.IsStandardRings) (a : S.affineRing) (ha : a ∉ S.centrePrime) : S.residueEval a ≠ 0 := by
  have hO : (a : E) ∈ S.localRing := A_le_O_of_isStandardRings hS a.2
  rw [hS.residueEval_eq_residueMap _ hO]
  intro h
  rcases (hS.residueMap_eq_zero_iff _ hO).mp h with h0 | hinv
  · exact coe_ne_zero_of_not_mem_centrePrime hS a ha h0
  · apply hinv
    have := div_mem_O_of_not_mem_centrePrime hS 1 a ha
    rwa [OneMemClass.coe_one, one_div] at this

theorem exists_mul_n_isIntegral (hS : S.IsStandardRings) (i : Fin S.dim) :
    ∃ s ∈ S.affineRing, S.residueEval s ≠ 0 ∧ IsIntegral S.affineRing (s * S.regularParams i) := by
  classical
  haveI := hS.centrePrime_isPrime
  letI : Algebra S.affineRing S.localRing := (Subalgebra.inclusion (A_le_O_of_isStandardRings hS)).toRingHom.toAlgebra
  haveI : IsScalarTower S.affineRing S.localRing E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization S.centrePrime.primeCompl S.localRing := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      have hinv : ((y : E))⁻¹ ∈ S.localRing := by
        have := div_mem_O_of_not_mem_centrePrime hS 1 y hy
        rwa [OneMemClass.coe_one, one_div] at this
      refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : S.localRing) (Subtype.ext ?_)
      show (y : E) * (y : E)⁻¹ = 1
      exact mul_inv_cancel₀ (coe_ne_zero_of_not_mem_centrePrime hS y hy)
    · intro z
      have hz : (z : E) ∈ (S.localRing : Set E) := z.2
      rw [hS.localRing_eq] at hz
      obtain ⟨a, b', hb, he⟩ := hz
      refine ⟨⟨a, ⟨b', hb⟩⟩, Subtype.ext ?_⟩
      show (z : E) * b' = a
      rw [he, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem_centrePrime hS b' hb)]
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
  refine ⟨m, m.2, ev_ne_zero_of_not_mem_centrePrime hS m hm, ?_⟩
  exact hmi

open IntermediateField.algebraAdjoinAdjoin in

theorem exists_denominator_over_lower_tower (S : StrictHenselianSetting k Ω E) (p : S.extendedTower.Index) (a : Ω) :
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

theorem nu_nonneg_of_eq_zero_or_addValReal_nonneg (a : Ω) (h : a = 0 ∨ 0 ≤ addValReal a) : 0 ≤ addVal a := by
  classical
  unfold addVal
  by_cases ha : a = 0
  · rw [if_pos ha]; exact le_top
  · rw [if_neg ha]
    rcases h with h | h
    · exact absurd h ha
    · exact EReal.coe_nonneg.mpr h

theorem addValReal_mul_eq_add {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0) : addValReal (a * b) = addValReal a + addValReal b := by
  unfold addValReal
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]; ring

theorem X_mem_Osh_and_ev_X_eq_xpow (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S) {C : ℝ} (hC : C ∈ divisibleValueGroup S.residueField) :
    S.liftedMonomial C ∈ S.strictHenselization ∧ S.residueEval (S.liftedMonomial C) = S.frame.valuePow C := by
  obtain ⟨h1, h2⟩ := StrictHenselianSetting.up_mem_liftFieldAlgClosure_and_ev_up_eq hL1 (hS.frame_standard.2.valuePow_mem C hC)
  exact ⟨liftFieldAlgClosure_subset_Osh_of_isStandardRings h1, h2⟩

theorem exists_pos_mem_divisibleValueGroup (hS : S.IsStandardRings) : ∃ γ ∈ divisibleValueGroup S.residueField, 0 < γ := by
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

theorem exists_divisibleValueGroup_w_X_mul_nonneg (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S) (F : Finset E) (hF : ∀ h ∈ F, h ∈ S.strictHenselization) :
    ∃ C ∈ divisibleValueGroup S.residueField, 0 ≤ C ∧ ∀ h ∈ F, 0 ≤ S.residueValuation (S.liftedMonomial C * h) := by
  classical
  obtain ⟨γ, hγ, hγ0⟩ := exists_pos_mem_divisibleValueGroup hS
  set B : ℝ := ∑ h ∈ F, |addValReal (S.residueEval h)| with hB
  obtain ⟨N, hN⟩ := exists_nat_ge (B / γ)
  have hNγ : B ≤ (N : ℝ) * γ := by rwa [div_le_iff₀ hγ0] at hN
  refine ⟨(N : ℝ) * γ, ?_, by positivity, fun h hh => ?_⟩
  · have : ((N : ℚ) • γ) = (N : ℝ) * γ := by rw [Rat.smul_def]; push_cast; ring
    rw [← this]; exact Submodule.smul_mem _ _ hγ
  · have hC : (N : ℝ) * γ ∈ divisibleValueGroup S.residueField := by
      have : ((N : ℚ) • γ) = (N : ℝ) * γ := by rw [Rat.smul_def]; push_cast; ring
      rw [← this]; exact Submodule.smul_mem _ _ hγ
    obtain ⟨hX, hXe⟩ := X_mem_Osh_and_ev_X_eq_xpow hS hL1 hC
    unfold residueValuation
    rw [hS.residueEval_mul _ hX _ (hF h hh), hXe]
    apply nu_nonneg_of_eq_zero_or_addValReal_nonneg
    by_cases h0 : S.residueEval h = 0
    · left; rw [h0, mul_zero]
    · right
      have hx0 : S.frame.valuePow ((N : ℝ) * γ) ≠ 0 := hS.frame_standard.2.valuePow_ne_zero _ hC
      rw [addValReal_mul_eq_add hx0 h0, hS.frame_standard.2.addValReal_valuePow _ hC]
      have h1 : |addValReal (S.residueEval h)| ≤ B := by
        rw [hB]
        exact Finset.single_le_sum (f := fun h => |addValReal (S.residueEval h)|) (fun _ _ => abs_nonneg _) hh
      have h2 := neg_abs_le (addValReal (S.residueEval h))
      linarith

theorem exists_divisibleValueGroup_bound_mem_valuationRingScaledHenselization (hL3 : MemScaledHenselizationForLargeExponents S) (F : Finset E) (hF : ∀ h ∈ F, h ∈ S.strictHenselization ∧ 0 ≤ S.residueValuation h) :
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

theorem exists_finset_normLeOneIn_of_scaledHenselizationPassesDown (hL4 : ScaledHenselizationPassesDown S) {M0 : ℝ} (hM0 : M0 ∈ divisibleValueGroup S.residueField) (F : Finset E)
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

theorem up_mem_Osh_of_isStandardRings (a : Ω) : S.residueEvalInv a ∈ S.strictHenselization := by
  classical
  unfold residueEvalInv
  split_ifs with h
  · exact liftFieldAlgClosure_subset_Osh_of_isStandardRings h.choose_spec.1
  · exact S.strictHenselization.zero_mem

theorem div_up_ev_mem_Osh_w_nonneg (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S) {s : E} (hs : s ∈ S.strictHenselization) (h0 : S.residueEval s ≠ 0) :
    s / S.residueEvalInv (S.residueEval s) ∈ S.strictHenselization ∧ 0 ≤ S.residueValuation (s / S.residueEvalInv (S.residueEval s)) := by
  obtain ⟨L, hL⟩ := hL1.2.2.2.1
  obtain ⟨hu, hue⟩ := StrictHenselianSetting.up_mem_liftFieldAlgClosure_and_ev_up_eq hL1 (hS.residueEval_mem s hs)
  have huL : S.residueEvalInv (S.residueEval s) ∈ L := by rw [← SetLike.mem_coe, hL]; exact hu
  have hu0 : S.residueEvalInv (S.residueEval s) ≠ 0 := by
    intro h; apply h0; rw [← hue, h, ev_zero_of_isStandardRings hS]
  have hiL : (S.residueEvalInv (S.residueEval s))⁻¹ ∈ L := L.inv_mem huL
  have hi : (S.residueEvalInv (S.residueEval s))⁻¹ ∈ S.liftFieldAlgClosure := by rw [← hL]; exact hiL
  have hiO := liftFieldAlgClosure_subset_Osh_of_isStandardRings hi
  have hev_i : S.residueEval (S.residueEvalInv (S.residueEval s))⁻¹ = (S.residueEval s)⁻¹ := by
    have h1 := hS.residueEval_mul _ (liftFieldAlgClosure_subset_Osh_of_isStandardRings hu) _ hiO
    rw [mul_inv_cancel₀ hu0, ev_one_of_isStandardRings hS, hue] at h1
    exact (eq_inv_of_mul_eq_one_right h1.symm)
  refine ⟨by rw [div_eq_mul_inv]; exact S.strictHenselization.mul_mem hs hiO, ?_⟩
  unfold residueValuation
  rw [div_eq_mul_inv, hS.residueEval_mul _ hs _ hiO, hev_i, mul_inv_cancel₀ h0]
  exact nu_nonneg_of_eq_zero_or_addValReal_nonneg 1 (Or.inr (by simp [addValReal]))

theorem ev_ne_zero_of_isUnit_Osharp (hS : S.IsStandardRings) {v : E} (hv : v ∈ S.kummerNormalization) (hv' : v⁻¹ ∈ S.kummerNormalization) (h0 : v ≠ 0) :
    S.residueEval v ≠ 0 := by
  intro h
  have h1 := hS.residueEval_mul _ (hS.kummerNormalization_le hv) _ (hS.kummerNormalization_le hv')
  rw [mul_inv_cancel₀ h0, ev_one_of_isStandardRings hS, h, zero_mul] at h1
  exact one_ne_zero h1

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
