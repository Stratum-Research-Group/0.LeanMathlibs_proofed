import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.CenterRingRestriction
import Desingularization.LogResolution.ThickLocalUniformization.BoundedMultipliers
open IntermediateField Cardinal Polynomial Filter Topology
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) (j : Fin C.c)

def ShiftsOfRadiusAreGradedTrivial (s : ℝ) : Prop := ∀ (P Q : C.R →ₐ[k] Ω) (b : Ω), (∀ f : C.R, ‖P f‖ = ‖(f : Ω)‖) → ‖b‖ ≤ s → IsCenterRingShift C j P b s Q →
  ∀ f : C.R, (f : Ω) ≠ 0 → ‖Q f - P f‖ < ‖(f : Ω)‖

theorem IsCenterRingShift.mono {P Q : C.R →ₐ[k] Ω} {b : Ω} {β β' : ℝ} (h : IsCenterRingShift C j P b β Q) (hβ : β ≤ β') : IsCenterRingShift C j P b β' Q :=
  ⟨fun f => (h.1 f).trans hβ, h.2⟩

theorem isGaussOfRadius_restrictToCenterRing {P : K →ₐ[k] Ω} {b : Ω} {s : ℝ} (h : IsGaussOfRadius (P : K →+* Ω) b s) : IsGaussOfRadius (restrictToCenterRing C P : C.R →+* Ω) b s :=
  h.comp (Subalgebra.inclusion (centerRing_le_toSubalgebra C) : C.R →+* K)

theorem norm_restrictToCenterRing_val (f : C.R) : ‖restrictToCenterRing C K.val f‖ = ‖(f : Ω)‖ := rfl

theorem exists_isGaussOfRadius {c : Cardinal.{u}} (hB : IsCardinalSaturated k Ω c) (hK : #K < c) {s : ℝ} (hs : 0 < s) : ∃ b, IsGaussOfRadius (K.val : K →+* Ω) b s := by
  obtain ⟨b, hb⟩ := hB.gauss K hK 1 (fun _ => ⟨s, hs.le⟩) fun _ => hs
  have : b = ![b 0] := by funext i; fin_cases i; rfl
  rw [this] at hb
  exact ⟨b 0, isGaussOfRadius_of_isGaussTuple hb⟩

variable (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) [PerfectField k]
  [CompleteSpace Ω]
include hk p

theorem isCenterRingShift_norm_radius {P Q : C.R →ₐ[k] Ω} (hP : ∀ f : C.R, ‖P f‖ = ‖(f : Ω)‖) {b : Ω} {β : ℝ} (hb : ‖b‖ < 1) (hβ : β < 1)
    (h : IsCenterRingShift C j P b β Q) : IsCenterRingShift C j P b ‖b‖ Q := by
  obtain ⟨Q₀, h0, hu⟩ := exists_isCenterRingShift_unique p hk C j P (isCentred_of_norm_eq C hP) b hb
  rwa [hu Q β hβ h]

theorem exists_isCenterRingShift {b : Ω} {s : ℝ} (hs : s < 1) (hG : IsGaussOfRadius (K.val : K →+* Ω) b s) :
    ∃ Q : K →ₐ[k] Ω, IsCenterRingShift C j (restrictToCenterRing C K.val) b s (restrictToCenterRing C Q) := by
  obtain ⟨Q₀, h0, -⟩ := exists_isCenterRingShift_unique p hk C j (restrictToCenterRing C K.val) (isCentred_of_norm_eq C (norm_restrictToCenterRing_val C)) b (hG.1.trans_lt hs)
  rw [hG.1] at h0
  obtain ⟨Q, rfl⟩ := exists_restrictToCenterRing_eq C Q₀ fun f hf => by
    rw [← norm_pos_iff]; exact (norm_pos_iff.2 hf).trans_le (norm_le_norm_of_isCenterRingShift p hk C j hs (norm_restrictToCenterRing_val C) (isGaussOfRadius_restrictToCenterRing C hG) h0 f)
  exact ⟨Q, h0⟩

omit [PerfectField k] [CompleteSpace Ω] in
theorem shiftsOfRadiusAreGradedTrivial_of_isCenterRingShift {b : Ω} {s : ℝ} (hs : s < 1) (hG : IsGaussOfRadius (K.val : K →+* Ω) b s) {Q : C.R →ₐ[k] Ω}
    (h : IsCenterRingShift C j (restrictToCenterRing C K.val) b s Q) (hQ : ∀ f : C.R, (f : Ω) ≠ 0 → ‖Q f - f‖ < ‖(f : Ω)‖) : ShiftsOfRadiusAreGradedTrivial C j s :=
  fun _ _ _ hP hb h' f hf => (norm_sub_le_of_isCenterRingShift p hk C j hs (norm_restrictToCenterRing_val C) hP (isGaussOfRadius_restrictToCenterRing C hG) hb h h' f).trans_lt (hQ f hf)

theorem norm_sub_lt_of_norm_coords_sub_le {g : Subfield Ω} (hE : HasLocalMonomialization g (normValuation Ω) K) (C' : ValuationChart (normValuation Ω) K) (hG : C'.IsCenterOfFiniteType g) (hle : C'.infLogJacobianNorm ≤ 1)
    (Q : K →ₐ[k] Ω) (δ : ℝ≥0) (hδ : δ < C'.infLogJacobianNorm ^ 2) (θ : ℝ) (hθ : θ < 1) (h1 : ∀ f : C'.R, ‖Q (toField C' f) - f‖ ≤ θ)
    (h2 : ∀ i, ‖Q (toField C' (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C' i)) - C'.coords i‖ ≤ δ * ‖C'.logNormalizer i‖) (f : K) (hf : f ≠ 0) : ‖Q f - f‖ < ‖(f : Ω)‖ := by
  have hLogJacobianPointProps := (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.logJacobian_and_point_properties_of_perfectField p (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.chartCoordsSpanPBasis_of_charP (w := normValuation Ω) p hk) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.monomialProperties_of_charP p hk)
    (letI := Desingularization.PerfectBaseField.of_perfectField k; Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.existsUniqueDualDerivations_of_charP p hk) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.localUniformizationIffMonomialCharts_of_charP p hk) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk)).2.2.2.2.2.2.2.2
  obtain ⟨Q', hQ', hb⟩ := hLogJacobianPointProps g K hE C' hG (centerRing_le_toSubalgebra C') Ω (normValuation Ω) (ValuationTransport.isCompleteValuation_nnnormValuation Ω) K.val (restrictToCenterRing C' Q) δ (fun _ => rfl)
    ⟨⟨θ.toNNReal, by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']; exact max_lt hθ zero_lt_one,
      fun f => normValuation_le_iff.2 ((h1 f).trans (Real.le_coe_toNNReal θ))⟩, fun i f n e en => by
        have : f = Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C' i := Subtype.ext e
        subst this
        refine normValuation_le_iff.2 ((h2 i).trans (le_of_eq ?_))
        rw [← en]; rfl⟩ hδ
  have e : Q' = Q := eq_of_restrictToCenterRing_eq C' (AlgHom.ext hQ')
  have h := hb f
  rw [e, ← NNReal.coe_le_coe] at h
  simp only [NNReal.coe_mul, coe_normValuation] at h
  have h0 : 0 < ‖(f : Ω)‖ := norm_pos_iff.2 fun e => hf (Subtype.ext e)
  have a1 : (δ : ℝ) < C'.infLogJacobianNorm ^ 2 := by exact_mod_cast hδ
  have a2 : (C'.infLogJacobianNorm : ℝ) ≤ 1 := by exact_mod_cast hle
  have a3 : (0 : ℝ) ≤ C'.infLogJacobianNorm := NNReal.coe_nonneg _
  have a4 : (0 : ℝ) ≤ δ := NNReal.coe_nonneg _
  have h' : ‖Q f - f‖ * C'.infLogJacobianNorm ≤ δ * ‖(f : Ω)‖ := h
  by_contra hn
  have := not_lt.1 hn
  have a5 : (δ : ℝ) < C'.infLogJacobianNorm := by nlinarith
  nlinarith

theorem existsSeparatingRadius : ExistsSeparatingRadius k Ω := by
  classical
  intro c hB g K hK hE hT C hCG j
  have hC4 := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.logJacobian_and_point_properties_of_perfectField p (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.chartCoordsSpanPBasis_of_charP (w := normValuation Ω) p hk) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.monomialProperties_of_charP p hk)
    (letI := Desingularization.PerfectBaseField.of_perfectField k; Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.existsUniqueDualDerivations_of_charP p hk) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.localUniformizationIffMonomialCharts_of_charP p hk) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk)
  obtain ⟨hE1, -, hE3, hE4⟩ := hC4.2.2.1 g K hE C hCG
  haveI : CharP K p := (RingHom.charP_iff_charP K.val.toRingHom p).2 inferInstance
  let y := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C (Sum.inr (Sum.inl j))
  have hy1 : ‖(y : Ω)‖ < 1 := normValuation_lt_iff.1 (C.y_mem j).2
  have hy0 : (y : Ω) ≠ 0 := fun e => FrobeniusComponents.ne_zero_of_isPBasis (p := p) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.isPBasis_comp_equiv (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.finIdxEquiv C) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.isPBasis_coordInField (p := p) C))
    ((Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.finIdxEquiv C).symm (Sum.inr (Sum.inl j))) (Subtype.ext (by
      rw [Function.comp_apply, Equiv.apply_symm_apply]; exact e))
  let A : Set ℝ := {s | 0 < s ∧ s < 1 ∧ ShiftsOfRadiusAreGradedTrivial C j s}
  have hub : ∀ s ∈ A, s ≤ ‖(y : Ω)‖ := fun s hs => by
    obtain ⟨b, hG⟩ := exists_isGaussOfRadius hB hK hs.1
    obtain ⟨Q, h⟩ := exists_isCenterRingShift C j p hk hs.2.1 hG
    have := hs.2.2 _ _ b (norm_restrictToCenterRing_val C) hG.1.le h y hy0
    rw [h.2, if_pos rfl, add_sub_cancel_left, hG.1] at this
    exact this.le
  have hdown : ∀ s ∈ A, ∀ s', s' ≤ s → ShiftsOfRadiusAreGradedTrivial C j s' := fun s hs s' h P Q b hP hb h' =>
    hs.2.2 P Q b hP (hb.trans h) (h'.mono C j h)
  have hne : A.Nonempty := by
    have e0 : (0 : ℝ≥0) < C.infLogJacobianNorm ^ 2 := pow_pos (hE3 hT) 2
    obtain ⟨δ, h0, hδ⟩ := exists_between e0
    have hδ1 : (δ : ℝ) < 1 := by exact_mod_cast hδ.trans_le (pow_le_one₀ zero_le' hE1)
    obtain ⟨b, hG⟩ := exists_isGaussOfRadius hB hK (s := δ) (by exact_mod_cast h0)
    obtain ⟨Q, h⟩ := exists_isCenterRingShift C j p hk hδ1 hG
    refine ⟨δ, by exact_mod_cast h0, hδ1, shiftsOfRadiusAreGradedTrivial_of_isCenterRingShift C j p hk hδ1 hG h fun f hf => ?_⟩
    refine norm_sub_lt_of_norm_coords_sub_le p hk hE C hCG hE1 Q δ hδ δ hδ1 h.1 (fun i => ?_) (toField C f) fun e => hf (congrArg Subtype.val e)
    have := h.2 i
    rw [restrictToCenterRing_apply] at this
    rw [this]
    erw [add_sub_cancel_left]
    split_ifs with hi
    · subst hi; simp [ValuationChart.logNormalizer, hG.1]
    · rw [norm_zero]; positivity
  set r := sSup A with hr
  have hbd : BddAbove A := ⟨_, hub⟩
  have hr0 : 0 < r := by obtain ⟨s, hs⟩ := hne; exact hs.1.trans_le (le_csSup hbd hs)
  have hr1 : r < 1 := (csSup_le hne hub).trans_lt hy1
  have hlt : ∀ s, s < r → ShiftsOfRadiusAreGradedTrivial C j s := fun s hs => by
    obtain ⟨s', h1, h2⟩ := exists_lt_of_lt_csSup hne hs; exact hdown s' h1 s h2.le
  obtain ⟨b, hG⟩ := exists_isGaussOfRadius hB hK hr0
  obtain ⟨Q, hQ⟩ := exists_isCenterRingShift C j p hk hr1 hG
  have hone : ∀ f : C.R, ‖(f : Ω)‖ ≤ 1 := fun f => normValuation_le_iff.1 (C.valuation_le_one f.2)
  have weak : ∀ f : C.R, (f : Ω) ≠ 0 → ∃ F : Polynomial C.R, F.coeff 0 = f ∧
      ‖Q (toField C f) - F.eval₂ (restrictToCenterRing C K.val : C.R →+* Ω) b‖ < ‖(f : Ω)‖ ∧
      ∀ e, ‖((F.coeff e : C.R) : Ω)‖ * r ^ e ≤ ‖(f : Ω)‖ := fun f hf => by
    obtain ⟨N, hN⟩ := exists_pow_pow_lt p hr0.le hr1 (norm_pos_iff.2 hf)
    obtain ⟨F, h0, hF⟩ := exists_polynomial_approx_of_isCenterRingShift p hk C j N f
    refine ⟨F, h0, (hF _ _ b r hr1 hone hQ).trans_lt hN, fun e => ?_⟩
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp [h0]
    have hc : Tendsto (fun s : ℝ => ‖((F.coeff e : C.R) : Ω)‖ * s ^ e) (𝓝[<] r) (𝓝 (‖((F.coeff e : C.R) : Ω)‖ * r ^ e)) :=
      ((continuous_const.mul (continuous_pow e)).tendsto r).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsLT hr0] with s hs
    obtain ⟨b', hG'⟩ := exists_isGaussOfRadius hB hK hs.1
    obtain ⟨Q', h'⟩ := exists_isCenterRingShift C j p hk (hs.2.trans hr1) hG'
    have := norm_coeff_mul_pow_le_of_isGaussOfRadius C (isGaussOfRadius_restrictToCenterRing C hG') h0 (((hF _ _ b' r hr1 hone (h'.mono C j hs.2.le))).trans hN.le)
      (hlt s hs.2 _ _ b' (norm_restrictToCenterRing_val C) hG'.1.le h' f hf).le e
    rwa [coeff_sub, coeff_C_ne_zero he.ne', sub_zero] at this
  have hisoR : ∀ f : C.R, ‖Q (toField C f)‖ = ‖(f : Ω)‖ := fun f => by
    by_cases hf : (f : Ω) = 0
    · rw [show toField C f = 0 from Subtype.ext hf, map_zero, hf]
    refine le_antisymm ?_ (norm_le_norm_of_isCenterRingShift p hk C j hr1 (norm_restrictToCenterRing_val C) (isGaussOfRadius_restrictToCenterRing C hG) hQ f)
    obtain ⟨F, -, h1, h2⟩ := weak f hf
    have := norm_sub_le_max_norm_sub (Q (toField C f)) (F.eval₂ (restrictToCenterRing C K.val : C.R →+* Ω) b) 0
    rw [sub_zero, sub_zero] at this
    exact this.trans (max_le h1.le (norm_eval₂_le_of_norm_coeff_mul_pow_le _ F b hG.1.le (norm_nonneg _) h2))
  have hiso : ∀ f : K, ‖Q f‖ = ‖(f : Ω)‖ := fun f => by
    obtain ⟨n, d, -, rfl⟩ := exists_eq_toField_div C f
    rw [map_div₀, norm_div, hisoR, hisoR]; push_cast; rw [norm_div]; rfl
  have hgood : ShiftsOfRadiusAreGradedTrivial C j r := shiftsOfRadiusAreGradedTrivial_of_isCenterRingShift C j p hk hr1 hG hQ fun f hf => by
    obtain ⟨F, h0, h1, h2⟩ := weak f hf
    exact norm_toField_sub_lt_of_isCenterRingShift C hk j hr1 hG hQ hiso f hf F h0 h1 h2
  refine ⟨⟨r, hr0.le⟩, hr0, hr1, fun P b' hP hb' => ?_, fun P b' Q' hP hG' hS hN => ?_⟩
  · have hb : ‖b'‖ ≤ r := hb'
    obtain ⟨Q₀, h0, -⟩ := exists_isCenterRingShift_unique p hk C j (restrictToCenterRing C P) (isCentred_of_norm_eq C (norm_restrictToCenterRing_apply C hP)) b' (hb.trans_lt hr1)
    have hs := hgood _ _ b' (norm_restrictToCenterRing_apply C hP) hb (h0.mono C j hb)
    obtain ⟨Q', rfl⟩ := exists_restrictToCenterRing_eq C Q₀ fun f hf e => by
      have := hs f hf; rw [e, zero_sub, norm_neg, norm_restrictToCenterRing_apply C hP] at this; exact lt_irrefl _ this
    refine ⟨Q', ⟨⟨r, hr1, fun f hf => (h0.1 ⟨f, hf⟩).trans hb⟩, fun i f e => ?_⟩, sameGraded_of_norm_sub_lt C hP hs⟩
    have : f = toField C (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C i) := Subtype.ext e
    rw [this]; exact h0.2 i
  · obtain ⟨θ₀, hθ₀, hN⟩ := hN
    obtain ⟨⟨β, hβ, hS1⟩, hS2⟩ := hS
    have hG1 := isGaussOfRadius_of_isGaussTuple hG'
    have hsh : IsCenterRingShift C j (restrictToCenterRing C P) b' r (restrictToCenterRing C Q') := by
      have := isCenterRingShift_norm_radius C j p hk (norm_restrictToCenterRing_apply C hP) (hG1.1.trans_lt hr1) hβ
        (Q := restrictToCenterRing C Q') ⟨fun f => hS1 (toField C f) f.2, fun i => hS2 i _ rfl⟩
      rwa [hG1.1] at this
    set θ := max θ₀ r with hθ
    have hθ1 : θ < 1 := max_lt hθ₀ hr1
    have hθ0 : 0 < θ := hr0.trans_le (le_max_right _ _)
    have hnear : ∀ f : C.R, ‖restrictToCenterRing C Q f - restrictToCenterRing C K.val f‖ ≤ θ * ‖(f : Ω)‖ := fun f =>
      (norm_sub_le_of_isCenterRingShift p hk C j hr1 (norm_restrictToCenterRing_apply C hP) (norm_restrictToCenterRing_val C) (isGaussOfRadius_restrictToCenterRing C hG1) hG.1.le hsh hQ f).trans ((hN (toField C f)).trans (by
        rw [← restrictToCenterRing_apply, norm_restrictToCenterRing_apply C hP]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    obtain ⟨θ', hθ', hθ'1⟩ := exists_between hθ1
    obtain ⟨δ, rfl⟩ : ∃ δ : ℝ≥0, (δ : ℝ) = θ' := ⟨θ'.toNNReal, Real.coe_toNNReal _ (hθ0.trans hθ').le⟩
    set θ' : ℝ := (δ : ℝ)
    obtain ⟨C', hLE, hC'⟩ := hE4 hT (NNReal.sqrt δ) (by
      rw [← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt]; exact hθ'1)
    have hG'' : C'.IsCenterOfFiniteType g := (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk g K C').2 C hCG hLE
    have hδ : δ < C'.infLogJacobianNorm ^ 2 := by
      rwa [← NNReal.sqrt_sq C'.infLogJacobianNorm, NNReal.sqrt_lt_sqrt] at hC'
    obtain ⟨r₁, hr₁, hr₁1⟩ := exists_between hr1
    have ev1 : ∀ f : C.R, ∀ᶠ s in 𝓝 r, ∀ b' (Q' : K →ₐ[k] Ω), ‖b'‖ ≤ s → IsCenterRingShift C j (restrictToCenterRing C K.val) b' s (restrictToCenterRing C Q') →
        ‖Q' (toField C f) - f‖ ≤ θ' * ‖(f : Ω)‖ := fun f => by
      by_cases hf : (f : Ω) = 0
      · exact Eventually.of_forall fun s b' Q' _ _ => by rw [show toField C f = 0 from Subtype.ext hf, hf]; simp
      have hf0 := norm_pos_iff.2 hf
      obtain ⟨N, hN⟩ := exists_pow_pow_lt p (hr0.trans hr₁).le hr₁1 (mul_pos hθ0 hf0)
      obtain ⟨F, h0, hF⟩ := exists_polynomial_approx_of_isCenterRingShift p hk C j N f
      have hc := norm_coeff_mul_pow_le_of_isGaussOfRadius C (isGaussOfRadius_restrictToCenterRing C hG) h0 ((hF _ _ b r₁ hr₁1 hone (hQ.mono C j hr₁.le)).trans hN.le) (hnear f)
      set G := F - Polynomial.C f
      have lt1 : θ * ‖(f : Ω)‖ < θ' * ‖(f : Ω)‖ := mul_lt_mul_of_pos_right hθ' hf0
      have e1 : ∀ᶠ s in 𝓝 r, ∀ e ∈ Finset.range (G.natDegree + 1), ‖((G.coeff e : C.R) : Ω)‖ * s ^ e < θ' * ‖(f : Ω)‖ :=
        (eventually_all_finset _).2 fun e _ =>
          ((continuous_const.mul (continuous_pow e)).tendsto r).eventually (gt_mem_nhds ((hc e).trans_lt lt1))
      filter_upwards [e1, gt_mem_nhds hr₁] with s h1 h2 b' Q' hb' h'
      have a1 := (hF _ _ b' r₁ hr₁1 hone (h'.mono C j h2.le)).trans (hN.le.trans lt1.le)
      have a2 := norm_eval₂_le_of_norm_coeff_mul_pow_le (restrictToCenterRing C K.val : C.R →+* Ω) G b' hb' (M := θ' * ‖(f : Ω)‖) ((mul_pos hθ0 hf0).le.trans lt1.le)
        fun e => by
          by_cases he : e ∈ Finset.range (G.natDegree + 1)
          · exact (h1 e he).le
          · rw [coeff_eq_zero_of_natDegree_lt (by simpa using he), map_zero, norm_zero, zero_mul]
            exact (mul_pos hθ0 hf0).le.trans lt1.le
      rw [eval₂_sub, eval₂_C] at a2
      exact (norm_sub_le_max_norm_sub _ _ _).trans (max_le a1 a2)
    have ev2 : ∀ f : K, ∀ᶠ s in 𝓝 r, ∀ b' (Q' : K →ₐ[k] Ω), ‖b'‖ ≤ s → IsCenterRingShift C j (restrictToCenterRing C K.val) b' s (restrictToCenterRing C Q') →
        ‖Q' f - f‖ ≤ θ' * ‖(f : Ω)‖ := fun f => by
      obtain ⟨n, d, hd, rfl⟩ := exists_eq_toField_div C f
      filter_upwards [ev1 n, ev1 d] with s h1 h2 b' Q' hb' h'
      rw [map_div₀]; push_cast
      exact norm_div_sub_div_le hθ'1 hd (h1 b' Q' hb' h') (h2 b' Q' hb' h')
    obtain ⟨B, hBa, hBR⟩ := hG''
    obtain ⟨S, hS⟩ := hBa.exists_finset_eq_adjoin_union
    have hSubsetB : ∀ z ∈ S, z ∈ B := fun z hz => hS ▸ Algebra.subset_adjoin (Or.inr hz)
    have e1 := (eventually_all_finset S.attach).2 fun z _ => ev2 ⟨z.1, hBa.le_toSubalgebra (hSubsetB _ z.2)⟩
    have e2 := eventually_all.2 fun i => ev2 (toField C' (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C' i))
    obtain ⟨s, ⟨h1, h2, h3⟩, hs⟩ := (((e1.and (e2.and (gt_mem_nhds hr1))).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi r))).and
      self_mem_nhdsWithin).exists
    have hs0 : 0 < s := hr0.trans hs
    obtain ⟨b₁, hG₁⟩ := exists_isGaussOfRadius hB hK hs0
    obtain ⟨Q₁, hQ₁⟩ := exists_isCenterRingShift C j p hk h3 hG₁
    set θ₂ := max θ' s
    have hθ₂ : θ₂ < 1 := max_lt hθ'1 h3
    have hB1 : ∀ z ∈ B, ‖z‖ ≤ 1 := fun z hz => normValuation_le_iff.1 (hBa.2.1 z hz)
    have onB : ∀ z (hz : z ∈ B), ‖Q₁ ⟨z, hBa.le_toSubalgebra hz⟩ - z‖ ≤ θ₂ := by
      intro z hz
      have hz' := hz
      rw [hS] at hz'
      induction hz' using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with hx | hx
        · obtain ⟨B₀, hB₀, hR₀⟩ := hCG
          have : x ∈ C.R := by rw [← SetLike.mem_coe, hR₀]; exact le_centerSubalgebra B₀ (hB₀.ground_subset x hx)
          exact (hQ₁.1 ⟨x, this⟩).trans (le_max_right _ _)
        · refine (h1 ⟨x, hx⟩ (Finset.mem_attach _ _) b₁ Q₁ hG₁.1.le hQ₁).trans (le_max_of_le_left ?_)
          nlinarith [hB1 x hz, hθ0.trans hθ']
      | algebraMap c => rw [show (⟨_, hBa.le_toSubalgebra hz⟩ : K) = algebraMap k K c from rfl, AlgHom.commutes]; simp [θ₂, hs0.le]
      | add x y hx hy ihx ihy =>
        have hx' : x ∈ B := hS ▸ hx
        have hy' : y ∈ B := hS ▸ hy
        rw [show (⟨x + y, hBa.le_toSubalgebra hz⟩ : K) = ⟨x, hBa.le_toSubalgebra hx'⟩ + ⟨y, hBa.le_toSubalgebra hy'⟩ from rfl, map_add, add_sub_add_comm]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ihx hx') (ihy hy'))
      | mul x y hx hy ihx ihy =>
        have hx' : x ∈ B := hS ▸ hx
        have hy' : y ∈ B := hS ▸ hy
        rw [show (⟨x * y, hBa.le_toSubalgebra hz⟩ : K) = ⟨x, hBa.le_toSubalgebra hx'⟩ * ⟨y, hBa.le_toSubalgebra hy'⟩ from rfl, map_mul]
        set X := Q₁ ⟨x, hBa.le_toSubalgebra hx'⟩
        set Y := Q₁ ⟨y, hBa.le_toSubalgebra hy'⟩
        have hY : ‖Y‖ ≤ 1 := by
          have := norm_sub_le_max_norm_sub Y y 0
          rw [sub_zero, sub_zero] at this; exact this.trans (max_le ((ihy hy').trans hθ₂.le) (hB1 y hy'))
        rw [show X * Y - x * y = (X - x) * Y + x * (Y - y) by ring]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
        · nlinarith [ihx hx', norm_nonneg (X - x), norm_nonneg Y]
        · nlinarith [ihy hy', norm_nonneg (Y - y), norm_nonneg x, hB1 x hx']
    have hA : s ∈ A := ⟨hs0, h3, shiftsOfRadiusAreGradedTrivial_of_isCenterRingShift C j p hk h3 hG₁ hQ₁ fun f hf => norm_sub_lt_of_norm_coords_sub_le p hk hE C' ⟨B, hBa, hBR⟩
      (hC4.2.2.1 g K hE C' ⟨B, hBa, hBR⟩).1 Q₁ _ hδ θ₂ hθ₂ (fun f => by
        have : (f : Ω) ∈ centerLocalization (normValuation Ω) B := hBR ▸ f.2
        obtain ⟨n, hn, d, hd, h1, e⟩ := this
        have hd1 : ‖d‖ = 1 := congrArg NNReal.toReal h1
        have hd0 : d ≠ 0 := by rw [← norm_pos_iff, hd1]; exact one_pos
        have eY : ‖Q₁ ⟨d, hBa.le_toSubalgebra hd⟩‖ = 1 := by rw [← hd1]; exact norm_eq_of_norm_sub_lt (hd1 ▸ (onB d hd).trans_lt hθ₂)
        have hY0 : Q₁ ⟨d, hBa.le_toSubalgebra hd⟩ ≠ 0 := by rw [← norm_pos_iff, eY]; exact one_pos
        rw [show toField C' f = ⟨n, hBa.le_toSubalgebra hn⟩ / ⟨d, hBa.le_toSubalgebra hd⟩ from Subtype.ext (by simpa [toField] using e), map_div₀, e,
          show Q₁ ⟨n, hBa.le_toSubalgebra hn⟩ / Q₁ ⟨d, hBa.le_toSubalgebra hd⟩ - n / d =
            ((Q₁ ⟨n, hBa.le_toSubalgebra hn⟩ - n) * d - n * (Q₁ ⟨d, hBa.le_toSubalgebra hd⟩ - d)) / (Q₁ ⟨d, hBa.le_toSubalgebra hd⟩ * d) by field_simp; ring,
          norm_div, norm_mul, eY, hd1, mul_one, div_one]
        refine (norm_sub_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
        · rw [hd1, mul_one]; exact onB n hn
        · nlinarith [onB d hd, norm_nonneg (Q₁ ⟨d, hBa.le_toSubalgebra hd⟩ - d), norm_nonneg n, hB1 n hn])
      (fun i => (h2 i b₁ Q₁ hG₁.1.le hQ₁).trans (mul_le_mul_of_nonneg_left (by
        rcases i with i | i
        · exact le_rfl
        · exact (normValuation_le_iff.1 (C'.valuation_le_one (C'.coords_mem (Sum.inr i)))).trans (by simp [ValuationChart.logNormalizer])) (hθ0.trans hθ').le))
      (toField C f) fun e => hf (congrArg Subtype.val e)⟩
    exact absurd (le_csSup hbd hA) (not_le.2 hs)

end Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
