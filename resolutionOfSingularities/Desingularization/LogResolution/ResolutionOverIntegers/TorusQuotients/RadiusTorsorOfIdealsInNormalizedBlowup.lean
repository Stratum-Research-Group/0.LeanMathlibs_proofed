import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BaseRestriction
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem isUnitIn_algebraMap_of_le_comapBase {Q : Subalgebra k K} {R' : Subalgebra k K'} (hQ : Q ≤ comapBase (K := K) R') {y : K}
    (h : IsUnitIn Q y) : IsUnitIn R' (algebraMap K K' y) :=
  ⟨hQ h.1, (map_ne_zero _).2 h.2.1, by rw [← map_inv₀]; exact hQ h.2.2⟩

theorem isUnitIn_comapBase_of_algebraMap {R : Subalgebra k K'} {y : K} (h : IsUnitIn R (algebraMap K K' y)) : IsUnitIn (comapBase (K := K) R) y :=
  ⟨h.1, fun h0 => h.2.1 (by rw [h0, map_zero]), by show algebraMap K K' y⁻¹ ∈ R; rw [map_inv₀]; exact h.2.2⟩
end

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K'']
  [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem mem_normalizedBlowup_of_mem_radiusTorsorOfIdeals (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hVT : ValuativeCriterion k) (hIc : IntegralClosureProperties k) (hP : ValuativePointProperties k)
    [FaithfulSMul k K] (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ} (X' : FrameOverBase F₀ l K') (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'')
    (a d : ℕ) (b : Fin l → ℤ) (M : IdealSheaf k K) (I₀ : IdealSheaf k K')
    (hr : 0 < r) (hprin : ∀ R ∈ X'.F.X, IsPrincipalAt X'.F.π R) (hND : ∀ R ∈ X'.F.X, Nn R ⊆ Dd R)
    (hmon : ∀ R ∈ X'.F.X, (∃ m ∈ boundaryMonoid X'.F.π R, Nn R = spanIn R {m}) ∧ ∃ m ∈ boundaryMonoid X'.F.π R, Dd R = spanIn R {m})
    (hd : 0 < d) (hn : ∀ w' ∈ X'.F.tube X'.F.X,
      (idealNorm X'.F.X Nn w' / idealNorm X'.F.X Dd w') ^ d = idealNorm X'.F.X X'.F.π w' ^ a * ∏ i, w'.v (X'.v i) ^ b i)
    (hT0 : T ≠ 0) (hIopen : X'.F.X ⊆ normalizedBlowup (prodAffineSpace F₀.X X'.v) I₀)
    (hMe : ∀ R' ∈ X'.F.X, ∀ R ∈ F₀.X, Dominates (comapBase R') R → idealIntegralClosure R (M R) = idealIntegralClosure R (idealPow F₀.π a R))
    {R' : Subalgebra k K''} (hR' : R' ∈ radiusTorsorOfIdeals X'.F.G X'.F.X Nn Dd r T) :
    R' ∈ normalizedBlowup (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T))
      (radiusTorsorBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M (fun i => algebraMap K' K'' (X'.v i)) T (r * d) b) := by
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (K := K)
  have : FaithfulSMul k K'' := RadiusTorsor.faithfulSMul_of_faithfulSMul (K := K')
  obtain ⟨A, m₁, m₂, ⟨hA, -, hAX, hm₁A, hm₂A, -, -, hgen⟩, hsC⟩ := hR'
  have hCn : IsNormal (radiusTorsorChart A m₁ m₂ r T) := NormalizedBlowupProperties.isNormal_normalization hB _
  have hl' : IsLocalSubalgebra R' := (hB.spec_iff.1 hsC).1
  have hn' : IsNormal R' := NormalizedBlowupProperties.isNormal_of_mem_spec hCn hsC
  have hCR' := NormalizedBlowupProperties.le_of_mem_spec hsC
  have hAR₁ : A ≤ comapBase (K := K') R' := le_comapBase_of_mapToExtensionField_le ((RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r T).trans hCR')
  obtain ⟨Q, ⟨hQA, hdQ⟩, -⟩ := hB.centre (CubeExtension.isLocalSubalgebra_comapBase (K := K') hl') hAR₁
  have hQX : Q ∈ X'.F.X := hAX hQA
  obtain ⟨hQl, hQn, -⟩ := hB.pt ⟨A, hA, hQA⟩
  obtain ⟨h1Q, h2Q⟩ := hgen Q hQA
  obtain ⟨⟨n₁, hn₁, hN₁⟩, ⟨n₂, hn₂, hN₂⟩⟩ := hmon Q hQX
  have hm₁0 : m₁ ≠ 0 := RadiusTorsor.ne_zero_of_spanIn_eq hn₁.2.1 hN₁ h1Q
  have hm₂0 : m₂ ≠ 0 := RadiusTorsor.ne_zero_of_spanIn_eq hn₂.2.1 hN₂ h2Q
  have hm₁Q := NormalizedBlowupProperties.le_of_mem_spec hQA hm₁A
  have hm₂Q := NormalizedBlowupProperties.le_of_mem_spec hQA hm₂A
  have hqQ : m₁ / m₂ ∈ Q := RadiusTorsor.div_mem_of_mem_spanIn hm₂0 (by
    rw [← h2Q]; apply hND Q hQX; rw [h1Q]; exact Submodule.subset_span rfl)
  have hQR' : ∀ y ∈ Q, algebraMap K' K'' y ∈ R' := fun y hy => hdQ.1 hy
  obtain ⟨Rl, hRl, j, hj, hj0, B₁, hB₁, hQB₁, hdQl⟩ := hIopen hQX
  have hRlY := hRl
  obtain ⟨P, hPc, hPX, hsl⟩ := hRl
  have hClR := NormalizedBlowupProperties.le_of_mem_spec hsl
  have hRlQ : Rl ≤ Q := hdQl.1
  have hPQ : P ≤ comapBase (K := K) Q := fun p hp => hRlQ (hClR (Algebra.subset_adjoin (Or.inl ⟨p, hp, rfl⟩)))
  obtain ⟨R₀, hR₀P, hdR₀, g, hgQ, hg0, hgπ, hC3, hC5⟩ := exists_dominated_center_boundaryIdeal_generator hB hV hIc F₀ X' a M hprin hMe hQX hPX hPQ
  have hv0 : ∀ i, X'.v i ≠ 0 := fun i => X'.indep.ne_zero i
  obtain ⟨ε, hεQ, hε⟩ := exists_isUnitIn_mul_eq_of_idealNorm_eq hB hV hVT hIc hP X'.F X'.v Nn Dd a d b hn hQX hm₁Q hm₂Q hgQ h1Q h2Q hgπ hm₁0
    hm₂0 hg0 hv0
  have huC := RadiusTorsor.radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T
  have hu0 : radiusTorsorUnit m₁ m₂ r T ≠ 0 := RadiusTorsor.radiusTorsorUnit_ne_zero hm₁0 hm₂0 hT0
  have hTR' : T ∈ R' := RadiusTorsor.mem_of_radiusTorsorUnit_mem hn' hm₁0 hm₂0 hr (hCR' huC.1) (hQR' _ hqQ)
  have hCwR' : Algebra.adjoin k (((mapToExtensionField (K' := K'') P : Subalgebra k K'') : Set K'') ∪
      Set.range (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T : Fin (l + 1) → K'')) ≤ R' := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rintro _ ⟨p, hp, rfl⟩
      show algebraMap K K'' p ∈ R'
      rw [IsScalarTower.algebraMap_apply K K' K'']
      exact hQR' _ (hPQ hp)
    · rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hTR'
      · simp only [Fin.snoc_castSucc]
        exact hQR' _ (hRlQ (hClR (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))))
  obtain ⟨R, ⟨hRCw, hdR⟩, -⟩ := hB.centre hl' hCwR'
  have hRl' : IsLocalSubalgebra R := (hB.spec_iff.1 hRCw).1
  have hRY : R ∈ prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T) := ⟨P, hPc, hPX, hRCw⟩
  have hCwR := NormalizedBlowupProperties.le_of_mem_spec hRCw
  have hClCw : ∀ c ∈ Algebra.adjoin k (((mapToExtensionField (K' := K') P : Subalgebra k K') : Set K') ∪ Set.range X'.v),
      algebraMap K' K'' c ∈ Algebra.adjoin k (((mapToExtensionField (K' := K'') P : Subalgebra k K'') : Set K'') ∪
        Set.range (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T : Fin (l + 1) → K'')) := by
    intro c hc
    have hle : Algebra.adjoin k (((mapToExtensionField (K' := K') P : Subalgebra k K') : Set K') ∪ Set.range X'.v) ≤
        comapBase (K := K') (Algebra.adjoin k (((mapToExtensionField (K' := K'') P : Subalgebra k K'') : Set K'') ∪
          Set.range (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T : Fin (l + 1) → K''))) := by
      refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · rintro _ ⟨p, hp, rfl⟩
        refine (RadiusTorsor.mem_comapBase (K := K')).2 ?_
        show algebraMap K' K'' (algebraMap K K' p) ∈ Algebra.adjoin k (((mapToExtensionField (K' := K'') P : Subalgebra k K'') :
          Set K'') ∪ Set.range (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T : Fin (l + 1) → K''))
        rw [← IsScalarTower.algebraMap_apply]
        exact Algebra.subset_adjoin (Or.inl ⟨p, hp, rfl⟩)
      · rintro _ ⟨i, rfl⟩
        exact Algebra.subset_adjoin (Or.inr ⟨i.castSucc, by simp⟩)
    exact hle hc
  have hRlR : ∀ y ∈ Rl, algebraMap K' K'' y ∈ R := by
    intro y hy
    obtain ⟨a', ha', b', hb', hub, rfl⟩ := (hB.spec_iff.1 hsl).2.2 y hy
    have hbR : IsUnitIn R (algebraMap K' K'' b') :=
      NormalizedBlowupProperties.isUnitIn_of_dominates hdR (hCwR (hClCw b' hb')) (isUnitIn_algebraMap_of_le_comapBase hdQ.1 (LaurentAdjoin.isUnitIn_of_le hRlQ hub))
    rw [map_div₀, div_eq_mul_inv]
    exact mul_mem (hCwR (hClCw a' ha')) hbR.2.2
  have hdRl : Dominates (comapBase (K := K') R) Rl := by
    refine ⟨fun y hy => hRlR y hy, fun f hf => ⟨hRlR f hf.1, fun hu => ?_⟩⟩
    have h1 : IsUnitIn R' (algebraMap K' K'' f) := LaurentAdjoin.isUnitIn_of_le hdR.1 ((RadiusTorsor.isUnitIn_comapBase_iff).1 hu)
    exact (hdQ.2 (hdQl.2 hf)).2 (isUnitIn_comapBase_of_algebraMap h1)
  have hdRR₀ : Dominates (comapBase (K := K) R) R₀ := by
    have hPR : P ≤ comapBase (K := K) R := fun p hp => hCwR (Algebra.subset_adjoin (Or.inl ⟨p, hp, rfl⟩))
    obtain ⟨R₃, ⟨hR₃P, hd₃⟩, -⟩ := hB.centre (CubeExtension.isLocalSubalgebra_comapBase (K := K) hRl') hPR
    have hS := CubeExtension.isLocalSubalgebra_comapBase (K := K) hl'
    have hd1 : Dominates (comapBase (K := K) R') R₃ := ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase (K := K) hdR) hd₃
    have hd2 : Dominates (comapBase (K := K) R') R₀ := by
      have := ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase (K := K) hdQ) hdR₀
      rwa [FrameOverBase.comapBase_comapBase] at this
    have e : R₃ = R₀ := (hB.centre hS (hPR.trans (ToricExtensionRegularity.dominates_comapBase (K := K) hdR).1)).unique ⟨hR₃P, hd1⟩ ⟨hR₀P, hd2⟩
    rw [← e]; exact hd₃
  set x : K'' := T ^ (r * d) * ∏ i, algebraMap K' K'' (X'.v i) ^ (-b i).toNat with hxdef
  set Pp : K'' := ∏ i, algebraMap K' K'' (X'.v i) ^ (b i).toNat with hPpdef
  set s : K'' := algebraMap K' K'' j * x with hsdef
  have hx0 : x ≠ 0 := mul_ne_zero (pow_ne_zero _ hT0)
    (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ((map_ne_zero _).2 (hv0 i)))
  have hs0 : s ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hj0) hx0
  have hpull : ∀ f ∈ I₀ Rl, algebraMap K' K'' f ∈ pullToExtension (prodAffineSpace F₀.X X'.v) I₀ R := fun f hf =>
    Submodule.subset_span ⟨f, ⟨Rl, hRlY, hdRl, hf⟩, rfl⟩
  have hMpull : ∀ f ∈ M R₀, algebraMap K K'' f ∈ pullToExtension F₀.X M R := fun f hf =>
    Submodule.subset_span ⟨f, ⟨R₀, hPX hR₀P, hdRR₀, hf⟩, rfl⟩
  have hxJ : x ∈ radiusTorsorIdeal F₀.X M (fun i => algebraMap K' K'' (X'.v i)) T (r * d) b R :=
    Submodule.subset_span (Or.inl rfl)
  have hMJ : ∀ m ∈ pullToExtension F₀.X M R, m * Pp ∈ radiusTorsorIdeal F₀.X M (fun i => algebraMap K' K'' (X'.v i)) T (r * d) b R :=
    fun m hm => Submodule.subset_span (Or.inr ⟨m, hm, rfl⟩)
  have hPullbackElemProp : ∀ a' ∈ pullToExtension (prodAffineSpace F₀.X X'.v) I₀ R,
      ∀ b' ∈ radiusTorsorIdeal F₀.X M (fun i => algebraMap K' K'' (X'.v i)) T (r * d) b R,
      a' * b' ∈ radiusTorsorBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M (fun i => algebraMap K' K'' (X'.v i)) T (r * d) b R :=
    fun a' ha' b' hb' => Submodule.subset_span ⟨a', ha', b', hb', rfl⟩
  have hsI := hPullbackElemProp _ (hpull j hj) x hxJ
  have hρ : algebraMap K' K'' g ^ a * Pp * x⁻¹ = (algebraMap K' K'' ε)⁻¹ * ((radiusTorsorUnit m₁ m₂ r T)⁻¹) ^ d := by
    have h' := congrArg (algebraMap K' K'') hε
    simp only [map_mul, map_pow, map_prod] at h'
    unfold radiusTorsorUnit
    rw [map_div₀]
    exact pow_mul_mul_inv_eq_of_mul_eq r d a ((map_ne_zero _).2 hm₁0) ((map_ne_zero _).2 hm₂0) ((map_ne_zero _).2 hεQ.2.1) hT0
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ((map_ne_zero _).2 (hv0 i))) h'
  have hEu : IsUnitIn R' (algebraMap K' K'' ε) := isUnitIn_algebraMap_of_le_comapBase hdQ.1 hεQ
  have hρ0 : algebraMap K' K'' g ^ a * Pp * x⁻¹ ≠ 0 := by
    rw [hρ]; exact mul_ne_zero (inv_ne_zero hEu.2.1) (pow_ne_zero _ (inv_ne_zero hu0))
  have hρU' : IsUnitIn R' (algebraMap K' K'' g ^ a * Pp * x⁻¹) := by
    refine ⟨?_, hρ0, ?_⟩
    · rw [hρ]; exact mul_mem hEu.2.2 (pow_mem (hCR' huC.2) d)
    · rw [hρ, mul_inv, inv_inv, ← inv_pow, inv_inv]; exact mul_mem hEu.1 (pow_mem (hCR' huC.1) d)
  have hBR' : ToricExtension.normalization (Algebra.adjoin k ((R : Set K'') ∪ (fun f => f / s) ''
      radiusTorsorBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M (fun i => algebraMap K' K'' (X'.v i)) T (r * d) b R)) ≤ R' := by
    refine NormalizedBlowupProperties.normalization_le hB (NormalizedBlowupProperties.adjoin_union_le hdR.1 ?_) hn'
    rintro _ ⟨f, hf, rfl⟩
    show f / s ∈ R'
    rw [div_eq_mul_inv]
    refine NormalizedBlowupProperties.mul_mem_of_mem_spanIn hdR.1 (fun y hy => ?_) hf
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    have e : a' * b' * s⁻¹ = (a' * (algebraMap K' K'' j)⁻¹) * (b' * x⁻¹) := by rw [hsdef, mul_inv]; ring
    rw [e]
    refine mul_mem (NormalizedBlowupProperties.mul_mem_of_mem_spanIn hdR.1 (fun y hy => ?_) ha') (NormalizedBlowupProperties.mul_mem_of_mem_spanIn hdR.1 (fun y hy => ?_) hb')
    · obtain ⟨f, ⟨R₂, hR₂, hd₂, hf⟩, rfl⟩ := hy
      have e2 : R₂ = Rl := eq_of_dominates_of_mem_prodAffineSpace hB hV F₀.var hR₂ hRlY (CubeExtension.isLocalSubalgebra_comapBase (K := K') hRl') hd₂ hdRl
      rw [e2] at hf
      rw [← map_inv₀, ← map_mul, ← div_eq_mul_inv]
      apply hQR'
      apply NormalizedBlowupProperties.le_of_mem_spec hQB₁
      rw [hB₁]
      exact NormalizedBlowupProperties.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
    · rcases hy with hy | ⟨m, hm, rfl⟩
      · rw [Set.mem_singleton_iff.1 hy, mul_inv_cancel₀ hx0]; exact one_mem _
      · rw [mul_assoc]
        refine NormalizedBlowupProperties.mul_mem_of_mem_spanIn hdR.1 (fun z hz => ?_) hm
        obtain ⟨f, ⟨R₃, hR₃, hd₃, hf⟩, rfl⟩ := hz
        have e3 : R₃ = R₀ := hV.dom_eq F₀.var hR₃ (hPX hR₀P) (CubeExtension.isLocalSubalgebra_comapBase (K := K) hRl') hd₃ hdRR₀
        rw [e3] at hf
        obtain ⟨c, hc, hcf⟩ := mem_spanIn_singleton.1 (hC3 f hf)
        have e4 : algebraMap K K'' f * (Pp * x⁻¹) = algebraMap K' K'' c * (algebraMap K' K'' g ^ a * Pp * x⁻¹) := by
          rw [IsScalarTower.algebraMap_apply K K' K'' f, hcf, map_mul, map_pow]; ring
        rw [e4]
        exact mul_mem (hQR' c hc) hρU'.1
  obtain ⟨R'', ⟨hR''B, hdR''⟩, -⟩ := hB.centre hl' hBR'
  have hR''n : IsNormal R'' := NormalizedBlowupProperties.isNormal_of_mem_spec (NormalizedBlowupProperties.isNormal_normalization hB _) hR''B
  have hBR'' := NormalizedBlowupProperties.le_of_mem_spec hR''B
  have hRR'' : R ≤ R'' := fun y hy => hBR'' (NormalizedBlowupProperties.le_normalization _ (Algebra.subset_adjoin (Or.inl hy)))
  have hdiv : ∀ f ∈ radiusTorsorBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M (fun i => algebraMap K' K'' (X'.v i)) T (r * d) b R,
      f / s ∈ R'' := fun f hf => hBR'' (NormalizedBlowupProperties.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hnbl : R'' ∈ normalizedBlowup (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T))
      (radiusTorsorBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M (fun i => algebraMap K' K'' (X'.v i)) T (r * d) b) :=
    ⟨R, hRY, s, hsI, hs0, _, rfl, hR''B,
      ⟨hRR'', fun f hf => ⟨hRR'' hf.1, fun hu => (hdR.2 hf).2 (LaurentAdjoin.isUnitIn_of_le hdR''.1 hu)⟩⟩⟩
  have hB₁R'' : B₁ ≤ comapBase (K := K') R'' := by
    rw [hB₁]
    refine NormalizedBlowupProperties.normalization_le hB (NormalizedBlowupProperties.adjoin_union_le (fun y hy => hRR'' (hRlR y hy)) ?_) (isNormal_comapBase hR''n)
    rintro _ ⟨f, hf, rfl⟩
    show algebraMap K' K'' (f / j) ∈ R''
    have e : algebraMap K' K'' (f / j) = algebraMap K' K'' f * x / s := by
      rw [map_div₀, hsdef, mul_div_mul_right _ _ hx0]
    rw [e]; exact hdiv _ (hPullbackElemProp _ (hpull f hf) x hxJ)
  have hQR''le : Q ≤ comapBase (K := K') R'' :=
    NormalizedBlowupProperties.le_of_isLocalizationOf_of_dominates (hB.spec_iff.1 hQB₁).2 hB₁R'' hdQ.1 (ToricExtensionRegularity.dominates_comapBase (K := K') hdR'')
  have hQR'' : ∀ y ∈ Q, algebraMap K' K'' y ∈ R'' := fun y hy => hQR''le hy
  have hρR'' : algebraMap K' K'' g ^ a * Pp * x⁻¹ ∈ R'' := by
    apply hR''n
    refine hB.normal_val.2 fun O hO hR''O => ?_
    have h1 := map_mem_idealIntegralClosure hIc (K := K') (K' := K'') hQR'' hC5
    rw [hIc.val] at h1
    have h2 := h1 O hO hR''O
    rw [map_pow] at h2
    rw [mul_assoc]
    refine NormalizedBlowupProperties.mul_mem_of_mem_spanIn le_rfl (fun z hz => ?_) h2
    obtain ⟨_, ⟨f, hf, rfl⟩, rfl⟩ := hz
    apply hR''O
    rw [← IsScalarTower.algebraMap_apply]
    have h3 := hdiv _ (hPullbackElemProp _ (hpull j hj) _ (hMJ _ (hMpull f hf)))
    have e : algebraMap K' K'' j * (algebraMap K K'' f * Pp) / s = algebraMap K K'' f * (Pp * x⁻¹) := by
      have hj0' : algebraMap K' K'' j ≠ 0 := (map_ne_zero _).2 hj0
      rw [hsdef]; field_simp
    rwa [e] at h3
  have hρU'' : IsUnitIn R'' (algebraMap K' K'' g ^ a * Pp * x⁻¹) := NormalizedBlowupProperties.isUnitIn_of_dominates hdR'' hρR'' hρU'
  have hE0 : algebraMap K' K'' ε ≠ 0 := hEu.2.1
  have hud : (radiusTorsorUnit m₁ m₂ r T) ^ d ∈ R'' := by
    have e : (radiusTorsorUnit m₁ m₂ r T) ^ d = (algebraMap K' K'' ε)⁻¹ * (algebraMap K' K'' g ^ a * Pp * x⁻¹)⁻¹ := by
      rw [hρ, mul_inv, inv_inv, ← inv_pow, inv_inv, ← mul_assoc, inv_mul_cancel₀ hE0, one_mul]
    rw [e, ← map_inv₀]
    exact mul_mem (hQR'' _ hεQ.2.2) hρU''.2.2
  have hui : ((radiusTorsorUnit m₁ m₂ r T)⁻¹) ^ d ∈ R'' := by
    have e : ((radiusTorsorUnit m₁ m₂ r T)⁻¹) ^ d = algebraMap K' K'' ε * (algebraMap K' K'' g ^ a * Pp * x⁻¹) := by
      rw [hρ, ← mul_assoc, mul_inv_cancel₀ hE0, one_mul]
    rw [e]
    exact mul_mem (hQR'' _ hεQ.1) hρR''
  have hCR'' : radiusTorsorChart A m₁ m₂ r T ≤ R'' := by
    refine NormalizedBlowupProperties.normalization_le hB (NormalizedBlowupProperties.adjoin_union_le ?_ ?_) hR''n
    · rintro _ ⟨y, hy, rfl⟩; exact hQR'' y (NormalizedBlowupProperties.le_of_mem_spec hQA hy)
    · intro y hy
      rcases hy with rfl | hy
      · exact mem_of_pow_mem_of_isNormal hR''n hd hud
      · rw [Set.mem_singleton_iff.1 hy]; exact mem_of_pow_mem_of_isNormal hR''n hd hui
  rw [NormalizedBlowupProperties.eq_of_mem_spec_of_dominates hB hsC hCR'' hdR'']
  exact hnbl
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorBlowup
