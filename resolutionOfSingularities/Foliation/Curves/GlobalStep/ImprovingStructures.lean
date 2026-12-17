import Foliation.Curves.GlobalStep.IdealExtensionToModel
import Foliation.Curves.GlobalStep.StrongSeeing
import Foliation.Curves.GlobalStep.BlowupSeesMinimum
import Foliation.Curves.GlobalStep.IdealClosureToModel
import Foliation.Curves.GlobalStep.DescentStabilisationStatement

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_iff_mem_ideal_span {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) (x : R) :
    (x : K) ∈ spanIn R S ↔ x ∈ Ideal.span (Subtype.val ⁻¹' S : Set R) := by
  have hS' : S = (Algebra.linearMap R K) '' (Subtype.val ⁻¹' S : Set R) := by
    ext y; constructor
    · intro hy; exact ⟨⟨y, hS hy⟩, hy, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact hz
  have hspan : Submodule.span R S = (Submodule.span R (Subtype.val ⁻¹' S : Set R)).map (Algebra.linearMap R K) := by
    conv_lhs => rw [hS']
    exact Submodule.span_image _
  unfold spanIn
  rw [SetLike.mem_coe, hspan, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rw [← this]; exact hy
  · intro hx; exact ⟨x, hx, rfl⟩

theorem rad_subset_rad_of_subset_rad {R : Subalgebra k K} {S₁ S₂ : Set K} (h1 : S₁ ⊆ R) (h2 : S₂ ⊆ R) (h : S₁ ⊆ radical R S₂) :
    radical R S₁ ⊆ radical R S₂ := by
  rintro f ⟨hf, n, hn⟩
  have hle : Ideal.span (Subtype.val ⁻¹' S₁ : Set R) ≤ (Ideal.span (Subtype.val ⁻¹' S₂ : Set R)).radical := by
    rw [Ideal.span_le]
    intro y hy
    obtain ⟨-, m, hm⟩ := h hy
    exact ⟨m, (mem_spanIn_iff_mem_ideal_span h2 (y ^ m)).1 (by simpa using hm)⟩
  have hx : (⟨f, hf⟩ : R) ^ n ∈ Ideal.span (Subtype.val ⁻¹' S₁ : Set R) :=
    (mem_spanIn_iff_mem_ideal_span h1 _).1 (by simpa using hn)
  obtain ⟨m, hm⟩ := (Ideal.mem_radical_of_pow_mem (hle hx) :
    (⟨f, hf⟩ : R) ∈ (Ideal.span (Subtype.val ⁻¹' S₂ : Set R)).radical)
  exact ⟨hf, m, by simpa using (mem_spanIn_iff_mem_ideal_span h2 _).2 hm⟩

theorem isCosupportedIn_trans_of_subset {V : Model k K} {I J π : IdealSheaf k K} (hI : ∀ R ∈ V, I R ⊆ R) (hJ : ∀ R ∈ V, J R ⊆ R)
    (h1 : IsCosupportedIn V J I) (h2 : IsCosupportedIn V I π) : IsCosupportedIn V J π :=
  fun R hR => (h2 R hR).trans (rad_subset_rad_of_subset_rad (hI R hR) (hJ R hR) (h1 R hR))

theorem over_nbl_self (Y : Model k K) (Q : IdealSheaf k K) : LiesOver (normalizedBlowup Y Q) Y := by
  rintro R' ⟨R, hR, -, -, -, -, -, -, hd⟩
  exact ⟨R, hR, hd⟩

theorem mulIdeal_eq_coe_span_mul (I J : IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  unfold mulIdeal spanIn
  rw [Submodule.span_mul_span]
  congr 2
  ext f; constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem principal_left_of_mulIdeal_principal {R : Subalgebra k K} [Desingularization.PerfectBaseField k] (hR : IsLocalSubalgebra R) {I J : IdealSheaf k K}
    (hI : spanIn R (I R) = I R) {g : K} (hg : g ≠ 0) (h : mulIdeal I J R = spanIn R {g}) :
    ∃ a, a ≠ 0 ∧ I R = spanIn R {a} := by
  rw [mulIdeal_eq_coe_span_mul] at h
  have h' : Submodule.span R (I R) * Submodule.span R (J R) = Submodule.span R {g} := SetLike.coe_injective h
  obtain ⟨a, ha, hI'⟩ := (ChartProperties.subalgebraSpectrumProperties k).princ_factor hR hg h'
  refine ⟨a, ha, ?_⟩
  rw [← hI]; unfold spanIn; rw [hI']

theorem principal_right_of_mulIdeal_principal {R : Subalgebra k K} [Desingularization.PerfectBaseField k] (hR : IsLocalSubalgebra R) {I J : IdealSheaf k K}
    (hJ : spanIn R (J R) = J R) {g : K} (hg : g ≠ 0) (h : mulIdeal I J R = spanIn R {g}) :
    ∃ a, a ≠ 0 ∧ J R = spanIn R {a} := by
  refine principal_left_of_mulIdeal_principal hR hJ hg (J := I) ?_
  rw [mulIdeal_eq_coe_span_mul] at h ⊢; rw [mul_comm]; exact h

theorem spanIn_pull_eq (W : Model k K) (J : IdealSheaf k K) (S : Subalgebra k K) : spanIn S (pullback W J S) = pullback W J S := by
  unfold pullback spanIn; rw [Submodule.span_eq]

end

end Foliation.Curves.GlobalStep

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem isFrameSupportedIdeal_self {W : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) : IsFrameSupportedIdeal W β β :=
  ⟨hβ, fun R hR f hf => ⟨isCoherentIdeal_subset hW hβ hR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩⟩

theorem isFrameSupportedIdeal_oneIdeal {W : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) : IsFrameSupportedIdeal W β oneIdeal :=
  ⟨((ChartProperties.idealSheafAxioms k).ops hβ hβ).2.2.2.2, fun R hR f hf =>
    ⟨isCoherentIdeal_subset hW hβ hR hf, 1, by rw [pow_one]; exact Submodule.subset_span (isCoherentIdeal_subset hW hβ hR hf)⟩⟩

theorem pull_oneIdeal_eq_spanIn_one {W : Model k K} (hW : IsNormalVariety W) {R₀ S : Subalgebra k K} (hR₀ : R₀ ∈ W) (hS : IsLocalSubalgebra S)
    (hd : Dominates S R₀) : pullback W oneIdeal S = spanIn S {1} := by
  rw [pull_eq_spanIn hW oneIdeal hR₀ hS hd]
  show spanIn S (R₀ : Set K) = _
  rw [← spanIn_one R₀, Seeing.spanIn_spanIn_of_le hd.1]

def presentationIdealProd (β : IdealSheaf k K) (Ψ : ℕ → IdealQuotientPresentation k K) : ℕ → IdealSheaf k K
  | 0 => β
  | i + 1 => mulIdeal (mulIdeal (presentationIdealProd β Ψ i) (Ψ i).J₁) (Ψ i).J₂

theorem isFrameSupportedIdeal_presentationIdealProd {W : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβB : IsFrameSupportedIdeal W β β) {Ψ : ℕ → IdealQuotientPresentation k K}
    (hΨ : ∀ i, (Ψ i).IsFrameSupported W β) : ∀ m, IsFrameSupportedIdeal W β (presentationIdealProd β Ψ m)
  | 0 => hβB
  | m + 1 => by
    have ih := isFrameSupportedIdeal_presentationIdealProd hW hβB hΨ m
    have h1 : IsFrameSupportedIdeal W β (mulIdeal (presentationIdealProd β Ψ m) (Ψ m).J₁) :=
      ⟨((ChartProperties.idealSheafAxioms k).ops ih.1 (hΨ m).1.1).1, ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hW) ih.1 (hΨ m).1.1 ih.2).1 (hΨ m).1.2⟩
    exact ⟨((ChartProperties.idealSheafAxioms k).ops h1.1 (hΨ m).2.1.1).1,
      ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hW) h1.1 (hΨ m).2.1.1 h1.2).1 (hΨ m).2.1.2⟩

theorem principal_factors_of_presentationIdealProd_principal {W : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} {Ψ : ℕ → IdealQuotientPresentation k K} {S : Subalgebra k K}
    (hS : IsLocalSubalgebra S) (hSW : ∃ R ∈ W, Dominates S R) :
    ∀ m : ℕ, ∀ g : K, g ≠ 0 → pullback W (presentationIdealProd β Ψ m) S = spanIn S {g} →
      IsPrincipalAt (pullback W β) S ∧ ∀ i < m, IsPrincipalAt (pullback W (Ψ i).J₁) S ∧ IsPrincipalAt (pullback W (Ψ i).J₂) S
  | 0, g, _, h => ⟨⟨g, h⟩, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | m + 1, g, hg, h => by
    have o1 := (ChartProperties.idealSheafAxioms k).pull_ops (I := mulIdeal (presentationIdealProd β Ψ m) (Ψ m).J₁) (J := (Ψ m).J₂) hW hS hSW
    have o2 := (ChartProperties.idealSheafAxioms k).pull_ops (I := presentationIdealProd β Ψ m) (J := (Ψ m).J₁) hW hS hSW
    change pullback W (mulIdeal (mulIdeal (presentationIdealProd β Ψ m) (Ψ m).J₁) (Ψ m).J₂) S = _ at h
    rw [o1.1] at h
    obtain ⟨a₂, -, h₂⟩ := principal_right_of_mulIdeal_principal hS (spanIn_pull_eq W _ S) hg h
    obtain ⟨a₁, ha₁, h₁⟩ := principal_left_of_mulIdeal_principal hS (spanIn_pull_eq W _ S) hg h
    rw [o2.1] at h₁
    obtain ⟨b₁, -, hb₁⟩ := principal_right_of_mulIdeal_principal hS (spanIn_pull_eq W _ S) ha₁ h₁
    obtain ⟨b₀, hb₀, hb₀'⟩ := principal_left_of_mulIdeal_principal hS (spanIn_pull_eq W _ S) ha₁ h₁
    obtain ⟨hβp, hrest⟩ := principal_factors_of_presentationIdealProd_principal hW hS hSW m b₀ hb₀ hb₀'
    refine ⟨hβp, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact hrest i hi
    · exact ⟨⟨b₁, hb₁⟩, ⟨a₂, h₂⟩⟩

theorem preimageModel_preimageModel_of_over {W₂ W₁ W' V : Model k K} (hW' : IsNormalVariety W') (hVW' : V ⊆ W') (h21 : LiesOver W₂ W₁)
    (h1' : LiesOver W₁ W') (hloc : ∀ R ∈ W₂, IsLocalSubalgebra R) : preimageModel W₂ (preimageModel W₁ V) = preimageModel W₂ V := by
  ext R; constructor
  · rintro ⟨hR, R₁, ⟨-, R₀, hR₀, hd1⟩, hd⟩; exact ⟨hR, R₀, hR₀, Seeing.dominates_trans hd hd1⟩
  · rintro ⟨hR, R₀, hR₀, hd⟩
    obtain ⟨R₁, hR₁, hd1⟩ := h21 R hR
    obtain ⟨R₂, hR₂, hd2⟩ := h1' R₁ hR₁
    have : R₂ = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hW' hR₂ (hVW' hR₀) (hloc R hR) (Seeing.dominates_trans hd1 hd2) hd
    exact ⟨hR, R₁, ⟨hR₁, R₀, hR₀, this ▸ hd2⟩, hd1⟩

theorem minZero_fn_eq_min_zero {W : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) {p : IdealQuotientPresentation k K}
    (hp : p.IsFrameSupported W β) : p.minZero.toFun W β = fun w => min (p.toFun W β w) 0 := by
  funext w
  have hc0 : ∃ R ∈ W, w.pt.HasCenter R := w.2.1.2.2
  have hFW : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W := ((modelProperties k).isModel_self _).1
  have pos : ∀ {I : IdealSheaf k K}, IsFrameSupportedIdeal W β I → 0 < idealNorm W I w.pt := fun hI =>
    (modelProperties k).idealNorm_pos hFW (isOpenIn_self hW) hI.1 (isCosupportedIn_pull_of_isCosupportedIn hW hβ subset_rfl hI.2) w.2.1
  have h1 := pos hp.1; have h2 := pos hp.2.1
  have nadd := (ChartProperties.valuationPointAxioms k).norm_ops hW hp.1.1 hp.2.1.1 hc0
  have hN0 : (0 : ℝ) < p.N := by exact_mod_cast hp.2.2
  show (- Real.log (idealNorm W (addIdeal p.J₁ p.J₂) w.pt) - - Real.log (idealNorm W p.J₂ w.pt)) / (p.N : ℝ) =
    min ((- Real.log (idealNorm W p.J₁ w.pt) - - Real.log (idealNorm W p.J₂ w.pt)) / p.N) 0
  rw [nadd.2.1]
  rcases le_total (idealNorm W p.J₁ w.pt) (idealNorm W p.J₂ w.pt) with h | h
  · rw [max_eq_right h, sub_self, zero_div, min_eq_right]
    have := Real.log_le_log h1 h
    exact div_nonneg (by linarith) hN0.le
  · rw [max_eq_left h, min_eq_left]
    have := Real.log_le_log h2 h
    rw [div_le_iff₀ hN0, zero_mul]; linarith

end

end Foliation.Curves.GlobalStep

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem isPrincipalizingBlowupModel_nbl_of_isFrameSupportedIdeal {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X)
    (hF : IsFrame D X W β) {J : IdealSheaf k K} (hJ : IsFrameSupportedIdeal W β J) : IsPrincipalizingBlowupModel D X (normalizedBlowup W J) := by
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hZ : IsCosupportedInNonGoodLocus D X W J := isCosupportedInNonGoodLocus_of_isOpenIn_of_isCosupportedIn_pull hX hF hWv (fun R hR => ⟨R, hR, Seeing.dominates_refl R⟩) (isOpenIn_self hWv) hJ.1
    (isCosupportedIn_pull_of_isCosupportedIn hWv hF.2.1 subset_rfl hJ.2)
  obtain ⟨-, hcl, -, hmod, -, -⟩ := closureIdealBlowupIsModel k K D X W W hX hF.1 (isOpenIn_self hWv) J hZ
  rwa [(ChartProperties.normalizedBlowupChartDescription k).congr hcl] at hmod

theorem exists_isFrameSupportedIdeal_nbl_nbl_closeUp {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X)
    (hF : IsFrame D X W β) {J : IdealSheaf k K} (hJ : IsFrameSupportedIdeal W β J) {V : Model k K} (hV : IsOpenSubspace V (normalizedBlowup W J))
    {c : IdealSheaf k K} (hc : IsCoherentIdeal V c) (hcB : IsCosupportedIn V c (pullback W β)) :
    ∃ J₂ : IdealSheaf k K, IsFrameSupportedIdeal W β J₂ ∧ normalizedBlowup (normalizedBlowup W J) (extendByClosure V c) = normalizedBlowup W J₂ ∧ IsOpenSubspace (normalizedBlowup V c) (normalizedBlowup W J₂) ∧
      normalizedBlowup V c = preimageModel (normalizedBlowup W J₂) V ∧ LiesOver (normalizedBlowup W J₂) (normalizedBlowup W J) ∧ tube W β (normalizedBlowup V c) = tube W β V := by
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hβ := hF.2.1
  obtain ⟨hYv, hYmod⟩ := isFrameBlowupModel_isVariety_modif hWv ⟨J, hJ, rfl⟩
  obtain ⟨dd₀, hdd⟩ := idealExtensionFromOpenToBModel k K D X W β hX hF J hJ V hV c hc hcB
  obtain ⟨hJ', -, hnbl, hopen, -, -⟩ := hdd dd₀ le_rfl
  have hJJ' : IsFrameSupportedIdeal W β (mulIdeal J (extendByClosure (normalizedBlowup W J) (mulIdeal (powIdeal (pullback W J) dd₀) (extendByClosure V c)))) :=
    ⟨((ChartProperties.idealSheafAxioms k).ops hJ.1 hJ'.1).1, ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hWv) hJ.1 hJ'.1 hJ.2).1 hJ'.2⟩
  have hZ : IsCosupportedInNonGoodLocus D X V c := isCosupportedInNonGoodLocus_of_isOpenIn_of_isCosupportedIn_pull hX hF hYv hYmod.1 hV hc hcB
  obtain ⟨-, -, -, -, hpre, -⟩ := closureIdealBlowupIsModel k K D X (normalizedBlowup W J) V hX (isPrincipalizingBlowupModel_nbl_of_isFrameSupportedIdeal hX hF hJ) hV c hZ
  refine ⟨_, hJJ', hnbl, hopen, by rw [hpre, hnbl], by rw [← hnbl]; exact over_nbl_self _ _, ?_⟩
  ext w; constructor
  · rintro ⟨R'', hR'', hc''⟩
    rw [hpre] at hR''
    obtain ⟨-, R, hR, hd⟩ := hR''
    exact ⟨R, hR, centre_of_dominates hc'' hd⟩
  · rintro ⟨R, hR, hcR⟩
    obtain ⟨R'', ⟨hR'', hc''⟩, -⟩ := (modelProperties k).existsUnique_center (isModel_nbl_of_isFrameSupportedIdeal hWv hβ hJJ') w.2.1
    refine ⟨R'', ?_, hc''⟩
    rw [hpre, hnbl]
    refine ⟨hR'', ?_⟩
    rw [← hnbl] at hR''
    obtain ⟨R', hR', hd'⟩ := over_nbl_self _ _ R'' hR''
    have : R = R' := (ChartProperties.valuationPointAxioms k).cen_uniq hYv (hV.1 hR) hR' hcR (centre_of_dominates hc'' hd')
    exact ⟨R, hR, this ▸ hd'⟩

def IsImprovementStage (D : Derivation k K K) (X W : Model k K) (β : IdealSheaf k K) (W' V : Model k K) {n : ℕ} (Ψ : Fin n → IdealQuotientPresentation k K)
    (m : ℕ) (Jm : IdealSheaf k K) (Vm : Model k K) : Prop :=
  IsFrameSupportedIdeal W β Jm ∧ IsPreGood D X (normalizedBlowup W Jm) Vm ∧ Vm = preimageModel (normalizedBlowup W Jm) V ∧ LiesOver (normalizedBlowup W Jm) W' ∧
    tube W β Vm = tube W β V ∧ SeesPresentation W β Vm (frameIdealPresentation β) ∧ (∀ i, SeesPresentation W β Vm (Ψ i)) ∧
    ∀ i : Fin n, i.val < m → SeesPresentationStrongly W β Vm (Ψ i) (Ψ i).minZero

end

end Foliation.Curves.GlobalStep

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem exists_isImprovementStage_zero (hP : PrincipalisationByDescentBlowup.{u}) (hL5 : DerivationBracketIdealsExist.{u}) (hDS : DescentStabilizesUniformly.{u}) {D : Derivation k K K}
    {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) {J : IdealSheaf k K} (hJ : IsFrameSupportedIdeal W β J)
    {V : Model k K} (hPG : IsPreGood D X (normalizedBlowup W J) V) {n : ℕ} {Ψ : Fin n → IdealQuotientPresentation k K}
    (hΨ : ∀ i, (Ψ i).IsFrameSupported W β) : ∃ J₁ V₁, IsImprovementStage D X W β (normalizedBlowup W J) V Ψ 0 J₁ V₁ := by
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hβ := hF.2.1
  obtain ⟨hYv, hYmod⟩ := isFrameBlowupModel_isVariety_modif hWv ⟨J, hJ, rfl⟩
  have hVo : IsOpenSubspace V (normalizedBlowup W J) := hPG.1
  have hVV : IsOpenSubspace V V := Seeing.isOpenIn_self_of_isOpenIn hVo
  have hVW : LiesOver V W := fun R hR => hYmod.1 R (hVo.1 hR)
  let Ψ' : ℕ → IdealQuotientPresentation k K := fun i => if h : i < n then Ψ ⟨i, h⟩ else frameIdealPresentation β
  have hpB : (frameIdealPresentation β).IsFrameSupported W β := ⟨isFrameSupportedIdeal_self hWv hβ, isFrameSupportedIdeal_oneIdeal hWv hβ, one_pos⟩
  have hΨ' : ∀ i, (Ψ' i).IsFrameSupported W β := by
    intro i; by_cases h : i < n
    · simp only [Ψ', dif_pos h]; exact hΨ _
    · simp only [Ψ', dif_neg h]; exact hpB
  have hPB := isFrameSupportedIdeal_presentationIdealProd hWv (isFrameSupportedIdeal_self hWv hβ) hΨ' n
  have hpa := (ChartProperties.idealSheafAxioms k).pull_idl hWv hVV hVW hPB.1
  have haI : IsCoherentIdeal V (pullback W (presentationIdealProd β Ψ' n)) := hpa.1
  have haB : IsCosupportedIn V (pullback W (presentationIdealProd β Ψ' n)) (pullback W β) := hpa.2.1 β hPB.2
  have hmod : IsPrincipalizingBlowupModel D X (normalizedBlowup W J) := isPrincipalizingBlowupModel_nbl_of_isFrameSupportedIdeal hX hF hJ
  have haZ : IsCosupportedInNonGoodLocus D X V (pullback W (presentationIdealProd β Ψ' n)) := isCosupportedInNonGoodLocus_of_isOpenIn_of_isCosupportedIn_pull hX hF hYv hYmod.1 hVo haI haB
  obtain ⟨m, hm, hG, -⟩ := hPG.2
  obtain ⟨aK, hBr⟩ := (hL5 k K D X (normalizedBlowup W J) V hX hmod hPG m hm hG _ haZ).2.1
  obtain ⟨k₀, hk₀⟩ := hDS k K D X (normalizedBlowup W J) V hX hmod hPG m hm hG _ haZ
  obtain ⟨hcZ, hca, hbpg, hprinc, -⟩ := hP k K D X (normalizedBlowup W J) V hX hmod hPG m hm hG _ haZ aK hBr k₀ hk₀
  have hcB : IsCosupportedIn V (bracketInvariantIdeal aK k₀) (pullback W β) :=
    isCosupportedIn_trans_of_subset (fun R hR => ((ChartProperties.idealSheafAxioms k).at_pt hVV haI hR).1) (fun R hR => ((ChartProperties.idealSheafAxioms k).at_pt hVV hcZ.1 hR).1)
      hca haB
  obtain ⟨J₂, hJ₂, hnbl, hopen, hpre, hover, htube⟩ := exists_isFrameSupportedIdeal_nbl_nbl_closeUp hX hF hJ hVo hcZ.1 hcB
  have hY2 : IsNormalVariety (normalizedBlowup W J₂) := (isFrameBlowupModel_isVariety_modif hWv ⟨J₂, hJ₂, rfl⟩).1
  have hpts : ∀ R'' ∈ normalizedBlowup V (bracketInvariantIdeal aK k₀), IsLocalSubalgebra R'' ∧ ∃ R ∈ V, Dominates R'' R := fun R'' hR'' =>
    ⟨Seeing.isLocalSubalgebra_of_mem_isVariety hY2 (hopen.1 hR''), over_nbl_self V _ R'' hR''⟩
  have hpr : ∀ R'' ∈ normalizedBlowup V (bracketInvariantIdeal aK k₀), IsPrincipalAt (pullback W β) R'' ∧
      ∀ i < n, IsPrincipalAt (pullback W (Ψ' i).J₁) R'' ∧ IsPrincipalAt (pullback W (Ψ' i).J₂) R'' := by
    intro R'' hR''
    obtain ⟨hl, R, hR, hd⟩ := hpts R'' hR''
    obtain ⟨R₀, hR₀, hd0⟩ := hVW R hR
    have hVv : IsNormalVariety V := (ChartProperties.normalVarietyProperties k).openVar K V (normalizedBlowup W J) hYv hVo ⟨R, hR⟩
    obtain ⟨g, hg⟩ := hprinc R'' hR''
    rw [(ChartProperties.idealSheafAxioms k).pull_pull hWv hVv hVW hl ⟨R, hR, hd⟩] at hg
    exact principal_factors_of_presentationIdealProd_principal hWv hl ⟨R₀, hR₀, Seeing.dominates_trans hd hd0⟩ n g
      (pull_generator_ne_zero hWv hPB.1 hR₀ (Seeing.dominates_trans hd hd0) hg) hg
  refine ⟨J₂, normalizedBlowup V (bracketInvariantIdeal aK k₀), hJ₂, ?_, hpre, hover, htube, ⟨hpB, fun R'' hR'' => ⟨(hpr R'' hR'').1, ?_⟩⟩,
    fun i => ⟨hΨ i, fun R'' hR'' => ?_⟩, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · rw [← hnbl]; exact hbpg
  · obtain ⟨hl, R, hR, hd⟩ := hpts R'' hR''
    obtain ⟨R₀, hR₀, hd0⟩ := hVW R hR
    exact ⟨1, pull_oneIdeal_eq_spanIn_one hWv hR₀ hl (Seeing.dominates_trans hd hd0)⟩
  · have := (hpr R'' hR'').2 i.val i.2
    simp only [Ψ', dif_pos i.2] at this
    exact this

end

end Foliation.Curves.GlobalStep

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem exists_isImprovementStage_succ (hI : BlowupOfInvariantIdealPreGood.{u}) (hL1 : InvariantIdealBasicProperties.{u}) {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}
    (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) {W' V : Model k K} (hW' : IsNormalVariety W') (hVW' : V ⊆ W') {n : ℕ}
    {Ψ : Fin n → IdealQuotientPresentation k K} {m : ℕ} {Jm : IdealSheaf k K} {Vm : Model k K} (hg : IsImprovementStage D X W β W' V Ψ m Jm Vm)
    (i : Fin n) (hi : i.val = m) : ∃ J₂ V₂, IsImprovementStage D X W β W' V Ψ (m + 1) J₂ V₂ := by
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hβ := hF.2.1
  obtain ⟨hJm, hPG, hpreV, hoverW', htubeV, hsb, hsees, hstr⟩ := hg
  obtain ⟨hYv, hYmod⟩ := isFrameBlowupModel_isVariety_modif hWv ⟨Jm, hJm, rfl⟩
  have hVo : IsOpenSubspace Vm (normalizedBlowup W Jm) := hPG.1
  have hVV : IsOpenSubspace Vm Vm := Seeing.isOpenIn_self_of_isOpenIn hVo
  have hVW : LiesOver Vm W := fun R hR => hYmod.1 R (hVo.1 hR)
  have hmod := isPrincipalizingBlowupModel_nbl_of_isFrameSupportedIdeal hX hF hJm
  have hp := (hsees i).1
  have hpI : ∀ {I : IdealSheaf k K}, IsFrameSupportedIdeal W β I → IsCoherentIdeal Vm (pullback W I) ∧ IsCosupportedIn Vm (pullback W I) (pullback W β) :=
    fun hI' => let h := (ChartProperties.idealSheafAxioms k).pull_idl hWv hVV hVW hI'.1; ⟨h.1, h.2.1 β hI'.2⟩
  obtain ⟨h1I, h1B⟩ := hpI hp.1
  obtain ⟨h2I, h2B⟩ := hpI hp.2.1
  have hcI : IsCoherentIdeal Vm (addIdeal (pullback W (Ψ i).J₁) (pullback W (Ψ i).J₂)) := ((ChartProperties.idealSheafAxioms k).ops h1I h2I).2.1
  have hcB : IsCosupportedIn Vm (addIdeal (pullback W (Ψ i).J₁) (pullback W (Ψ i).J₂)) (pullback W β) :=
    ((ChartProperties.idealSheafAxioms k).ops_cos hVV h1I h2I h1B).2.1
  have hZ1 := isCosupportedInNonGoodLocus_of_isOpenIn_of_isCosupportedIn_pull hX hF hYv hYmod.1 hVo h1I h1B
  have hZ2 := isCosupportedInNonGoodLocus_of_isOpenIn_of_isCosupportedIn_pull hX hF hYv hYmod.1 hVo h2I h2B
  have hZc := isCosupportedInNonGoodLocus_of_isOpenIn_of_isCosupportedIn_pull hX hF hYv hYmod.1 hVo hcI hcB
  have hL := hL1 k K D X (normalizedBlowup W Jm) Vm hX hmod hPG
  have hinv1 := hL.2.1 _ hZ1 (fun R hR => ((hsees i).2 R hR).1)
  have hinv2 := hL.2.1 _ hZ2 (fun R hR => ((hsees i).2 R hR).2)
  have hinv := (hL.2.2 _ _ hZ1 hZ2 hinv1 hinv2).1
  have hbpg := (hI k K D X (normalizedBlowup W Jm) Vm hX hmod hPG _ hZc hinv).1
  obtain ⟨J₂, hJ₂, hnbl, hopen, hpre, hover, htube⟩ := exists_isFrameSupportedIdeal_nbl_nbl_closeUp hX hF hJm hVo hcI hcB
  have hY2 : IsNormalVariety (normalizedBlowup W J₂) := (isFrameBlowupModel_isVariety_modif hWv ⟨J₂, hJ₂, rfl⟩).1
  have hpts : ∀ R'' ∈ normalizedBlowup Vm (addIdeal (pullback W (Ψ i).J₁) (pullback W (Ψ i).J₂)),
      IsLocalSubalgebra R'' ∧ ∃ R ∈ Vm, Dominates R'' R := fun R'' hR'' =>
    ⟨Seeing.isLocalSubalgebra_of_mem_isVariety hY2 (hopen.1 hR''), over_nbl_self Vm _ R'' hR''⟩
  have sTr : ∀ {q : IdealQuotientPresentation k K}, SeesPresentation W β Vm q →
      SeesPresentation W β (normalizedBlowup Vm (addIdeal (pullback W (Ψ i).J₁) (pullback W (Ψ i).J₂))) q := fun h =>
    sees_of_forall_dominates hWv hYv hYmod.1 hVo.1 h hpts
  refine ⟨J₂, _, hJ₂, by rw [← hnbl]; exact hbpg, ?_, over_trans hover hoverW', htube.trans htubeV, sTr hsb,
    fun j => sTr (hsees j), fun j hj => ?_⟩
  · rw [hpre, hpreV, preimageModel_preimageModel_of_over hW' hVW' hover hoverW' (fun R hR => Seeing.isLocalSubalgebra_of_mem_isVariety hY2 hR)]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact seesPresentationStrongly_of_forall_dominates hWv hYv hYmod.1 hVo.1 (hstr j hj) hpts
    · have hji : j = i := Fin.ext (hj.trans hi.symm)
      subst hji
      refine ⟨sTr (hsees j), ⟨⟨?_, hp.2.1, hp.2.2⟩, fun R'' hR'' => ⟨?_, ((sTr (hsees j)).2 R'' hR'').2⟩⟩,
        minZero_fn_eq_min_zero hWv hβ hp⟩
      · exact ⟨((ChartProperties.idealSheafAxioms k).ops hp.1.1 hp.2.1.1).2.1,
          ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hWv) hp.1.1 hp.2.1.1 hp.1.2).2.1⟩
      · obtain ⟨hl, R, hR, hd⟩ := hpts R'' hR''
        obtain ⟨R₀, hR₀, hd0⟩ := hVW R hR
        have hVv : IsNormalVariety Vm := (ChartProperties.normalVarietyProperties k).openVar K Vm (normalizedBlowup W Jm) hYv hVo ⟨R, hR⟩
        obtain ⟨g, hg⟩ := ((ChartProperties.normalizedBlowupChartDescription k).var hVv hcI).2.2.1 R'' hR''
        refine ⟨g, ?_⟩
        rw [← hg]
        have oW := (ChartProperties.idealSheafAxioms k).pull_ops (I := (Ψ j).J₁) (J := (Ψ j).J₂) hWv hl ⟨R₀, hR₀, Seeing.dominates_trans hd hd0⟩
        have oV := (ChartProperties.idealSheafAxioms k).pull_ops (I := pullback W (Ψ j).J₁) (J := pullback W (Ψ j).J₂) hVv hl ⟨R, hR, hd⟩
        show pullback W (addIdeal (Ψ j).J₁ (Ψ j).J₂) R'' = _
        rw [oW.2.1, oV.2.1]
        unfold addIdeal
        rw [(ChartProperties.idealSheafAxioms k).pull_pull hWv hVv hVW hl ⟨R, hR, hd⟩, (ChartProperties.idealSheafAxioms k).pull_pull hWv hVv hVW hl ⟨R, hR, hd⟩]

end

end Foliation.Curves.GlobalStep

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

theorem structureRefinementSeesFamily_of_principalisationByDescentBlowup_derivationBracketIdealsExist_blowupOfInvariantIdealPreGood_invariantIdealBasicProperties_descentStabilizesUniformly (hP : PrincipalisationByDescentBlowup.{u}) (hL5 : DerivationBracketIdealsExist.{u}) (hI : BlowupOfInvariantIdealPreGood.{u}) (hL1 : InvariantIdealBasicProperties.{u})
    (hDS : DescentStabilizesUniformly.{u}) : StructureRefinementSeesFamily.{u} := by
  intro k K _ _ _ _ D X W β hX hF Kc _hKc W' V hS n Ψ hΨ
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  obtain ⟨⟨J, hJ, rfl⟩, hPG, hnhds⟩ := hS
  have hYv : IsNormalVariety (normalizedBlowup W J) := (isFrameBlowupModel_isVariety_modif hWv ⟨J, hJ, rfl⟩).1
  have key : ∀ m ≤ n, ∃ Jm Vm, IsImprovementStage D X W β (normalizedBlowup W J) V Ψ m Jm Vm := by
    intro m
    induction m with
    | zero => intro _; exact exists_isImprovementStage_zero hP hL5 hDS hX hF hJ hPG hΨ
    | succ m ih =>
      intro hm
      obtain ⟨Jm, Vm, hg⟩ := ih (by omega)
      exact exists_isImprovementStage_succ hI hL1 hX hF hYv hPG.1.1 hg ⟨m, hm⟩ rfl
  obtain ⟨Jn, Vn, hJn, hPGn, hpre, hover, htube, hsb, -, hstr⟩ := key n le_rfl
  exact ⟨normalizedBlowup W Jn, Vn, ⟨⟨Jn, hJn, rfl⟩, hPGn, by rw [htube]; exact hnhds⟩, hover, hpre, htube, hsb,
    fun i => hstr i i.2⟩

end Foliation.Curves.GlobalStep
