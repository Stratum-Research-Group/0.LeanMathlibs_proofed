import Foliation.Curves.GlobalStep.LocalStructureCombination
import Foliation.Curves.GlobalStep.PhiAndLocalEquations
import Foliation.Curves.GlobalStep.UnionOfPreGoodOpens
import Foliation.Curves.GlobalStep.LcLocusClosed

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

def ExistsPtWithSupportCentered : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (W : Model k K), IsNormalVariety W →
    ∀ y ξ : Subalgebra k K, y ∈ W → ξ ∈ W → y ≤ ξ → ∃ w : SeminormPoint k K, w.R = ξ ∧ w.HasCenter y

def PointKrullDimBounded : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K],
    ∃ N : ℕ, ∀ R : Subalgebra k K, IsPoint R → ringKrullDim R ≤ ((N : ℕ∞) : WithBot ℕ∞)

section

section
variable {k K : Type u} [Field k] [CharZero k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem ringKrullDim_lt_of_lt {W : Model k K} (hW : IsNormalVariety W) {y ξ : Subalgebra k K} (hy : y ∈ W) (hξ : ξ ∈ W) (hle : y ≤ ξ)
    (hne : y ≠ ξ) : ringKrullDim ξ < ringKrullDim y := by
  have hspec : ξ ∈ spec y := ((ChartProperties.normalVarietyProperties k).gen hW hy).2 ⟨hξ, hle⟩
  obtain ⟨p, hp, hpiff, -, hloc⟩ := (ChartProperties.subalgebraSpectrumProperties k).atPrime hle hspec
  obtain ⟨hyl, -, -, hyN, -, -, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).pt (FrameOfVariety.isPoint_of_mem_isVariety hW hy)
  have : IsLocalRing y := (ChartProperties.subalgebraSpectrumProperties k).loc_iff.1 hyl
  have : IsNoetherianRing y := hyN
  let _ : Algebra y ξ := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have := hloc
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p ξ, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  have hlt : p < IsLocalRing.maximalIdeal y := by
    refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) ?_
    intro heq
    apply hne
    have hdom : Dominates ξ y := by
      refine ⟨hle, fun f hf => ⟨hle hf.1, ?_⟩⟩
      have hm : (⟨f, hf.1⟩ : y) ∈ IsLocalRing.maximalIdeal y := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact fun hu => hf.2 (((ChartProperties.subalgebraSpectrumProperties k).isU_iff (⟨f, hf.1⟩ : y)).2 hu)
      rw [← heq] at hm
      exact (hpiff _).1 hm
    exact (ChartProperties.normalVarietyProperties k).dom_eq hW hy hξ (FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hW hξ) hdom (FrameOfVariety.dominates_refl ξ)
  exact WithBot.coe_lt_coe.2 (Ideal.height_strict_mono_of_isPrime hlt)

noncomputable def krullDimTrunc (N : ℕ) (R : Subalgebra k K) : ℕ :=
  Nat.findGreatest (fun i : ℕ => ((i : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim R) N

theorem natCast_succ_le_of_lt {n : ℕ} {x : WithBot ℕ∞} (h : ((n : ℕ∞) : WithBot ℕ∞) < x) :
    (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ x := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h not_lt_bot
  | coe e =>
    rw [WithBot.coe_lt_coe] at h
    rw [WithBot.coe_le_coe]
    have := (ENat.add_one_le_iff (ENat.natCast_ne_top n)).2 h
    exact_mod_cast this

theorem krullDimTrunc_lt {N : ℕ} {a b : Subalgebra k K} (hab : ringKrullDim a < ringKrullDim b)
    (hb : ringKrullDim b ≤ ((N : ℕ∞) : WithBot ℕ∞)) : krullDimTrunc N a < krullDimTrunc N b := by
  have ha0 : (((0 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim a := by
    have := ringKrullDim_nonneg_of_nontrivial (R := a)
    exact_mod_cast this
  have hspec : ((krullDimTrunc N a : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim a := by
    unfold krullDimTrunc
    exact Nat.findGreatest_spec (P := fun i : ℕ => ((i : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim a) (Nat.zero_le N) ha0
  have hsucc := natCast_succ_le_of_lt (lt_of_le_of_lt hspec hab)
  have hle : krullDimTrunc N a + 1 ≤ N := by
    have := hsucc.trans hb
    exact_mod_cast this
  unfold krullDimTrunc
  exact Nat.le_findGreatest (P := fun i : ℕ => ((i : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim b) hle hsucc

theorem ring_le_iff_inorm_closureIdeal_eq_zero {W : Model k K} (hW : IsNormalVariety W) {ξ : Subalgebra k K} (hIi : IsCoherentIdeal W (closureIdeal ξ))
    {w : SeminormPoint k K} (hwR : w.R ∈ W) {R : Subalgebra k K} (hR : R ∈ W) (hc : w.HasCenter R) :
    w.R ≤ ξ ↔ idealNorm W (closureIdeal ξ) w = 0 := by
  obtain ⟨-, -, T, hT, ⟨f₀, hf₀T, -⟩, hIR⟩ := (ChartProperties.idealSheafAxioms k).at_pt (FrameOfVariety.isOpenIn_self hW) hIi hR
  have hTR : T ⊆ R := fun x hx => FrameOfVariety.isCoherentIdeal_subset hW hIi hR (by rw [hIR]; exact Submodule.subset_span hx)
  obtain ⟨⟨g, hgT, hg⟩, hle⟩ := (ChartProperties.valuationPointAxioms k).norm hW hR hc hT ⟨f₀, hf₀T⟩ hTR hIR
  constructor
  · intro hwξ
    rw [hg]
    have hgI : g ∈ closureIdeal ξ R := by rw [hIR]; exact Submodule.subset_span hgT
    have hgw : g ∈ w.R := hc.1 (hTR hgT)
    have hgn : g ∈ nonUnits ξ := hgI.2 (le_trans hc.1 hwξ)
    exact (w.supp g hgw).2 (fun hu => hgn.2 ⟨hwξ hu.1, hu.2.1, hwξ hu.2.2⟩)
  · intro h0
    by_contra hn
    have hloc : IsLocalSubalgebra w.R := (ChartProperties.valuationPointAxioms k).loc w
    have h1 : (1 : K) ∈ closureIdeal ξ w.R := ⟨w.R.one_mem, fun h => absurd h hn⟩
    rw [(ChartProperties.idealSheafAxioms k).gen hW hIi hR hwR hc.1] at h1
    have hsub : closureIdeal ξ R ⊆ nonUnits w.R := by
      intro f hf
      have hfw : f ∈ w.R := hc.1 (FrameOfVariety.isCoherentIdeal_subset hW hIi hR hf)
      have hv : w.v f = 0 := le_antisymm ((hle f hf).trans h0.le) (w.nonneg f)
      exact ⟨hfw, (w.supp f hfw).1 hv⟩
    exact (spanIn_subset_nonUnits hloc le_rfl hsub h1).2 (isUnitIn_one _)

theorem isClosed_setOf_ring_le {W : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) {ξ : Subalgebra k K}
    (hξ : ξ ∈ W) : IsClosed {w : AnalyticFrameLocus W β | w.pt.R ≤ ξ} := by
  by_cases htop : ξ = ⊤
  · subst htop
    have : {w : AnalyticFrameLocus W β | w.pt.R ≤ ⊤} = Set.univ := Set.eq_univ_of_forall (fun w => show w.pt.R ≤ ⊤ from le_top)
    rw [this]; exact isClosed_univ
  · have hIi : IsCoherentIdeal W (closureIdeal ξ) := ((ChartProperties.idealSheafAxioms k).closure hW hξ htop).1
    have hc := FrameOfVariety.continuous_inorm hW hβ (FrameOfVariety.isModel_ofVariety_self hW hβ) hIi
    have heq : {w : AnalyticFrameLocus W β | w.pt.R ≤ ξ} = (fun w : AnalyticFrameLocus W β => idealNorm W (closureIdeal ξ) w.pt) ⁻¹' {0} := by
      ext w
      obtain ⟨R, hR, hcR⟩ := FrameOfVariety.exists_centre_on_model hW hβ (FrameOfVariety.isModel_ofVariety_self hW hβ) w
      exact ring_le_iff_inorm_closureIdeal_eq_zero hW hIi w.2.1.1 hR hcR
    rw [heq]; exact isClosed_singleton.preimage hc

theorem mem_of_tube_mem_nhdsSet (hPt : ExistsPtWithSupportCentered.{u}) {D : Derivation k K K} {X W : Model k K} (hX : HasCoherentNonGoodLocus D X) (hW : IsNormalVariety W)
    {β : IdealSheaf k K} (hF : IsFrame D X W β) {ξ : Subalgebra k K} (hξ : ξ ∈ W) (h1ξ : (1 : K) ∈ β ξ)
    {W' V : Model k K} (hB : IsFrameBlowupModel W β W') (hV : IsOpenSubspace V W')
    (hnb : tube W β V ∈ nhdsSet {w : AnalyticFrameLocus W β | w.pt.R ≤ ξ})
    {y : Subalgebra k K} (hy : y ∈ W') (hξ' : ξ ∈ W') (hyξ : y ≤ ξ) (hyB : (1 : K) ∉ pullback W β y) : y ∈ V := by
  have hβ : IsCoherentIdeal W β := hF.2.1
  obtain ⟨hW'v, hMod⟩ := Seeing.isFrameBlowupModel_isVariety_modif hW hB
  obtain ⟨w₀, hw₀R, hw₀c⟩ := hPt k K W' hW'v y ξ hy hξ' hyξ
  obtain ⟨R₀, hR₀, hd⟩ := hMod.1 y hy
  have hc₀ : w₀.HasCenter R₀ := FrameOfVariety.centre_of_dominates hw₀c hd
  have h1R₀ : (1 : K) ∉ β R₀ := fun h => hyB (Submodule.subset_span ⟨R₀, hR₀, hd, h⟩)
  have hops := (ChartProperties.valuationPointAxioms k).norm_ops hW hβ hβ ⟨R₀, hR₀, hc₀⟩
  have hlt : idealNorm W β w₀ < 1 :=
    lt_of_le_of_ne hops.2.2.2.2.2.1 (fun h => h1R₀ ((hops.2.2.2.2.2.2 R₀ hR₀ hc₀).1 h))
  have hwW : w₀.R ∈ W := by rw [hw₀R]; exact hξ
  have hw1 : (1 : K) ∈ β w₀.R := by rw [hw₀R]; exact h1ξ
  have htube : w₀ ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).tube (GradedVarietyWithBoundary.ofVariety W hW β hβ).space :=
    ⟨hwW, hw1, R₀, hR₀, hc₀⟩
  have hpos : 0 < idealNorm W β w₀ := (modelProperties k).idealNorm_pos (FrameOfVariety.isModel_ofVariety_self hW hβ) (FrameOfVariety.isOpenIn_self hW) hβ
    ((FrameOfVariety.isCosupportedIn_iff_pull hW hβ subset_rfl).1 (FrameOfVariety.isCosupportedIn_self hW hβ)) htube
  obtain ⟨⟨w', hw'L, t, -, hpow, hciff⟩, -⟩ :=
    (tubeOpenClosedAndPreimage k K D X W β hX hF).2.2.1 w₀ hwW hw1 ⟨R₀, hR₀, hc₀⟩ hpos hlt
  have hKc : (⟨w', hw'L⟩ : AnalyticFrameLocus W β) ∈ {w : AnalyticFrameLocus W β | w.pt.R ≤ ξ} := by
    show w'.R ≤ ξ
    rw [hpow.1, hw₀R]
  obtain ⟨R, hRV, hcR⟩ := subset_of_mem_nhdsSet hnb hKc
  have hRy : R = y := (ChartProperties.valuationPointAxioms k).cen_uniq hW'v (hV.1 hRV) hy hcR ((hciff y).2 hw₀c)
  rw [← hRy]; exact hRV

theorem preGoodBlowupNearClosure_step (hREL : ExistsFrameModelVeryGoodAtCentre.{u}) (h4 : VeryGoodLocusIsOpenAndPreGood.{u}) (hG : StructureOfCompactUnion.{u}) (hPt : ExistsPtWithSupportCentered.{u})
    (D : Derivation k K K) (hD : D ≠ 0) {sX : ℕ} {AX : Fin sX → Subalgebra k K} (hXc : IsCompleteModel k AX)
    (hs : IsSmoothModel k AX) {W : Model k K} (hWm : IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W) {ξ : Subalgebra k K}
    (hξ : ξ ∈ W) (hξV : IsVeryGood D (spaceOfAffineCharts AX) W ξ)
    (hIH : ∀ (W₁ : Model k K) (y₁ : Subalgebra k K), IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W₁ → y₁ ∈ W₁ →
      IsVeryGood D (spaceOfAffineCharts AX) W₁ y₁ → ringKrullDim ξ < ringKrullDim y₁ → PreGoodBlowupNearClosure D (spaceOfAffineCharts AX) W₁ y₁) :
    PreGoodBlowupNearClosure D (spaceOfAffineCharts AX) W ξ := by
  have hX : HasCoherentNonGoodLocus D (spaceOfAffineCharts AX) := singularLocusClosedByIdeal k K D hD sX AX hXc hs
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hWm
  have hVGpg : IsPreGood D (spaceOfAffineCharts AX) W (vgLocus D (spaceOfAffineCharts AX) W) := h4 k K D hD sX AX hXc hs W hWm
  have hVG : IsOpenSubspace (vgLocus D (spaceOfAffineCharts AX) W) W := hVGpg.1
  have hF := isFrame_badLocusIdeal hX hWm hW hVG hξ hξV
  have hβ := hF.2.1
  have hβspec := isCoherentIdeal_badLocusIdeal_and_one_mem_iff hW hVG hξ hξV
  have h1ξ : (1 : K) ∈ badLocusIdeal D (spaceOfAffineCharts AX) W ξ ξ := (hβspec.2 ξ hξ).2 (Or.inl hξV)
  have hcosZ := badLocusIdeal_isCosupportedIn_pull_nonGoodLocusIdeal (ξ := ξ) hX hWm hW
  have : CompactSpace (AnalyticFrameLocus W (badLocusIdeal D (spaceOfAffineCharts AX) W ξ)) := FrameOfVariety.compactSpace_LT hW hβ
  have hKc : IsCompact {w : AnalyticFrameLocus W (badLocusIdeal D (spaceOfAffineCharts AX) W ξ) | w.pt.R ≤ ξ} := (isClosed_setOf_ring_le hW hβ hξ).isCompact
  have hloc : ∀ w ∈ {w : AnalyticFrameLocus W (badLocusIdeal D (spaceOfAffineCharts AX) W ξ) | w.pt.R ≤ ξ},
      ∃ N : Set (AnalyticFrameLocus W (badLocusIdeal D (spaceOfAffineCharts AX) W ξ)), N ∈ nhds w ∧ IsClosed N ∧ ∃ W₂ V₂ : Model k K,
        IsPreGoodStructureNear D (spaceOfAffineCharts AX) W (badLocusIdeal D (spaceOfAffineCharts AX) W ξ) N W₂ V₂ := by
    intro w hwK
    have hwVG : IsVeryGood D (spaceOfAffineCharts AX) W w.pt.R := isVeryGood_of_one_mem_badLocusIdeal hW hVG hξ hξV w.2.1.1 hwK w.2.1.2.1
    obtain ⟨W₁, hW₁, y₁, hy₁, hc, hvg₁⟩ := hREL k K D hD sX AX hXc hs W hWm hW _ hβ hcosZ w.pt w.2 hwVG
    obtain ⟨J, ⟨hJi, -, hJc⟩, hW₁eq⟩ := hW₁
    have hJB : IsFrameSupportedIdeal W (badLocusIdeal D (spaceOfAffineCharts AX) W ξ) J := ⟨hJi, (FrameOfVariety.isCosupportedIn_iff_pull hW hβ subset_rfl).2 hJc⟩
    have hA := (bModelIsModelDominatesBoth k K D _ W _ hX hF J hJB).1
    subst hW₁eq
    have hW₁v : IsNormalVariety (normalizedBlowup W J) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJi).1
    have hO : LiesOver (normalizedBlowup W J) W := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJi).2.1.1
    have hξ₁ := (hA.2 ξ).1 ⟨hξ, h1ξ⟩
    have hB1 := one_not_mem_pull_of_centre hW hβ hW₁v hO w hy₁ hc
    have hne : y₁ ≠ ξ := fun h => hB1 (by rw [h]; exact hξ₁.2)
    have hle : y₁ ≤ ξ := le_trans hc.1 hwK
    have hdim := ringKrullDim_lt_of_lt hW₁v hy₁ hξ₁.1 hle hne
    exact exists_structure_near_point hX hW hF w ⟨J, ⟨hJi, trivialGrading_isInvariantIdeal hJi, hJc⟩, rfl⟩ hy₁ hc
      (hIH _ y₁ hA.1 hy₁ hvg₁ hdim)
  obtain ⟨W', V, hBm, hVpg, hnb⟩ := exists_structure_of_isCompact hG hX hF hW hKc hloc
  obtain ⟨J, hJB, rfl⟩ := hBm
  obtain ⟨hW'm, hiff⟩ := (bModelIsModelDominatesBoth k K D _ W _ hX hF J hJB).1
  have hξW' := ((hiff ξ).1 ⟨hξ, h1ξ⟩).1
  have hVGsub : vgLocus D (spaceOfAffineCharts AX) W ⊆ normalizedBlowup W J := fun R hR =>
    ((hiff R).1 ⟨hR.1, (hβspec.2 R hR.1).2 (Or.inl hR)⟩).1
  have hVGo' : IsOpenSubspace (vgLocus D (spaceOfAffineCharts AX) W) (normalizedBlowup W J) := ⟨hVGsub, hVG.2⟩
  have hVGpg' := (preGoodIndependentOfModel k K D _ W (normalizedBlowup W J) _ hX.1 hWm hW'm hVG hVGo').1 hVGpg
  have hU := preGoodUnion k K D _ (normalizedBlowup W J) hX.1 hW'm (ULift.{u} Bool)
    (fun i => if i.down then V else vgLocus D (spaceOfAffineCharts AX) W)
    (fun i => by rcases i with ⟨_ | _⟩ <;> simp only [Bool.false_eq_true, if_false, if_true] <;> assumption)
  refine ⟨J, hJB.1, hJB.2, hW'm, hξW', _, hU, fun R' hR' hR'ξ => ?_⟩
  rw [Set.mem_iUnion]
  by_cases h1 : (1 : K) ∈ pullback W (badLocusIdeal D (spaceOfAffineCharts AX) W ξ) R'
  · obtain ⟨hRW, h1R⟩ := (hiff R').2 ⟨hR', h1⟩
    refine ⟨⟨false⟩, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact isVeryGood_of_one_mem_badLocusIdeal hW hVG hξ hξV hRW hR'ξ h1R
  · refine ⟨⟨true⟩, ?_⟩
    simp only [if_true]
    exact mem_of_tube_mem_nhdsSet hPt hX hW hF hξ h1ξ ⟨J, hJB, rfl⟩ hVpg.1 hnb hR' hξW' hR'ξ h1

end

theorem preGoodBlowupNearClosure_all (hREL : ExistsFrameModelVeryGoodAtCentre.{u}) (h4 : VeryGoodLocusIsOpenAndPreGood.{u}) (hG : StructureOfCompactUnion.{u}) (hPt : ExistsPtWithSupportCentered.{u})
    (hDim : PointKrullDimBounded.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    (D : Derivation k K K) (hD : D ≠ 0) {sX : ℕ} {AX : Fin sX → Subalgebra k K} (hXc : IsCompleteModel k AX)
    (hs : IsSmoothModel k AX) :
    ∀ (W : Model k K) (ξ : Subalgebra k K), IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W → ξ ∈ W → IsVeryGood D (spaceOfAffineCharts AX) W ξ →
      PreGoodBlowupNearClosure D (spaceOfAffineCharts AX) W ξ := by
  have := perfectBaseField_of_charZero k
  obtain ⟨N, hN⟩ := hDim k K
  have hXv : IsNormalVariety (spaceOfAffineCharts AX) := (singularLocusClosedByIdeal k K D hD sX AX hXc hs).1
  have key : ∀ n : ℕ, ∀ (W : Model k K) (ξ : Subalgebra k K), IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W → ξ ∈ W →
      IsVeryGood D (spaceOfAffineCharts AX) W ξ → N - krullDimTrunc N ξ ≤ n → PreGoodBlowupNearClosure D (spaceOfAffineCharts AX) W ξ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro W ξ hWm hξ hξV hn
      refine preGoodBlowupNearClosure_step hREL h4 hG hPt D hD hXc hs hWm hξ hξV (fun W₁ y₁ hW₁ hy₁ hvg₁ hdim => ?_)
      have hW₁v := isVariety_of_isPrincipalizingBlowupModel hXv hW₁
      have hb := hN y₁ (FrameOfVariety.isPoint_of_mem_isVariety hW₁v hy₁)
      have hlt := krullDimTrunc_lt hdim hb
      have hle : krullDimTrunc N y₁ ≤ N := Nat.findGreatest_le N
      exact ih (N - krullDimTrunc N y₁) (by omega) W₁ y₁ hW₁ hy₁ hvg₁ le_rfl
  intro W ξ hWm hξ hξV
  exact key _ W ξ hWm hξ hξV le_rfl

end

end Foliation.Curves.GlobalStep
