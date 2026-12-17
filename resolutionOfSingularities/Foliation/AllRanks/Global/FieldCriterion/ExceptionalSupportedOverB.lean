import Foliation.AllRanks.Global.FieldCriterion.IsomorphismOverOm

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

section Gen

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem dominates_trans {A B C : Subalgebra k L} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem dominates_base_of_nbl_chain (Ys : ℕ → Model k L) (cs : ℕ → IdealSheaf k L) (l : ℕ)
    (hstep : ∀ i < l, Ys (i + 1) = normalizedBlowup (Ys i) (cs i)) :
    ∀ i ≤ l, ∀ R ∈ Ys i, ∃ R₀ ∈ Ys 0, Dominates R R₀ := by
  intro i
  induction i with
  | zero => exact fun _ R hR => ⟨R, hR, dominates_refl R⟩
  | succ i ih =>
    intro hi R hR
    rw [hstep i (by omega)] at hR
    obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hR
    obtain ⟨R₀, hR₀, hd0⟩ := ih (by omega) R₁ hR₁
    exact ⟨R₀, hR₀, dominates_trans hd hd0⟩

end Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem dominates_toE (K : IntermediateField k E) {R R' : Subalgebra k K} (h : Dominates R' R) :
    Dominates (Statement.mapToExtension K R') (Statement.mapToExtension K R) := by
  refine ⟨Subalgebra.map_mono h.1, ?_⟩
  rintro x ⟨hx, hxU⟩
  obtain ⟨y, hy, rfl⟩ := hx
  have hyN : y ∈ nonUnits R := by
    refine ⟨hy, fun hU => hxU ⟨⟨y, hy, rfl⟩, (map_ne_zero K.val).2 hU.2.1, ⟨y⁻¹, hU.2.2, map_inv₀ K.val y⟩⟩⟩
  have hyN' := (h.2 hyN).2
  refine ⟨⟨y, h.1 hy, rfl⟩, ?_⟩
  rintro ⟨-, hne, z, hz, hzeq⟩
  have hz' : z = y⁻¹ := by
    apply Subtype.val_injective
    have hzz : (z : E) = (y : E)⁻¹ := hzeq
    rw [hzz]
    first
      | exact (IntermediateField.coe_inv y).symm
      | simp
  refine hyN' ⟨h.1 hy, fun h0 => hne (by rw [h0, map_zero]), ?_⟩
  rw [← hz']
  exact hz

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem exists_dominated_mem_W [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {V : Model k K} (hV : ff.IsFrameOpen V)
    {R : Subalgebra k K} (hR : R ∈ V) : ∃ R₂ ∈ ff.model, Dominates R R₂ := by
  obtain ⟨W', h1, h2⟩ := hV
  by_cases hB : ff.residualLocus.Nonempty
  · obtain ⟨hBM, hVW', -⟩ := h1 hB
    obtain ⟨J, -, rfl⟩ := hBM
    obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd⟩ := hVW'.1 hR
    exact ⟨R₂, hR₂, hd⟩
  · have hB' : ff.residualLocus = ∅ := Set.not_nonempty_iff_eq_empty.1 hB
    obtain ⟨-, hVξ⟩ := h2 hB'
    exact ⟨R, ff.isOpenIn_adaptedNbhd.1 (hVξ.1 hR), dominates_refl R⟩

theorem exceptional_trivial_offB (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) :
    ∀ i < S.length, ∀ R ∈ S.coarseSpace (i + 1), ¬ ff.IsOverResidualLocus R → IsDivisorZeroAt (pullback (S.coarseSpace i) (S.coarseIdeal i)) R := by
  have : IsAlgClosed k := h0.1
  have hEt := isEtaleChart_of_isResolutionOutput K F X π hCP hS
  have hVo : ff.IsFrameOpen V := hD.1.1.1
  obtain ⟨-, hX, -, ⟨W, hW, hVW⟩, -⟩ := hCP
  obtain ⟨hY0, -, -, -, h1p, h2, -⟩ := hS
  intro i hi R hR hnot
  have hstep := (h1p.2 i hi).2.2.1
  have hR' : R ∈ normalizedBlowup (S.coarseSpace i) (S.coarseIdeal i) := by
    rw [← hstep]
    exact hR
  have hRl : IsLocalSubalgebra R := isLocalSubalgebra_of_mem_nbl hR'
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hR'
  obtain ⟨W', hW', hYW'⟩ := (h1p.1 i (le_of_lt hi)).1
  have hv : IsNormalVariety (S.coarseSpace i) := isNormalVariety_of_openIn_model hX hW' hYW' ⟨R₁, hR₁⟩
  have hc : IsCoherentIdeal (S.coarseSpace i) (S.coarseIdeal i) := (h1p.2 i hi).2.1
  have hvOpen : IsOpenSubspace (S.coarseSpace i) (S.coarseSpace i) := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hv hR⟩
  obtain ⟨hsub, -, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt hvOpen hc hR₁
  have h1 : (1 : K) ∈ S.coarseIdeal i R₁ := by
    by_contra h1
    obtain ⟨c, Q, hQ, hlies, hj⟩ := ((h1p.2 i hi).2.2.2.2.2 R₁ hR₁).1 h1
    obtain ⟨R₀₀, hR₀₀, hd00⟩ :=
      dominates_base_of_nbl_chain S.coarseSpace S.coarseIdeal S.length (fun i hi => (h1p.2 i hi).2.2.1) i (le_of_lt hi) R₁ hR₁
    have hlies0 : Stages.LiesOverPoint K ((S.charts i).chart c) Q R₀₀ := dominates_trans hlies (dominates_toE K hd00)
    have hNEc := h2.1 i hi _ (hEt i (le_of_lt hi) c) (Stages.isSystemChart_member K _ c) Q hQ hj R₀₀ hR₀₀ hlies0
    rw [hY0] at hNEc hR₀₀
    obtain ⟨R₃, hR₃, -, -, -, -, -, -, hd3⟩ := id hR₀₀
    have hOB := (hNE R₀₀ hNEc R₃ hR₃ hd3).2
    have hVv : IsNormalVariety V := isNormalVariety_of_openIn_model hX hW hVW ⟨R₃, hR₃⟩
    obtain ⟨R₂, hR₂, hd2⟩ := exists_dominated_mem_W K F X π ff hVo hR₃
    exact not_isOverResidualLocus_of_dominates ff hRl (isLocalSubalgebra_of_mem_variety hVv hR₃) hR₂ (dominates_trans (dominates_trans hd hd00) hd3) hd2
      hnot hOB
  unfold IsDivisorZeroAt
  rw [(ChartProperties.idealSheafAxioms k).pull_at hv hR₁ hRl hd]
  exact spanIn_eq_one_of_one_mem h1 (fun x hx => hd.1 (hsub hx))

end Foliation.AllRanks.Global.FieldCriterion
