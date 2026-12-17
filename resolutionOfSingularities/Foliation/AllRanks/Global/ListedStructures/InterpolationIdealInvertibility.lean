import Foliation.AllRanks.Global.ListedStructures.ResolutionInterpolation
import Foliation.AllRanks.Global.FoliationFreePatching.SeeingPresentations
import Foliation.Curves.GlobalStep.BoundaryValuationTubes
import Foliation.Curves.GlobalStep.BoundaryValuationSpaceBasics

namespace Foliation.AllRanks.Global.ListedStructures
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Classical

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem interpolationIdealInvertible_of_frameReducedIdealIsIdeal_resolutionAlongIdealIsPiece (hβI : FrameReducedIdealIsIdeal.{u}) (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π) : InterpolationIdealInvertible K F X π := by
  intro hS ff V La ψ q p p' p1 p1' aa C hB hLP hpN hss hpfn hp1N hss1 hp1fn hIaa hCaa hC hCd hCge Sg Lp hres
  have : IsAlgClosed k := hS.1
  have : CharZero k := hS.2.1
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ : IsCoherentIdeal ff.model ff.β := hβI k E K F X π hS ff
  obtain ⟨W', hW'⟩ := hLP.1.1
  obtain ⟨hW'B, hVo, -⟩ := hW'.1 hB
  obtain ⟨hW'v, hW'm⟩ := Seeing.isFrameBlowupModel_isVariety_modif hW hW'B
  obtain ⟨-, hD4⟩ := cutOffIdealsExist k K ff.model ff.β hW hβ W' V hW'B hVo ψ q p p' hpN hss hpfn
  obtain ⟨⟨hbI, -, -⟩, -, hbv, -, -⟩ := hD4 C hC hCd
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, hVo.2⟩
  have hIa := ((ChartProperties.idealSheafAxioms k).ops hIaa hbI).2.1
  have hCa := ((ChartProperties.idealSheafAxioms k).ops_cos hVV hIaa hbI hCaa).2.1
  have hres' : FieldCriterion.IsResolutionAlongIdeal K F X π ff V La (addIdeal aa (cutOffIdealPos ff.model p p' C)) Sg Lp := hres
  obtain ⟨-, hL4b⟩ := hL4 hS ff V La _ hLP hIa hCa
  obtain ⟨-, ⟨a, haI, -, hSg⟩, -, hinv, -⟩ := hL4b Sg Lp hres'
  have t7 := (strongSeeingSplits k K ff.model ff.β hW hβ W' V hW'B hVo p1 p1' hss1).2.2
  rintro R ⟨hR, R₀, hR₀, hd⟩
  have hVv : IsNormalVariety V := GluingBlowupData.isVariety_of_isOpenIn hW'v hVo ⟨R₀, hR₀.1⟩
  have hnb := (ChartProperties.normalizedBlowupChartDescription k).var hVv haI
  have hSgv : IsNormalVariety Sg := hSg ▸ hnb.1
  have hSgV : LiesOver Sg V := hSg ▸ hnb.2.1.1
  have hVW : LiesOver V ff.model := fun R' hR' => hW'm.1 R' (hVo.1 hR')
  have hSgW : LiesOver Sg ff.model := FrameOfVariety.over_trans hSgV hVW
  obtain ⟨g, hg0, hg⟩ := hinv R hR
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hSgv hR
  have hRp : IsPoint R := Seeing.isPoint_of_mem_isVariety hSgv hR
  have hRN : IsNormal R := ((ChartProperties.subalgebraSpectrumProperties k).pt hRp).2.1
  have hPI : IsCoherentIdeal Sg (pullback V aa) := ((ChartProperties.idealSheafAxioms k).pull_idl hVv (FrameOfVariety.isOpenIn_self hSgv) hSgV hIaa).1
  obtain ⟨hPR, -, T, hTf, hT0, hT⟩ := (ChartProperties.idealSheafAxioms k).at_pt (FrameOfVariety.isOpenIn_self hSgv) hPI hR
  have hTsub : T ⊆ pullback V aa R := fun x hx => by rw [hT]; exact Submodule.subset_span hx
  have hTne : T.Nonempty := ⟨_, hT0.choose_spec.1⟩
  have hmono : pullback V aa R ⊆ pullback V (addIdeal aa (cutOffIdealPos ff.model p p' C)) R := by
    intro x hx
    unfold pullback spanIn at hx ⊢
    exact (Submodule.span_mono (fun f hf => by
      obtain ⟨R₁, hR₁, hd₁, hf'⟩ := hf
      exact ⟨R₁, hR₁, hd₁, Submodule.subset_span (Or.inl hf')⟩)) hx

  have key : ∀ w : SeminormPoint k K, w.R = ⊤ → w.HasCenter R → ∃ t ∈ T, w.v g ≤ w.v t := by
    intro w hwt hc
    have hc₀ : w.HasCenter R₀ := Seeing.centre_of_dominates hc hd
    have hcV : ∃ R' ∈ V, w.HasCenter R' := ⟨R₀, hR₀.1, hc₀⟩
    obtain ⟨⟨t, htT, ht⟩, hle⟩ := (ChartProperties.valuationPointAxioms k).norm hSgv hR hc hTf hTne (hTsub.trans hPR) hT
    have hna : idealNorm Sg (pullback V aa) w = idealNorm V aa w := (ChartProperties.valuationPointAxioms k).norm_pull hVv hSgv hSgV hIaa ⟨R, hR, hc⟩
    have hng : idealNorm V (addIdeal aa (cutOffIdealPos ff.model p p' C)) w = w.v g := Seeing.inorm_eq_v_generator hVv hSgv hSgV hIa hR hc hg
    have hmax := ((ChartProperties.valuationPointAxioms k).norm_ops hVv hIaa hbI hcV).2.1
    have hbb1 : idealNorm V (cutOffIdealPos ff.model p p' C) w ≤ 1 := ((ChartProperties.valuationPointAxioms k).norm_ops hVv hbI hbI hcV).2.2.2.2.2.1
    have hbb0 : 0 ≤ idealNorm V (cutOffIdealPos ff.model p p' C) w := ((ChartProperties.valuationPointAxioms k).norm_ops hVv hbI hbI hcV).2.2.2.2.1
    have hapos : 0 < idealNorm V aa w := by
      obtain ⟨f₀, hf₀T, hf₀0⟩ := hT0
      have := hle f₀ (hTsub hf₀T)
      rw [hna] at this
      exact lt_of_lt_of_le (Seeing.pt_v_pos w hwt hf₀0) this
    have hba : idealNorm V (cutOffIdealPos ff.model p p' C) w ≤ idealNorm V aa w := by
      by_cases h1 : (1 : K) ∈ pullback ff.model ff.β R
      ·
        have hpβ : IsCoherentIdeal V (pullback ff.model ff.β) := ((ChartProperties.idealSheafAxioms k).pull_idl hW (FrameOfVariety.isOpenIn_self hVv) hVW hβ).1
        have h1' : (1 : K) ∈ pullback V (pullback ff.model ff.β) R := by
          rw [(ChartProperties.idealSheafAxioms k).pull_pull hW hVv hVW hRl ⟨R₀, hR₀.1, hd⟩]; exact h1
        have h1₀ := Seeing.one_mem_of_one_mem_pull hVv hpβ hR₀.1 hRl hd h1'
        have h1a : (1 : K) ∈ aa R₀ := Seeing.one_mem_of_isCosupportedIn hVv hIaa hCaa hR₀.1 h1₀
        have h1p : (1 : K) ∈ pullback V aa R := Submodule.subset_span ⟨R₀, hR₀.1, hd, h1a⟩
        have := hle 1 h1p
        rw [w.one, hna] at this
        linarith
      ·
        obtain ⟨w', hw', s, hs, hpow, hc'⟩ := Seeing.exists_isRpow_mem_analyticFrameSet_centre hW hβ hSgW hR h1 hwt hc
        let wl : AnalyticFrameLocus ff.model ff.β := ⟨w', hw'⟩
        have hc'₀ : w'.HasCenter R₀ := Seeing.centre_of_dominates hc' hd
        have hwlV : wl ∈ tube ff.model ff.β V := ⟨R₀, hR₀.1, hc'₀⟩
        have hwlP : wl ∈ tube ff.model ff.β (effectiveLocus ff.model p1 V) := ⟨R₀, hR₀, hc'₀⟩
        rw [t7] at hwlP
        have hp1 : 0 ≤ p1.toFun ff.model ff.β wl := hwlP.2
        rw [hp1fn] at hp1
        have hψ : (q : ℝ) + 1 ≤ ψ wl := by push_cast at hp1; linarith
        have hbval := (hbv wl hwlV).1
        have haval := hCge wl hwlV
        have hCle : (C : ℝ) ≤ (C : ℝ) * max 0 (ψ wl - q) := by
          have : (1 : ℝ) ≤ max 0 (ψ wl - q) := le_max_of_le_right (by linarith)
          have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
          nlinarith
        have hw_le : negLogIdealNorm V aa w' ≤ negLogIdealNorm V (cutOffIdealPos ff.model p p' C) w' := by
          show negLogIdealNorm V aa wl.pt ≤ negLogIdealNorm V (cutOffIdealPos ff.model p p' C) wl.pt
          rw [hbval]; linarith
        have ea : idealNorm V aa w' = idealNorm V aa w ^ s := FrameOfVariety.inorm_isRpow hs hpow hVv hIaa
        have eb : idealNorm V (cutOffIdealPos ff.model p p' C) w' = idealNorm V (cutOffIdealPos ff.model p p' C) w ^ s :=
          FrameOfVariety.inorm_isRpow hs hpow hVv hbI
        rcases hbb0.eq_or_lt with h0 | h0
        · rw [← h0]; exact hapos.le
        · have ha' : 0 < idealNorm V aa w' := by rw [ea]; exact Real.rpow_pos_of_pos hapos s
          have hb' : 0 < idealNorm V (cutOffIdealPos ff.model p p' C) w' := by rw [eb]; exact Real.rpow_pos_of_pos h0 s
          unfold negLogIdealNorm at hw_le
          have hlog : idealNorm V (cutOffIdealPos ff.model p p' C) w' ≤ idealNorm V aa w' :=
            (Real.log_le_log_iff hb' ha').1 (by linarith)
          rw [ea, eb] at hlog
          exact (Real.rpow_le_rpow_iff hbb0 hapos.le hs).1 hlog
    refine ⟨t, htT, ?_⟩
    rw [← ht, hna, ← hng, hmax, max_eq_left hba]

  let T' : Set K := (fun x => x / g) '' T
  have hT'f : T'.Finite := hTf.image _
  have hT'0 : ∃ f ∈ T', f ≠ 0 := by
    obtain ⟨f, hf, hf0⟩ := hT0
    exact ⟨f / g, ⟨f, hf, rfl⟩, div_ne_zero hf0 hg0⟩
  have hT'R : T' ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    show x / g ∈ (R : Set K)
    have hx' : x ∈ spanIn R {g} := hg ▸ hmono (hTsub hx)
    unfold spanIn at hx'
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx'
    obtain ⟨r, hr⟩ := hx'
    rw [← hr, Subalgebra.smul_def, smul_eq_mul]
    have : (r : K) * g / g = r := by field_simp
    rw [this]; exact r.2
  have h1 : (1 : K) ∈ Desingularization.LogRegularModels.integralClosureIdeal R T' := by
    rw [(ChartProperties.valuativeCriterion k).test hRp hT'f hT'0]
    intro w hwt hc
    obtain ⟨t, htT, hle⟩ := key w hwt hc
    refine ⟨t / g, ⟨t, htT, rfl⟩, ?_⟩
    rw [w.one, Seeing.pt_v_div w hwt t hg0]
    exact (one_le_div (Seeing.pt_v_pos w hwt hg0)).2 hle
  obtain ⟨-, n, hn⟩ := (ChartProperties.integralClosureAxioms k).sub hRN hT'R h1
  rw [one_pow] at hn
  have hmul : ∀ y ∈ Submodule.span R T', g * y ∈ Submodule.span R T := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x', hx', rfl⟩ := hx
      have : g * (x' / g) = x' := by field_simp
      rw [this]; exact Submodule.subset_span hx'
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r hx
  have hgT : g ∈ Submodule.span R T := by
    have := hmul 1 hn
    rwa [mul_one] at this
  refine ⟨g, ?_⟩
  apply Set.Subset.antisymm
  · rw [← hg]; exact hmono
  · rw [hT]
    show (Submodule.span R {g} : Set K) ⊆ (Submodule.span R T : Set K)
    exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 (Set.singleton_subset_iff.2 hgT))

theorem resolutionInterpolation_kummerResolutionRel_of_frameReducedIdealIsIdeal_resolutionAlongIdealIsPiece (hβI : FrameReducedIdealIsIdeal.{u}) (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π) :
    ResolutionInterpolation K F X π (kummerResolutionRel K F X π) :=
  resolutionInterpolation_kummerResolutionRel_of_frameReducedIdealIsIdeal_interpolationIdealInvertible K F X π hβI hL4 (interpolationIdealInvertible_of_frameReducedIdealIsIdeal_resolutionAlongIdealIsPiece K F X π hβI hL4)

end Foliation.AllRanks.Global.ListedStructures
