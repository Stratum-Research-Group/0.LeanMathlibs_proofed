import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PullbackIdealSpanImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallValuationRings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_mem_normalizedBlowup_dominated (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk)
    {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf vk A.K}
    (hc : IsCubeInOneVariable A B i μ N) (hM : 0 < M) (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) (hs : A.IsStableIdeal (wallQuotientIdeal A N M a b))
    (hJ : IsCoherentIdealSheaf B.variety (idealMul (pullbackIdeal i A.variety (wallQuotientIdeal A N M a b)) (levelIdeal i A.variety μ M a b)))
    {R : Subalgebra vk.integer A.K} (hR : R ∈ wallQuotientOpen A N M a b) {O : Subalgebra vk.integer B.K}
    (hO : O ∈ DescentIdeals.wallValuationRings A B i μ M a b R) :
    ∃ Rs ∈ normalizedBlowup B.variety (idealMul (pullbackIdeal i A.variety (wallQuotientIdeal A N M a b)) (levelIdeal i A.variety μ M a b)), Dominates O Rs ∧
      (∀ O', IsValuationSubalgebra O' → Rs ≤ O' → O' ∈ DescentIdeals.wallValuationRings A B i μ M a b R) ∧
      ∃ R'' ∈ B.variety, Dominates Rs R'' ∧ ∃ Rc ∈ A.variety, Dominates R Rc ∧
        ∃ Rx ∈ A.variety, Rx ∈ spec Rc ∧ Dominates R'' (Rx.map (i.restrictScalars vk.integer)) := by
  classical
  have hXv : IsSeparatedVariety A.variety := A.F.var
  have hXB : IsSeparatedVariety B.variety := B.F.var
  obtain ⟨Rc, hRc, j, hj, hj0, E0, hE0, hRs, hdRc⟩ := hR.1
  have hRloc : IsLocalSubalgebra R := (hB.spec_iff.mp hRs).1
  have hRO : R ≤ O.comap (i.restrictScalars vk.integer) := hO.2.1
  obtain ⟨t, ht⟩ := A.pp Rc hRc
  obtain ⟨R'', hR''X, hdOR'', -, hμR'', Rx, hRxX, hRxs, hdR''x, -⟩ :=
    exists_center_of_mem_wallValuationRings hB hV hI hc hM hb hR hRc hRloc hdRc ht hO
  have hRcRx : Rc ≤ Rx := ((hV.gen hXv hRc).mp hRxs).2
  have hOloc : IsLocalSubalgebra O := (hB.val hO.1).1
  have hO'l : IsLocalSubalgebra (O.comap (i.restrictScalars vk.integer)) := isLocalSubalgebra_comap i hOloc
  have hRcO : Rc ≤ O.comap (i.restrictScalars vk.integer) := hdRc.1.trans hRO
  have haI : IsCoherentIdealSheaf A.variety a := ha.1.1
  have hbI : IsCoherentIdealSheaf A.variety b := hb.1.1
  have hsI : IsCoherentIdealSheaf A.variety (wallQuotientIdeal A N M a b) := hs.1.1
  obtain ⟨-, -, Ta, hTaf, ⟨fa, hfaT, hfa0⟩, haT⟩ := hI.at_pt (isOpenSubspace_self hV hXv) haI hRc
  obtain ⟨-, -, Tb, hTbf, ⟨fb, hfbT, -⟩, hbT⟩ := hI.at_pt (isOpenSubspace_self hV hXv) hbI hRc
  let Pa : Set B.K := i '' Ta
  let Pb : Set B.K := (fun y => μ ^ M * i y) '' Tb
  have hPaf : Pa.Finite := hTaf.image _
  have hPbf : Pb.Finite := hTbf.image _
  have hPane : Pa.Nonempty := ⟨i fa, fa, hfaT, rfl⟩
  have hPbne : Pb.Nonempty := ⟨μ ^ M * i fb, fb, hfbT, rfl⟩
  obtain ⟨ω, hωP, hωg⟩ := (hB.val hO.1).2.2 (Pa ∪ Pb) (hPaf.union hPbf) (hPane.mono Set.subset_union_left)
  have hω0 : ω ≠ 0 := by
    intro h
    have h1 : i fa ∈ span O {ω} := by rw [← hωg]; exact mem_span_of_mem (Or.inl ⟨fa, hfaT, rfl⟩)
    rw [h, mem_span_singleton] at h1
    obtain ⟨r, -, hr⟩ := h1
    rw [mul_zero] at hr
    exact hfa0 ((map_eq_zero_iff i i.toRingHom.injective).mp hr)
  have hij0 : i j ≠ 0 := (map_ne_zero i).mpr hj0
  have conv : ∀ O' : Subalgebra vk.integer B.K, R ≤ O'.comap (i.restrictScalars vk.integer) →
      span O' (i '' pullback A.variety a R) = span O' Pa ∧
      span O' ((fun y => μ ^ M * i y) '' pullback A.variety b R) = span O' Pb := by
    intro O' h
    have h2 : Rc ≤ O'.comap (i.restrictScalars vk.integer) := hdRc.1.trans h
    constructor
    · rw [hI.pull_at hXv hRc hRloc hdRc, span_image_span i h, haT, span_image_span i h2]
    · rw [hI.pull_at hXv hRc hRloc hdRc, span_image_mul_map_span i _ h, hbT, span_image_mul_map_span i _ h2]
  have heqO : span O Pa = span O Pb := by
    rw [← (conv O hRO).1, ← (conv O hRO).2]; exact hO.2.2.2
  have hsQimg : ∀ f ∈ wallQuotientIdeal A N M a b Rc, i f ∈ pullbackIdeal i A.variety (wallQuotientIdeal A N M a b) R'' := fun f hf =>
    map_mem_pullbackIdeal hI i hsI hRc hRxX hRcRx hdR''x hf
  have hPw : ∀ w ∈ Pa ∪ Pb, w ∈ levelIdeal i A.variety μ M a b R'' := by
    rintro w (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
    · have hfa : f ∈ a Rc := by rw [haT]; exact mem_span_of_mem hf
      exact mem_span_of_mem (Or.inr (map_mem_pullbackIdeal hI i haI hRc hRxX hRcRx hdR''x hfa))
    · have hfb : f ∈ b Rc := by rw [hbT]; exact mem_span_of_mem hf
      refine mem_span_of_mem (Or.inl (mem_span_of_mem ⟨μ ^ M, ?_, i f,
        map_mem_pullbackIdeal hI i hbI hRc hRxX hRcRx hdR''x hfb, rfl⟩))
      exact mem_span_of_mem (Set.mem_singleton _)
  have hprod : ∀ x ∈ pullbackIdeal i A.variety (wallQuotientIdeal A N M a b) R'', ∀ y ∈ levelIdeal i A.variety μ M a b R'',
      x * y ∈ idealMul (pullbackIdeal i A.variety (wallQuotientIdeal A N M a b)) (levelIdeal i A.variety μ M a b) R'' :=
    fun x hx y hy => mem_span_of_mem ⟨x, hx, y, hy, rfl⟩
  have hjR : i j ∈ pullbackIdeal i A.variety (wallQuotientIdeal A N M a b) R'' := hsQimg j hj
  have hsJ : i j * ω ∈ idealMul (pullbackIdeal i A.variety (wallQuotientIdeal A N M a b)) (levelIdeal i A.variety μ M a b) R'' :=
    hprod _ hjR _ (hPw ω hωP)
  have hs0 : i j * ω ≠ 0 := mul_ne_zero hij0 hω0
  have hsq : i '' wallQuotientIdeal A N M a b Rc ⊆ span O {i j} := by
    rintro _ ⟨f, hf, rfl⟩
    have hfj : f / j ∈ R := le_of_mem_spec hRs (by
      rw [hE0]; exact le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
    exact mem_span_singleton.mpr ⟨i (f / j), hRO hfj, by rw [← map_mul, div_mul_cancel₀ f hj0]⟩
  have hb1 : pullbackIdeal i A.variety (wallQuotientIdeal A N M a b) R'' ⊆ span O {i j} := fun x hx =>
    span_subset_of_subset_span hsq (pullbackIdeal_subset_span_image hB hV hI i hsI hRc hdOR'' hO'l hRcO hx)
  have hPO : span O (Pa ∪ Pb) ⊆ span O {ω} := by rw [hωg]
  have ha1 : pullbackIdeal i A.variety a R'' ⊆ span O {ω} := by
    intro x hx
    have h1 := pullbackIdeal_subset_span_image hB hV hI i haI hRc hdOR'' hO'l hRcO hx
    rw [haT, span_image_span i hRcO] at h1
    exact hPO (span_mono Set.subset_union_left h1)
  have hb2 : ∀ y ∈ pullbackIdeal i A.variety b R'', μ ^ M * y ∈ span O {ω} := by
    intro y hy
    have h1 := mul_mem_span_image_mul (μ ^ M) (pullbackIdeal_subset_span_image hB hV hI i hbI hRc hdOR'' hO'l hRcO hy)
    rw [Set.image_image, hbT, span_image_mul_map_span i _ hRcO] at h1
    exact hPO (span_mono Set.subset_union_right h1)
  have hw1 : levelIdeal i A.variety μ M a b R'' ⊆ span O {ω} := by
    apply span_subset_of_le hdOR''.1
    rintro x (hx | hx)
    · apply span_subset_of_le hdOR''.1 _ hx
      rintro _ ⟨c, hc', y, hy, rfl⟩
      obtain ⟨r, hr, rfl⟩ := mem_span_singleton.mp hc'
      rw [mul_assoc]
      exact mul_mem_span (hdOR''.1 hr) (hb2 y hy)
    · exact ha1 hx
  have hJO : idealMul (pullbackIdeal i A.variety (wallQuotientIdeal A N M a b)) (levelIdeal i A.variety μ M a b) R'' ⊆ span O {i j * ω} := by
    apply span_subset_of_le hdOR''.1
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨r1, hr1, rfl⟩ := mem_span_singleton.mp (hb1 hx)
    obtain ⟨r2, hr2, rfl⟩ := mem_span_singleton.mp (hw1 hy)
    exact mem_span_singleton.mpr ⟨r1 * r2, O.mul_mem hr1 hr2, by ring⟩
  have hE : normalizedBlowupChart R'' (idealMul (pullbackIdeal i A.variety (wallQuotientIdeal A N M a b)) (levelIdeal i A.variety μ M a b) R'') (i j * ω) ≤ O := by
    apply normalization_le_of_isValuationSubalgebra hB hO.1
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hdOR''.1 hx
    · obtain ⟨r, hr, rfl⟩ := mem_span_singleton.mp (hJO hy)
      show r * (i j * ω) / (i j * ω) ∈ O
      rw [mul_div_assoc, div_self hs0, mul_one]; exact hr
  obtain ⟨Rs, ⟨hRsE, hdORs⟩, -⟩ := hB.centre hOloc hE
  have hspan : idealMul (pullbackIdeal i A.variety (wallQuotientIdeal A N M a b)) (levelIdeal i A.variety μ M a b) R'' =
      span R'' (idealMul (pullbackIdeal i A.variety (wallQuotientIdeal A N M a b)) (levelIdeal i A.variety μ M a b) R'') := by
    show span R'' _ = span R'' (span R'' _)
    rw [span_span_eq le_rfl]
  have hRsN := (hN.at_pt hXB hJ hR''X hspan).mpr ⟨_, hsJ, hs0, hRsE⟩
  have hq : ∀ x ∈ idealMul (pullbackIdeal i A.variety (wallQuotientIdeal A N M a b)) (levelIdeal i A.variety μ M a b) R'', x / (i j * ω) ∈ Rs :=
    fun x hx => le_of_mem_spec hRsE (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
  have hqP : ∀ w ∈ Pa ∪ Pb, w / ω ∈ Rs := by
    intro w hw
    have := hq _ (hprod _ hjR _ (hPw w hw))
    rwa [mul_div_mul_left _ _ hij0] at this
  have hqs : ∀ f ∈ wallQuotientIdeal A N M a b Rc, i f / i j ∈ Rs := by
    intro f hf
    have := hq _ (hprod _ (hsQimg f hf) _ (hPw ω hωP))
    rwa [mul_div_mul_right _ _ hω0] at this
  have hdRsR : Dominates Rs R'' := dominates_of_le_of_dominates hdORs hdOR'' hRsN.2
  have hRsNorm : IsNormal Rs := by
    obtain ⟨Ach, hAch, hRsAch, -⟩ := hV.pt (hN.var hXB hJ).1 hRsN.1
    exact (hB.pt ⟨Ach, hAch, hRsAch⟩).2.1
  have hCR : ∀ x ∈ Algebra.adjoin vk.integer ((Rc : Set A.K) ∪ (fun f => f / j) '' wallQuotientIdeal A N M a b Rc), i x ∈ Rs := by
    intro x hx
    have hle : Algebra.adjoin vk.integer ((Rc : Set A.K) ∪ (fun f => f / j) '' wallQuotientIdeal A N M a b Rc) ≤ Rs.comap (i.restrictScalars vk.integer) := by
      rw [Algebra.adjoin_le_iff]
      rintro y (hy | ⟨f, hf, rfl⟩)
      · exact hRsN.2 (hdR''x.1 (Subalgebra.mem_map.mpr ⟨y, hRcRx hy, rfl⟩))
      · show i (f / j) ∈ Rs
        rw [map_div₀]; exact hqs f hf
    exact hle hx
  have hRRs : R ≤ Rs.comap (i.restrictScalars vk.integer) := le_comap_of_mem_spec_normalization i (by rw [← hE0]; exact hRs) hCR hRsNorm hdORs hRO
  have hwall : ∀ O' : Subalgebra vk.integer B.K, Rs ≤ O' → span O' Pa = span O' Pb := by
    rcases hωP with hωa | hωb
    · exact span_eq_span_of_dominates_of_div_mem hB hO.1 hdORs hPbf hPbne hωa hω0 hqP heqO
    · intro O' hO'
      exact (span_eq_span_of_dominates_of_div_mem hB hO.1 hdORs hPaf hPane hωb hω0 (fun w hw => hqP w (Set.union_comm _ _ ▸ hw))
        heqO.symm O' hO').symm
  refine ⟨Rs, hRsN.1, hdORs, ?_, R'', hR''X, hdRsR, Rc, hRc, hdRc, Rx, hRxX, hRxs, hdR''x⟩
  intro O' hO'v hle
  have h1 : R ≤ O'.comap (i.restrictScalars vk.integer) := fun x hx => hle (hRRs hx)
  refine ⟨hO'v, h1, hle (hRsN.2 hμR''), ?_⟩
  rw [(conv O' h1).1, (conv O' h1).2]
  exact hwall O' hle

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallValuationRings
