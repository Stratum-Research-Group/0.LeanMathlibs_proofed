import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PullbackIdealSpans
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_normalizedBlowup_point_of_mem_wallValuationRings (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K}
    (hc : IsCubeOneVariable A B i μ N) (hM : 0 < M) (ha : A.IsStable a) (hb : A.IsStable b) (hs : A.IsStable (quotientCenterIdeal A N M a b))
    (hJ : IsCoherentIdeal B.space (mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b)))
    {R : Subalgebra k A.K} (hR : R ∈ quotientOpen A N M a b) {O : Subalgebra k B.K}
    (hO : O ∈ DescentIdeals.wallValuationRings A B i μ M a b R) :
    ∃ Rs ∈ normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b)), Dominates O Rs ∧
      (∀ O', IsValuationSubalgebra O' → Rs ≤ O' → O' ∈ DescentIdeals.wallValuationRings A B i μ M a b R) ∧
      ∃ R'' ∈ B.space, Dominates Rs R'' ∧ ∃ Rc ∈ A.space, Dominates R Rc ∧
        ∃ Rx ∈ A.space, Rx ∈ spec Rc ∧ Dominates R'' (Rx.map i) := by
  classical
  have hXv : IsNormalSeparatedVariety A.space := A.F.var
  have hXB : IsNormalSeparatedVariety B.space := B.F.var
  obtain ⟨Rc, hRc, j, hj, hj0, E0, hE0, hRs, hdRc⟩ := hR.1
  have hRloc : IsLocalSubalgebra R := (hB.spec_iff.mp hRs).1
  have hRO : R ≤ O.comap i := hO.2.1
  obtain ⟨t, ht⟩ := A.pp Rc hRc
  obtain ⟨R'', hR''X, hdOR'', -, hμR'', Rx, hRxX, hRxs, hdR''x, -⟩ :=
    exists_center_of_mem_wallValuationRings hB hV hI hc hM hb hR hRc hRloc hdRc ht hO
  have hRcRx : Rc ≤ Rx := ((hV.gen hXv hRc).mp hRxs).2
  have hOloc : IsLocalSubalgebra O := (hB.val hO.1).1
  have hO'l : IsLocalSubalgebra (O.comap i) := isLocalSubalgebra_comap i hOloc
  have hRcO : Rc ≤ O.comap i := hdRc.1.trans hRO
  have haI : IsCoherentIdeal A.space a := ha.1.1
  have hbI : IsCoherentIdeal A.space b := hb.1.1
  have hsI : IsCoherentIdeal A.space (quotientCenterIdeal A N M a b) := hs.1.1
  obtain ⟨-, -, Ta, hTaf, ⟨fa, hfaT, hfa0⟩, haT⟩ := hI.at_pt (isOpenIn_self hV hXv) haI hRc
  obtain ⟨-, -, Tb, hTbf, ⟨fb, hfbT, -⟩, hbT⟩ := hI.at_pt (isOpenIn_self hV hXv) hbI hRc
  let Pa : Set B.K := i '' Ta
  let Pb : Set B.K := (fun y => μ ^ M * i y) '' Tb
  have hPaf : Pa.Finite := hTaf.image _
  have hPbf : Pb.Finite := hTbf.image _
  have hPane : Pa.Nonempty := ⟨i fa, fa, hfaT, rfl⟩
  have hPbne : Pb.Nonempty := ⟨μ ^ M * i fb, fb, hfbT, rfl⟩
  obtain ⟨ω, hωP, hωg⟩ := (hB.val hO.1).2.2 (Pa ∪ Pb) (hPaf.union hPbf) (hPane.mono Set.subset_union_left)
  have hω0 : ω ≠ 0 := by
    intro h
    have h1 : i fa ∈ spanIn O {ω} := by rw [← hωg]; exact mem_spanIn_of_mem (Or.inl ⟨fa, hfaT, rfl⟩)
    rw [h, mem_spanIn_singleton] at h1
    obtain ⟨r, -, hr⟩ := h1
    rw [mul_zero] at hr
    exact hfa0 ((map_eq_zero_iff i i.toRingHom.injective).mp hr)
  have hij0 : i j ≠ 0 := (map_ne_zero i).mpr hj0
  have conv : ∀ O' : Subalgebra k B.K, R ≤ O'.comap i →
      spanIn O' (i '' pullback A.space a R) = spanIn O' Pa ∧
      spanIn O' ((fun y => μ ^ M * i y) '' pullback A.space b R) = spanIn O' Pb := by
    intro O' h
    have h2 : Rc ≤ O'.comap i := hdRc.1.trans h
    constructor
    · rw [hI.pull_at hXv hRc hRloc hdRc, spanIn_image_spanIn i h, haT, spanIn_image_spanIn i h2]
    · rw [hI.pull_at hXv hRc hRloc hdRc, spanIn_image_spanIn_mul_left i _ h, hbT, spanIn_image_spanIn_mul_left i _ h2]
  have heqO : spanIn O Pa = spanIn O Pb := by
    rw [← (conv O hRO).1, ← (conv O hRO).2]; exact hO.2.2.2
  have hsQimg : ∀ f ∈ quotientCenterIdeal A N M a b Rc, i f ∈ pullbackIdeal i A.space (quotientCenterIdeal A N M a b) R'' := fun f hf =>
    apply_mem_pullbackIdeal hI i hsI hRc hRxX hRcRx hdR''x hf
  have hPw : ∀ w ∈ Pa ∪ Pb, w ∈ wallIdeal i A.space μ M a b R'' := by
    rintro w (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
    · have hfa : f ∈ a Rc := by rw [haT]; exact mem_spanIn_of_mem hf
      exact mem_spanIn_of_mem (Or.inr (apply_mem_pullbackIdeal hI i haI hRc hRxX hRcRx hdR''x hfa))
    · have hfb : f ∈ b Rc := by rw [hbT]; exact mem_spanIn_of_mem hf
      refine mem_spanIn_of_mem (Or.inl (mem_spanIn_of_mem ⟨μ ^ M, ?_, i f,
        apply_mem_pullbackIdeal hI i hbI hRc hRxX hRcRx hdR''x hfb, rfl⟩))
      exact mem_spanIn_of_mem (Set.mem_singleton _)
  have hprod : ∀ x ∈ pullbackIdeal i A.space (quotientCenterIdeal A N M a b) R'', ∀ y ∈ wallIdeal i A.space μ M a b R'',
      x * y ∈ mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b) R'' :=
    fun x hx y hy => mem_spanIn_of_mem ⟨x, hx, y, hy, rfl⟩
  have hjR : i j ∈ pullbackIdeal i A.space (quotientCenterIdeal A N M a b) R'' := hsQimg j hj
  have hsJ : i j * ω ∈ mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b) R'' :=
    hprod _ hjR _ (hPw ω hωP)
  have hs0 : i j * ω ≠ 0 := mul_ne_zero hij0 hω0
  have hsq : i '' quotientCenterIdeal A N M a b Rc ⊆ spanIn O {i j} := by
    rintro _ ⟨f, hf, rfl⟩
    have hfj : f / j ∈ R := le_of_mem_spec hRs (by
      rw [hE0]; exact le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
    exact mem_spanIn_singleton.mpr ⟨i (f / j), hRO hfj, by rw [← map_mul, div_mul_cancel₀ f hj0]⟩
  have hb1 : pullbackIdeal i A.space (quotientCenterIdeal A N M a b) R'' ⊆ spanIn O {i j} := fun x hx =>
    spanIn_subset_of_subset_spanIn hsq (pullbackIdeal_subset_spanIn_image hB hV hI i hsI hRc hdOR'' hO'l hRcO hx)
  have hPO : spanIn O (Pa ∪ Pb) ⊆ spanIn O {ω} := by rw [hωg]
  have ha1 : pullbackIdeal i A.space a R'' ⊆ spanIn O {ω} := by
    intro x hx
    have h1 := pullbackIdeal_subset_spanIn_image hB hV hI i haI hRc hdOR'' hO'l hRcO hx
    rw [haT, spanIn_image_spanIn i hRcO] at h1
    exact hPO (spanIn_mono Set.subset_union_left h1)
  have hb2 : ∀ y ∈ pullbackIdeal i A.space b R'', μ ^ M * y ∈ spanIn O {ω} := by
    intro y hy
    have h1 := mul_mem_spanIn_image_mul (μ ^ M) (pullbackIdeal_subset_spanIn_image hB hV hI i hbI hRc hdOR'' hO'l hRcO hy)
    rw [Set.image_image, hbT, spanIn_image_spanIn_mul_left i _ hRcO] at h1
    exact hPO (spanIn_mono Set.subset_union_right h1)
  have hw1 : wallIdeal i A.space μ M a b R'' ⊆ spanIn O {ω} := by
    apply spanIn_subset_of_le hdOR''.1
    rintro x (hx | hx)
    · apply spanIn_subset_of_le hdOR''.1 _ hx
      rintro _ ⟨c, hc', y, hy, rfl⟩
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp hc'
      rw [mul_assoc]
      exact mul_mem_spanIn (hdOR''.1 hr) (hb2 y hy)
    · exact ha1 hx
  have hJO : mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b) R'' ⊆ spanIn O {i j * ω} := by
    apply spanIn_subset_of_le hdOR''.1
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨r1, hr1, rfl⟩ := mem_spanIn_singleton.mp (hb1 hx)
    obtain ⟨r2, hr2, rfl⟩ := mem_spanIn_singleton.mp (hw1 hy)
    exact mem_spanIn_singleton.mpr ⟨r1 * r2, O.mul_mem hr1 hr2, by ring⟩
  have hE : normalizedBlowupChart R'' (mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b) R'') (i j * ω) ≤ O := by
    apply normalization_le_of_isValuationSubalgebra hB hO.1
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hdOR''.1 hx
    · obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp (hJO hy)
      show r * (i j * ω) / (i j * ω) ∈ O
      rw [mul_div_assoc, div_self hs0, mul_one]; exact hr
  obtain ⟨Rs, ⟨hRsE, hdORs⟩, -⟩ := hB.centre hOloc hE
  have hspan : mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b) R'' =
      spanIn R'' (mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b) R'') := by
    show spanIn R'' _ = spanIn R'' (spanIn R'' _)
    rw [spanIn_spanIn_eq le_rfl]
  have hRsN := (hN.at_pt hXB hJ hR''X hspan).mpr ⟨_, hsJ, hs0, hRsE⟩
  have hq : ∀ x ∈ mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b) R'', x / (i j * ω) ∈ Rs :=
    fun x hx => le_of_mem_spec hRsE (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
  have hqP : ∀ w ∈ Pa ∪ Pb, w / ω ∈ Rs := by
    intro w hw
    have := hq _ (hprod _ hjR _ (hPw w hw))
    rwa [mul_div_mul_left _ _ hij0] at this
  have hqs : ∀ f ∈ quotientCenterIdeal A N M a b Rc, i f / i j ∈ Rs := by
    intro f hf
    have := hq _ (hprod _ (hsQimg f hf) _ (hPw ω hωP))
    rwa [mul_div_mul_right _ _ hω0] at this
  have hdRsR : Dominates Rs R'' := dominates_of_dominates_of_le hdORs hdOR'' hRsN.2
  have hRsNorm : IsNormal Rs := by
    obtain ⟨Ach, hAch, hRsAch, -⟩ := hV.pt (hN.var hXB hJ).1 hRsN.1
    exact (hB.pt ⟨Ach, hAch, hRsAch⟩).2.1
  have hCR : ∀ x ∈ Algebra.adjoin k ((Rc : Set A.K) ∪ (fun f => f / j) '' quotientCenterIdeal A N M a b Rc), i x ∈ Rs := by
    intro x hx
    have hle : Algebra.adjoin k ((Rc : Set A.K) ∪ (fun f => f / j) '' quotientCenterIdeal A N M a b Rc) ≤ Rs.comap i := by
      rw [Algebra.adjoin_le_iff]
      rintro y (hy | ⟨f, hf, rfl⟩)
      · exact hRsN.2 (hdR''x.1 (Subalgebra.mem_map.mpr ⟨y, hRcRx hy, rfl⟩))
      · show i (f / j) ∈ Rs
        rw [map_div₀]; exact hqs f hf
    exact hle hx
  have hRRs : R ≤ Rs.comap i := le_comap_of_mem_spec_normalization i (by rw [← hE0]; exact hRs) hCR hRsNorm hdORs hRO
  have hwall : ∀ O' : Subalgebra k B.K, Rs ≤ O' → spanIn O' Pa = spanIn O' Pb := by
    rcases hωP with hωa | hωb
    · exact spanIn_eq_spanIn_of_le hB hO.1 hdORs hPbf hPbne hωa hω0 hqP heqO
    · intro O' hO'
      exact (spanIn_eq_spanIn_of_le hB hO.1 hdORs hPaf hPane hωb hω0 (fun w hw => hqP w (Set.union_comm _ _ ▸ hw))
        heqO.symm O' hO').symm
  refine ⟨Rs, hRsN.1, hdORs, ?_, R'', hR''X, hdRsR, Rc, hRc, hdRc, Rx, hRxX, hRxs, hdR''x⟩
  intro O' hO'v hle
  have h1 : R ≤ O'.comap i := fun x hx => hle (hRRs hx)
  refine ⟨hO'v, h1, hle (hRsN.2 hμR''), ?_⟩
  rw [(conv O' h1).1, (conv O' h1).2]
  exact hwall O' hle

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure
