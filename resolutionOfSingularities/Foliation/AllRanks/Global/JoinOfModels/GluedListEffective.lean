import Foliation.AllRanks.Global.JoinOfModels.GluingBlowupDomination
import Foliation.Curves.GlobalStep.MiddlePieceOpenInBothSides
import Foliation.Curves.GlobalStep.GluedModelPreGoodNeighbourhood
import Foliation.Curves.GlobalStep.ColonIdeals

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section

section gen
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem cartierQuotient_apply_eq_span_div {W : Model k K} {I d : IdealSheaf k K} {R : Subalgebra k K} {t s : K} (ht : t ≠ 0) (hs : s ≠ 0)
    (hI : pullback W I R = spanIn R {t}) (hd : pullback W d R = spanIn R {s}) : cartierQuotient W I d R = spanIn R {t / s} := by
  have h1 : {x | ∃ f g : K, f ≠ 0 ∧ g ≠ 0 ∧ pullback W I R = spanIn R {f} ∧ pullback W d R = spanIn R {g} ∧ x = f / g} ⊆
      spanIn R {t / s} := by
    rintro x ⟨f, g, hf0, hg0, hf, hg, rfl⟩
    have hft : f ∈ spanIn R {t} := by rw [← hI, hf]; exact Seeing.mem_spanIn_singleton_self R f
    have hsg : s ∈ spanIn R {g} := by rw [← hg, hd]; exact Seeing.mem_spanIn_singleton_self R s
    obtain ⟨a, ha, hfa⟩ := GluingBlowupData.mem_spanIn_singleton.1 hft
    obtain ⟨c, hc, hsc⟩ := GluingBlowupData.mem_spanIn_singleton.1 hsg
    refine GluingBlowupData.mem_spanIn_singleton.2 ⟨a * c, R.mul_mem ha hc, ?_⟩
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_mul] at hsc; exact hs hsc
    rw [hfa, hsc]
    field_simp
  have h2 : ({t / s} : Set K) ⊆ spanIn R {x | ∃ f g : K, f ≠ 0 ∧ g ≠ 0 ∧ pullback W I R = spanIn R {f} ∧
      pullback W d R = spanIn R {g} ∧ x = f / g} :=
    Set.singleton_subset_iff.2 (Submodule.subset_span ⟨t, s, ht, hs, hI, hd, rfl⟩)
  show ((Submodule.span R _ : Submodule R K) : Set K) = ((Submodule.span R {t / s} : Submodule R K) : Set K)
  congr 1
  exact le_antisymm (Submodule.span_le.2 h1) (Submodule.span_le.2 h2)

theorem cartierQuotient_isCoherentIdeal_principal_of_le {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {V : Model k K}
    (hV : IsNormalVariety V) (hVW : LiesOver V W) {I d : IdealSheaf k K} (hI : IsFrameSupportedIdeal W β I) (hd : IsFrameSupportedIdeal W β d)
    (hpI : ∀ R ∈ V, ∃ t, t ≠ 0 ∧ pullback W I R = spanIn R {t}) (hpd : ∀ R ∈ V, ∃ s, s ≠ 0 ∧ pullback W d R = spanIn R {s})
    (hle : ∀ w : AnalyticFrameLocus W β, negLogIdealNorm W d w.pt ≤ negLogIdealNorm W I w.pt) :
    IsCoherentIdeal V (cartierQuotient W I d) ∧ IsCosupportedIn V (cartierQuotient W I d) (pullback W β) ∧
      ∀ R ∈ V, IsPrincipalAt (cartierQuotient W I d) R ∧ cartierQuotient W I d R ⊆ (R : Set K) := by
  have hVo : IsOpenSubspace V V := Seeing.isOpenIn_self hV
  have hI1 := (ChartProperties.idealSheafAxioms k).pull_idl hW hVo hVW hI.1
  have hI2 := (ChartProperties.idealSheafAxioms k).pull_idl hW hVo hVW hd.1
  have loc : ∀ R ∈ V, ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧ pullback W I R = spanIn R {t} ∧ pullback W d R = spanIn R {s} ∧
      t / s ∈ R ∧ s ∈ R ∧ cartierQuotient W I d R = spanIn R {t / s} := by
    intro R hR
    obtain ⟨t, ht, hIt⟩ := hpI R hR
    obtain ⟨s, hs, hds⟩ := hpd R hR
    obtain ⟨R₀, hR₀, hdm⟩ := hVW R hR
    have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hV hR
    have hsub := pull_subset_of_negLogIdealNorm_le hW hβ hV hVW hI hd hR hds (fun w _ => hle w)
    have htI : t ∈ pullback W I R := by rw [hIt]; exact Seeing.mem_spanIn_singleton_self R t
    have hts : t ∈ spanIn R {s} := by have := hsub htI; rwa [hds] at this
    have hsR : s ∈ R := pull_subset_of_dominates' hW hd.1 hR₀ hRl hdm (by rw [hds]; exact Seeing.mem_spanIn_singleton_self R s)
    exact ⟨t, s, ht, hs, hIt, hds, div_mem_of_mem_spanIn_singleton hts, hsR, cartierQuotient_apply_eq_span_div ht hs hIt hds⟩
  have hcolon : IsCoherentIdeal V (GluingBlowupData.colonIdeal (pullback W I) (pullback W d)) := by
    refine GluingBlowupData.isCoherentIdeal_colonIdeal hV hI1.1 hI2.1 fun R hR => ?_
    obtain ⟨t, s, ht, hs, h1, h2, hts, -, -⟩ := loc R hR
    exact ⟨t, s, ht, hs, h1, h2, hts⟩
  have hceq : ∀ R ∈ V, cartierQuotient W I d R = GluingBlowupData.colonIdeal (pullback W I) (pullback W d) R := by
    intro R hR
    obtain ⟨t, s, ht, hs, h1, h2, -, -, hq⟩ := loc R hR
    rw [hq, GluingBlowupData.colonIdeal_eq_spanIn_div hs h1 h2]
  refine ⟨fun A hA hAV => ?_, fun R hR f hf => ?_, fun R hR => ?_⟩
  · obtain ⟨S, hSf, hSA, hne, hS⟩ := hcolon A hA hAV
    exact ⟨S, hSf, hSA, hne, fun R hR => (hceq R (hAV hR)).trans (hS R hR)⟩
  · obtain ⟨t, s, ht, hs, h1, h2, hts, hsR, hq⟩ := loc R hR
    obtain ⟨hfR, n, hn⟩ := hI1.2.1 β hI.2 R hR hf
    rw [h1, Seeing.spanIn_spanIn_of_le le_rfl, GluingBlowupData.mem_spanIn_singleton] at hn
    obtain ⟨r, hr, hre⟩ := hn
    refine ⟨hfR, n, ?_⟩
    rw [hq, Seeing.spanIn_spanIn_of_le le_rfl, GluingBlowupData.mem_spanIn_singleton]
    refine ⟨r * s, R.mul_mem hr hsR, ?_⟩
    rw [hre]
    field_simp
  · obtain ⟨t, s, ht, hs, h1, h2, hts, hsR, hq⟩ := loc R hR
    refine ⟨⟨t / s, hq⟩, ?_⟩
    rw [hq]
    exact Seeing.spanIn_subset_of_subset (Set.singleton_subset_iff.2 hts)

theorem negLogIdealNorm_le_negLogIdealNorm_pow_mul_add_of_nonneg_gap {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {X d n : IdealSheaf k K}
    (hX : IsFrameSupportedIdeal W β X) (hd : IsFrameSupportedIdeal W β d) (hn : IsFrameSupportedIdeal W β n) (N C : ℕ) (w : AnalyticFrameLocus W β) (m : ℝ)
    (e1 : negLogIdealNorm W n w.pt - negLogIdealNorm W d w.pt = ((N * C : ℕ) : ℝ) * m) (hm : 0 ≤ m) :
    negLogIdealNorm W d w.pt ≤ negLogIdealNorm W (addIdeal (mulIdeal (powIdeal X N) d) n) w.pt := by
  rw [FrameOfVariety.negLogIdealNorm_addIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hX _) hd) hn, FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hX _) hd,
    FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hX]
  have h0 := negLogIdealNorm_nonneg_of_isFrameSupportedIdeal hW hβ hX w
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hC : (0 : ℝ) ≤ ((N * C : ℕ) : ℝ) := Nat.cast_nonneg _
  refine le_min ?_ ?_
  · nlinarith
  · nlinarith

theorem foldr_lcm_pos : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → 0 < l.foldr Nat.lcm 1
  | [], _ => Nat.one_pos
  | a :: l, h => by
    simp only [List.foldr_cons]
    exact Nat.lcm_pos (h a (List.mem_cons_self ..)) (foldr_lcm_pos l (fun x hx => h x (List.mem_cons_of_mem _ hx)))

end gen

section main
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem gluedList_isEffectiveOn_gluedModel {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) : (G.gluedList ch).IsEffectiveOn W β (G.gluedModel ch) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hna, hda, hnb, hdb, hJst, hpr, hval⟩ := (admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch
  have hJa : IsFrameSupportedIdeal W β G.blowupIdealA := hG.1
  have hJb : IsFrameSupportedIdeal W β G.blowupIdealB := hG.2.1
  have hLa := hG.2.2.2.2.1
  have hLb := hG.2.2.2.2.2.1
  obtain ⟨hdd1, hA, hB, hC2, hbd, hNgl, hdM, hdP⟩ := hch
  have hvst := (ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1
  have hfac := fun R (hR : R ∈ G.gluedModel ch) => principal_pull_factor_gluingIdeal_of_mem_gluedModel hW G ch hJst hR
  have mem := mem_factors_gluingIdeal_iff G ch
  have hma : ∀ w : AnalyticFrameLocus W β, 0 ≤ max 0 ((G.windowStart : ℝ) + 4 / 5 - G.ψ w) := fun w => le_max_left _ _
  have hmb : ∀ w : AnalyticFrameLocus W β, 0 ≤ max 0 (G.ψ w - ((G.windowStart : ℝ) + 1 / 5)) := fun w => le_max_left _ _
  have qa : ∀ X : IdealSheaf k K, IsFrameSupportedIdeal W β X → addIdeal (mulIdeal (powIdeal X ch.gluingExponent) (G.denominatorA ch)) (G.numeratorA ch) ∈
      [G.mixedIdealA ch, G.mixedIdealB ch, G.numeratorA ch, G.denominatorA ch, G.numeratorB ch, G.denominatorB ch] ++ List.ofFn (G.mixedMemberIdealA ch) ++ List.ofFn (G.mixedMemberIdealB ch) →
      IsCoherentIdeal (G.gluedModel ch) (cartierQuotient W (addIdeal (mulIdeal (powIdeal X ch.gluingExponent) (G.denominatorA ch)) (G.numeratorA ch)) (G.denominatorA ch)) ∧
      IsCosupportedIn (G.gluedModel ch) (cartierQuotient W (addIdeal (mulIdeal (powIdeal X ch.gluingExponent) (G.denominatorA ch)) (G.numeratorA ch)) (G.denominatorA ch)) (pullback W β) ∧
      ∀ R ∈ G.gluedModel ch, IsPrincipalAt (cartierQuotient W (addIdeal (mulIdeal (powIdeal X ch.gluingExponent) (G.denominatorA ch)) (G.numeratorA ch)) (G.denominatorA ch)) R ∧
        cartierQuotient W (addIdeal (mulIdeal (powIdeal X ch.gluingExponent) (G.denominatorA ch)) (G.numeratorA ch)) (G.denominatorA ch) R ⊆ (R : Set K) := by
    intro X hX hmem
    exact cartierQuotient_isCoherentIdeal_principal_of_le hW hβ hvst.1 hvst.2.1.1 (FrameOfVariety.isFrameSupportedIdeal_addIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hX _) hda) hna) hda
      (fun R hR => hfac R hR _ hmem) (fun R hR => hfac R hR _ ((mem _).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (fun w => negLogIdealNorm_le_negLogIdealNorm_pow_mul_add_of_nonneg_gap hW hβ hX hda hna ch.gluingExponent ch.valuationBound w _ (hval w).1 (hma w))
  have qb : ∀ X : IdealSheaf k K, IsFrameSupportedIdeal W β X → addIdeal (mulIdeal (powIdeal X ch.gluingExponent) (G.denominatorB ch)) (G.numeratorB ch) ∈
      [G.mixedIdealA ch, G.mixedIdealB ch, G.numeratorA ch, G.denominatorA ch, G.numeratorB ch, G.denominatorB ch] ++ List.ofFn (G.mixedMemberIdealA ch) ++ List.ofFn (G.mixedMemberIdealB ch) →
      IsCoherentIdeal (G.gluedModel ch) (cartierQuotient W (addIdeal (mulIdeal (powIdeal X ch.gluingExponent) (G.denominatorB ch)) (G.numeratorB ch)) (G.denominatorB ch)) ∧
      IsCosupportedIn (G.gluedModel ch) (cartierQuotient W (addIdeal (mulIdeal (powIdeal X ch.gluingExponent) (G.denominatorB ch)) (G.numeratorB ch)) (G.denominatorB ch)) (pullback W β) ∧
      ∀ R ∈ G.gluedModel ch, IsPrincipalAt (cartierQuotient W (addIdeal (mulIdeal (powIdeal X ch.gluingExponent) (G.denominatorB ch)) (G.numeratorB ch)) (G.denominatorB ch)) R ∧
        cartierQuotient W (addIdeal (mulIdeal (powIdeal X ch.gluingExponent) (G.denominatorB ch)) (G.numeratorB ch)) (G.denominatorB ch) R ⊆ (R : Set K) := by
    intro X hX hmem
    exact cartierQuotient_isCoherentIdeal_principal_of_le hW hβ hvst.1 hvst.2.1.1 (FrameOfVariety.isFrameSupportedIdeal_addIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hX _) hdb) hnb) hdb
      (fun R hR => hfac R hR _ hmem)
      (fun R hR => hfac R hR _ ((mem _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      (fun w => negLogIdealNorm_le_negLogIdealNorm_pow_mul_add_of_nonneg_gap hW hβ hX hdb hnb ch.gluingExponent ch.valuationBound w _ (hval w).2 (hmb w))
  have hEo : 0 < G.ordersLcm := by
    refine foldr_lcm_pos _ (fun x hx => ?_)
    simp only [List.mem_append, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (hLa i).2.2.2
    · exact (hLb i).2.2.2
  unfold EffectiveDivisorList.IsEffectiveOn
  intro i
  change Fin (G.listA.length + G.listB.length + 2) at i
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left i =>
      simp only [ListedPiecesGluingData.gluedList, Fin.append_left]
      obtain ⟨q1, q2, q3⟩ := qa (G.closureIdealA ch i) (hA i).1
        ((mem _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))))))
      exact ⟨q1, q2, q3, Nat.mul_pos hNgl (hLa i).2.2.2⟩
    | right i =>
      simp only [ListedPiecesGluingData.gluedList, Fin.append_left, Fin.append_right]
      obtain ⟨q1, q2, q3⟩ := qb (G.closureIdealB ch i) (hB i).1
        ((mem _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))))))))
      exact ⟨q1, q2, q3, Nat.mul_pos hNgl (hLb i).2.2.2⟩
  | right m =>
    simp only [ListedPiecesGluingData.gluedList, Fin.append_right]
    rcases m with ⟨_ | _ | m, hm⟩
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      obtain ⟨q1, q2, q3⟩ := qa G.blowupIdealA hJa ((mem _).2 (Or.inl rfl))
      exact ⟨q1, q2, q3, Nat.mul_pos hNgl hEo⟩
    · obtain ⟨q1, q2, q3⟩ := qb G.blowupIdealB hJb ((mem _).2 (Or.inr (Or.inl rfl)))
      exact ⟨q1, q2, q3, Nat.mul_pos hNgl hEo⟩
    · omega

end main

end

end Foliation.AllRanks.Global.JoinOfModels
