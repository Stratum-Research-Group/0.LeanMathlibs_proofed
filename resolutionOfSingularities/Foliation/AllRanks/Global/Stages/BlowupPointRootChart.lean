import Mathlib
import Foliation.AllRanks.Global.Stages.ValuationCentre

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution Stages

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
theorem blowupPointUnderRootChart : BlowupPointUnderRootChart.{u} := by
  intro k E _ _ _ hk hE K hKE Yi c N' e hN' he hYi ι B j Fs s hKB hfin hcov hz hjI hFsj hjspan hFs0 hs hLIC R1 hR1
  classical
  obtain ⟨R, hRY, f, hfc, hf0, A, hAeq, hR1A, hdom⟩ := hR1
  obtain ⟨hRloc, hRic, hRfr⟩ := hYi R hRY
  obtain ⟨p, hp, hR1eq⟩ := hR1A
  subst hR1eq
  set R1 := Desingularization.LogRegularModels.localizationAt A p with hR1

  have hpR1 : ∀ x : A, (x : K) ∈ R1 := fun x => Algebra.subset_adjoin (Or.inl x.2)
  let I1 : Ideal R1.toSubring := Ideal.span (Set.range fun x : p => (⟨((x : A) : K), hpR1 x⟩ : R1.toSubring))
  have hI1frac : ∀ z ∈ I1, ∃ a t : A, a ∈ p ∧ t ∉ p ∧ (z : K) = (a : K) / (t : K) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, ha⟩, rfl⟩ := hx
      exact ⟨a, 1, ha, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
    | zero => exact ⟨0, 1, p.zero_mem, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, t, ha, ht, hx⟩ := hx
      obtain ⟨a', t', ha', ht', hy⟩ := hy
      have ht0 : (t : K) ≠ 0 := fun h => ht (by rw [show t = 0 from Subtype.ext h]; exact p.zero_mem)
      have ht0' : (t' : K) ≠ 0 := fun h => ht' (by rw [show t' = 0 from Subtype.ext h]; exact p.zero_mem)
      refine ⟨a * t' + a' * t, t * t', p.add_mem (p.mul_mem_right _ ha) (p.mul_mem_right _ ha'),
        fun h => (hp.mem_or_mem h).elim ht ht', ?_⟩
      show (x : K) + (y : K) = _
      rw [hx, hy]; push_cast; field_simp
    | smul r x _ hx =>
      obtain ⟨a, t, ha, ht, hx⟩ := hx
      obtain ⟨b, u, hu, hr⟩ := exists_eq_div_of_mem_locE A p hp (r.2 : (r : K) ∈ R1)
      have ht0 : (t : K) ≠ 0 := fun h => ht (by rw [show t = 0 from Subtype.ext h]; exact p.zero_mem)
      have hu0 : (u : K) ≠ 0 := fun h => hu (by rw [show u = 0 from Subtype.ext h]; exact p.zero_mem)
      refine ⟨b * a, u * t, p.mul_mem_left _ ha, fun h => (hp.mem_or_mem h).elim hu ht, ?_⟩
      show (r : K) * (x : K) = _
      rw [hr, hx]; push_cast; field_simp
  have hI1 : I1 ≠ ⊤ := by
    intro h
    obtain ⟨a, t, ha, ht, h1⟩ := hI1frac 1 (h ▸ Submodule.mem_top)
    have ht0 : (t : K) ≠ 0 := fun h => ht (by rw [show t = 0 from Subtype.ext h]; exact p.zero_mem)
    apply ht
    have : (t : K) = (a : K) := by field_simp at h1; simpa using h1
    rw [show t = a from Subtype.ext this]; exact ha
  obtain ⟨V, hR1V, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I1 hI1
  have hNonU : ∀ y ∈ nonUnits R1, y ∈ V.nonunits := by
    rintro y ⟨hyR, hyU⟩
    obtain ⟨a, t, ht, rfl⟩ := exists_eq_div_of_mem_locE A p hp hyR
    have ht0 : (t : K) ≠ 0 := fun h => ht (by rw [show t = 0 from Subtype.ext h]; exact p.zero_mem)
    have ha : a ∈ p := by
      by_contra ha
      apply hyU
      have ha0 : (a : K) ≠ 0 := fun h => ha (by rw [show a = 0 from Subtype.ext h]; exact p.zero_mem)
      refine ⟨hyR, div_ne_zero ha0 ht0, ?_⟩
      rw [inv_div, div_eq_mul_inv]
      exact R1.mul_mem (hpR1 t) (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩))
    have hmem : (⟨(a : K) / (t : K), hyR⟩ : R1.toSubring) ∈ I1 := by
      have e : (⟨(a : K) / (t : K), hyR⟩ : R1.toSubring) =
          (⟨(t : K)⁻¹, Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)⟩ : R1.toSubring) * ⟨(a : K), hpR1 a⟩ :=
        Subtype.ext (by show (a : K) / t = (t : K)⁻¹ * a; rw [div_eq_mul_inv, mul_comm])
      rw [e]
      exact I1.mul_mem_left _ (Ideal.subset_span ⟨⟨a, ha⟩, rfl⟩)
    exact hIV ⟨_, hmem, rfl⟩

  have hRR1 : ∀ x ∈ R, x ∈ R1 := fun x hx => hdom.1 hx
  have hVR : ∀ x ∈ R, x ∈ V := fun x hx => hR1V (hRR1 x hx)
  have hVm : ∀ x : R, x ∈ IsLocalRing.maximalIdeal R → (x : K) ∈ V.nonunits := by
    intro x hx
    apply hNonU
    apply hdom.2
    refine ⟨x.2, fun hU => ?_⟩
    obtain ⟨_, hx0, hxi⟩ := hU
    apply (IsLocalRing.mem_maximalIdeal _).1 hx
    exact ⟨⟨x, ⟨(x : K)⁻¹, hxi⟩, Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩

  obtain ⟨a, Q, hQ, hlies⟩ := hcov R hRY
  obtain ⟨M, hM, hloc⟩ := hz a Q hQ R hRY hlies
  haveI := hRloc
  have hfinL : FiniteDimensional K (IntermediateField.adjoin K
      ((IntermediateField.adjoin k (B a : Set E) : IntermediateField k E) : Set E)) := by
    have e : IntermediateField.adjoin K ((IntermediateField.adjoin k (B a : Set E) : IntermediateField k E) : Set E) =
        IntermediateField.adjoin K (B a : Set E) := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        intro x hx
        have h1 : IntermediateField.adjoin k (B a : Set E) ≤ (IntermediateField.adjoin K (B a : Set E)).restrictScalars k :=
          IntermediateField.adjoin_le_iff.2 (fun b hb => IntermediateField.subset_adjoin K _ hb)
        exact h1 hx
      · exact IntermediateField.adjoin.mono K _ _ (IntermediateField.subset_adjoin k _)
    rw [e]; exact hfin a
  haveI : Fact True := ⟨trivial⟩
  obtain ⟨W, hW1, hW2, hW3⟩ := valuationExtendsToIntegralClosure_holds hk hE K hKE R hRic hRfr (IntermediateField.adjoin k (B a : Set E))
    (hKB a) hfinL M hM V hVR hVm
  have hdB := dominates_of_locE_eq (B a) _ Q M hloc W (fun s => hW2 s s.2) (fun s => hW3 s)

  obtain ⟨F, hFmem, hF0, hFmax⟩ : ∃ F ∈ Fs a, F ≠ 0 ∧ ∀ G ∈ Fs a, G / F ∈ W := by
    have hSne : ((Fs a).filter (· ≠ 0)).Nonempty := by
      obtain ⟨F, hF, hF0⟩ := hFs0 a; exact ⟨F, Finset.mem_filter.2 ⟨hF, hF0⟩⟩
    obtain ⟨F, hFS, hmax⟩ := Finset.exists_max_image _ W.valuation hSne
    obtain ⟨hF, hF0⟩ := Finset.mem_filter.1 hFS
    refine ⟨F, hF, hF0, fun G hG => ?_⟩
    by_cases hG0 : G = 0
    · rw [hG0, zero_div]; exact W.zero_mem
    · rw [← W.valuation_le_one_iff, map_div₀]
      have h1 := hmax G (Finset.mem_filter.2 ⟨hG, hG0⟩)
      have hv0 : W.valuation F ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hF0
      exact (div_le_one₀ (pos_iff_ne_zero.2 hv0)).2 h1
  have hBaW := hdB.1
  have hjW : ∀ g ∈ j a, g / F ∈ W := by
    intro g hg
    rw [hjspan a] at hg
    have hg' : g ∈ Submodule.span (B a) (Fs a : Set E) := hg
    clear hg
    induction hg' using Submodule.span_induction with
    | mem x hx => exact hFmax x hx
    | zero => rw [zero_div]; exact W.zero_mem
    | add x y _ _ hx hy => rw [add_div]; exact W.add_mem _ _ hx hy
    | smul r x _ hx =>
      show (r : E) * x / F ∈ W
      rw [mul_div_assoc]; exact W.mul_mem _ _ (hBaW r) hx
  have hjB : j a ⊆ B a := by obtain ⟨I, hI⟩ := hjI a; rw [hI]; rintro _ ⟨x, _, rfl⟩; exact x.2
  have hFB : F ∈ B a := hjB (hFsj a hFmem)
  have hkW : ∀ c0 : k, algebraMap k E c0 ∈ W := fun c0 => hBaW ⟨_, (B a).algebraMap_mem c0⟩
  have hT1W : ∀ t : rootChart (B a) (j a) F (s a F), (t : E) ∈ W := by
    intro t
    have hadj : ∀ x ∈ Algebra.adjoin k ((B a : Set E) ∪ (fun g => g / F) '' j a), x ∈ W := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with hy | ⟨g, hg, rfl⟩
        · exact hBaW ⟨y, hy⟩
        · exact hjW g hg
      | algebraMap c0 => exact hkW c0
      | add x y _ _ hx hy => exact W.add_mem _ _ hx hy
      | mul x y _ _ hx hy => exact W.mul_mem _ _ hx hy
    exact mem_valuationSubring_of_isIntegral W (R := Algebra.adjoin k ((B a : Set E) ∪ (fun g => g / F) '' j a)) (fun y => hadj y y.2) t.2.1
  refine ⟨a, F, hFmem, hF0, centre _ W hT1W, inferInstance, ?_⟩
  set T1 := rootChart (B a) (j a) F (s a F) with hT1
  set Q1 := centre T1 W hT1W with hQ1
  set O := locE T1 Q1 with hO
  have hOW : ∀ x ∈ O, x ∈ W := fun x hx => mem_of_mem_locE_centre T1 W hT1W hx
  have hOinv : ∀ x ∈ O, x ∉ W.nonunits → x⁻¹ ∈ O := fun x hx hnu => inv_mem_locE_centre T1 W hT1W hx hnu
  have hOice : IsIntegrallyClosedInFracE O := isIntegrallyClosedInFracE_locE (isIntegrallyClosedInFracE_rootChart (B a) (j a) F (s a F) hjB hFB) Q1 inferInstance
  have hT1O : ∀ t ∈ T1, t ∈ O := fun t ht => subalgebra_le_locE T1 Q1 ht
  have hBaO : ∀ b ∈ B a, b ∈ O := fun b hb => hT1O b (base_le_rootChart _ _ _ _ hb)
  have hlocBaO : locE (B a) Q ≤ O := locE_le_of_inv_mem (fun b => hBaO b b.2) (fun b hb => hOinv _ (hBaO b b.2)
    (fun h => hb ((hdB.2 b).2 h)))
  have hfracO : ∀ x ∈ IntermediateField.adjoin k (B a : Set E), ∀ d ∈ O, d ≠ 0 → x / d ∈ fracE O := by
    intro x hx d hd hd0
    rw [IntermediateField.mem_adjoin_iff_div] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    rw [Algebra.adjoin_eq] at hu hv
    by_cases hv0 : v = 0
    · refine ⟨0, O.zero_mem, 1, O.one_mem, one_ne_zero, ?_⟩; rw [hv0]; simp
    · exact ⟨u, hBaO u hu, v * d, O.mul_mem (hBaO v hv) hd, mul_ne_zero hv0 hd0, by field_simp⟩
  have hjO : ∀ y ∈ j a, y / F ∈ O := fun y hy => hT1O _ (div_mem_rootChart _ _ _ _ hjB hFB hy)
  have hRO : ∀ x ∈ R, ((x : K) : E) ∈ O := fun x hx => hlocBaO (hlies.1 ⟨x, hx, rfl⟩)
  have hFN0 : F ^ N' ≠ 0 := pow_ne_zero _ hF0
  have hFNO : F ^ N' ∈ O := O.pow_mem (hBaO F hFB) N'
  have hgF : ∀ g ∈ c R, ((g : K) : E) / F ^ N' ∈ O := by
    intro g hg
    have hi := Foliation.AllRanks.Global.Stages.ChartLocalization.isIntegral_div_of_mem_integralClosureIdeal hlocBaO hFN0 (Foliation.AllRanks.Global.Stages.ChartLocalization.div_pow_mem_of_mem_span_pow hlocBaO hjO N') ((hLIC a Q hQ R hRY hlies).1 g hg)
    exact hOice _ (hfracO _ (hKB a g) _ hFNO hFN0) hi

  have hKW : ∀ x : K, (x : E) ∈ W ↔ x ∈ V := fun x => by rw [← hW1]; rfl
  have hKnu : ∀ x : K, (x : E) ∈ W.nonunits ↔ x ∈ V.nonunits := fun x => by
    rw [← hW1, mem_nonunits_comap_ringHom]; rfl
  have hAR1 : ∀ x ∈ A, x ∈ R1 := fun x hx => hpR1 ⟨x, hx⟩
  have hC0A : Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' c R) ≤ A := by
    rw [hAeq]; intro x hx
    refine Algebra.subset_adjoin ?_
    show IsIntegral _ x
    have e : x = algebraMap (Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' c R)) K ⟨x, hx⟩ := rfl
    rw [e]; exact isIntegral_algebraMap
  have hcf : ∀ g ∈ c R, g / f ∈ A := fun g hg => hC0A (Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩))
  have hFf : F ^ N' / ((f : K) : E) ∈ W := by
    let Wk' := valuationSubalgebra W hkW
    have hOT : locE (B a) Q ≤ Wk' := fun x hx => hOW x (hlocBaO hx)
    have hf0' : ((f : K) : E) ≠ 0 := by
      intro h; apply hf0; exact (algebraMap K E).injective (by simpa using h)
    have hI : ∀ y ∈ (fun g : K => (g : E)) '' c R, y / ((f : K) : E) ∈ Wk' := by
      rintro _ ⟨g, hg, rfl⟩
      have h1 : g / f ∈ V := hR1V (hAR1 _ (hcf g hg))
      have h2 := (hKW (g / f)).2 h1
      show ((g : K) : E) / ((f : K) : E) ∈ W
      simpa using h2
    have hi := Foliation.AllRanks.Global.Stages.ChartLocalization.isIntegral_div_of_mem_integralClosureIdeal hOT hf0' hI ((hLIC a Q hQ R hRY hlies).2 F (hFsj a hFmem))
    exact mem_valuationSubring_of_isIntegral W (R := Wk') (fun y => y.2) hi
  have hfF : F ^ N' / ((f : K) : E) ∈ O := by
    have h1 := hgF f hfc
    have hnu : ((f : K) : E) / F ^ N' ∉ W.nonunits := by
      intro h
      rw [ValuationSubring.mem_nonunits_iff_or] at h
      rcases h with h0 | hinv
      · apply hf0; apply (algebraMap K E).injective
        rw [div_eq_zero_iff] at h0; simpa [hFN0] using h0
      · exact hinv (by rw [inv_div]; exact hFf)
    have h2 := hOinv _ h1 hnu
    rwa [inv_div] at h2
  have hcfO : ∀ g ∈ c R, ((g / f : K) : E) ∈ O := fun g hg => by
    have e : ((g / f : K) : E) = (((g : K) : E) / F ^ N') * (F ^ N' / ((f : K) : E)) := by
      push_cast; field_simp
    rw [e]; exact O.mul_mem (hgF g hg) hfF
  have hC0O : ∀ x ∈ Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' c R), ((x : K) : E) ∈ O := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨g, hg, rfl⟩
      · exact hRO y hy
      · exact hcfO g hg
    | algebraMap c0 => simpa using O.algebraMap_mem c0
    | add x y _ _ hx hy => simpa using O.add_mem hx hy
    | mul x y _ _ hx hy => simpa using O.mul_mem hx hy
  have hAO : ∀ x ∈ A, ((x : K) : E) ∈ O := by
    intro x hx
    rw [hAeq] at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      have hy' : IsIntegral (Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' c R)) y := hy
      have h1 : IsIntegral ((Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' c R)).map K.val) ((y : K) : E) :=
        IsIntegral.map_of_comp_eq (K.val.subalgebraMap _).toRingHom K.val.toRingHom (RingHom.ext fun _ => rfl) hy'
      have h2 : (Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' c R)).map K.val ≤ O := by
        rintro _ ⟨z, hz, rfl⟩; exact hC0O z hz
      have h3 := hfracO _ (hKB a y) 1 O.one_mem one_ne_zero
      rw [div_one] at h3
      exact hOice _ h3 (isIntegral_mono_subalgebra h2 h1)
    | algebraMap c0 => simpa using O.algebraMap_mem c0
    | add x y _ _ hx hy => simpa using O.add_mem hx hy
    | mul x y _ _ hx hy => simpa using O.mul_mem hx hy
  have hR1O : ∀ y ∈ R1, ((y : K) : E) ∈ O := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with hz | ⟨b, hb, rfl⟩
      · exact hAO z hz
      · have hbO := hAO b b.2
        have hbinvR1 : (b : K)⁻¹ ∈ R1 := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
        have hbW : (((b : K)⁻¹ : K) : E) ∈ W := (hKW _).2 (hR1V hbinvR1)
        have hb0 : ((b : K) : E) ≠ 0 := by
          intro h; apply hb
          rw [show b = 0 from Subtype.ext (by simpa using h)]; exact p.zero_mem
        have hnu : ((b : K) : E) ∉ W.nonunits := by
          intro h
          rw [ValuationSubring.mem_nonunits_iff_or] at h
          rcases h with h | h
          · exact hb0 h
          · exact h (by simpa using hbW)
        simpa using hOinv _ hbO hnu
    | algebraMap c0 => simpa using O.algebraMap_mem c0
    | add x y _ _ hx hy => simpa using O.add_mem hx hy
    | mul x y _ _ hx hy => simpa using O.mul_mem hx hy
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact hR1O y hy
  · rintro x ⟨hx, hnotU⟩
    obtain ⟨y, hy, rfl⟩ := hx
    have hyNU : y ∈ nonUnits R1 := by
      refine ⟨hy, fun hU => hnotU ⟨⟨y, hy, rfl⟩, ?_, ⟨y⁻¹, hU.2.2, ?_⟩⟩⟩
      · simpa using hU.2.1
      · simp
    have h1 := (hKnu y).2 (hNonU y hyNU)
    refine ⟨hR1O y hy, fun hU => ?_⟩
    rw [ValuationSubring.mem_nonunits_iff_or] at h1
    rcases h1 with h0 | hinv
    · exact hU.2.1 (by simpa using h0)
    · exact hinv (by simpa using hOW _ hU.2.2)

end Foliation.AllRanks.Global.Stages
