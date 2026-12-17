import Foliation.AllRanks.Global.Stages.TangentChartCombinationInputs
import Foliation.AllRanks.Global.Stages.PullbackIdealQuasiCoherence

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra ChartGradings Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem idealStalkE_subset_spanIn_locE_idealOnChart [IsAlgClosed k] [CharZero k] (K : IntermediateField k E) (W Yi : Model k K)
    (hWv : IsNormalVariety W) (hYW1 : Yi ⊆ W)
    (hYo2 : ∀ R ∈ Yi, ∃ A0 : Subalgebra k K, IsAffineChart A0 ∧ R ∈ spec A0 ∧ spec A0 ⊆ Yi)
    (c : IdealSheaf k K) (hcI : IsCoherentIdeal Yi c) (B : Subalgebra k E)
    (hEt : ∀ Q : Ideal B, Q.IsPrime → ∃ R ∈ Yi, LiesOverPoint K B Q R) :
    ∀ Q : Ideal B, Q.IsPrime → ∀ R ∈ Yi, LiesOverPoint K B Q R → idealStalkE K c R ⊆ spanIn (locE B Q) (idealOnChart K Yi c B) := by
  intro Q hQ R hR hlo
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hBase : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k

  have hdata : ∀ Q0 : Ideal B, Q0.IsPrime → ∀ R0 ∈ Yi, LiesOverPoint K B Q0 R0 → ∀ A0 : Subalgebra k K, IsAffineChart A0 →
      R0 ∈ spec A0 → spec A0 ⊆ Yi → ∀ S0 : Set K, (∀ R' ∈ spec A0, c R' = spanIn R' S0) → S0 ⊆ A0 →
      ∃ f : B, f ∉ Q0 ∧ (∀ x ∈ A0, (x : E) ∈ awayE B f) ∧
        ∀ Q' : Ideal B, Q'.IsPrime → f ∉ Q' →
          spanIn (locE B Q') ((fun x : K => (x : E)) '' {f | ∃ R' ∈ Yi, LiesOverPoint K B Q' R' ∧ f ∈ c R'}) =
            spanIn (locE B Q') ((fun x : K => (x : E)) '' S0) := by
    intro Q0 hQ0 R0 hR0 hlo0 A0 hA0 hRA0 hA0Y S0 hS0 hS0A
    obtain ⟨T, hT⟩ := hA0.1
    have hTsub : ((fun x : K => (x : E)) '' (T : Set K)) ⊆ (locE B Q0 : Set E) := by
      rintro _ ⟨t, ht, rfl⟩
      have htA : t ∈ A0 := hT ▸ Algebra.subset_adjoin ht
      exact hlo0.1 ⟨t, ChartGradings.le_of_mem_spec hRA0 htA, rfl⟩
    obtain ⟨f, hfB, hfU, hTf⟩ := hBase.spread (A := B) (R := locE B Q0) ⟨Q0, hQ0, rfl⟩
      ((T.finite_toSet).image _) hTsub
    let fB : B := ⟨f, hfB⟩
    have hfQ0 : fB ∉ Q0 := not_mem_of_isUnit_locAt hQ0 hfU
    have hAaway : ∀ x ∈ A0, (x : E) ∈ awayE B f := by
      intro x hx
      rw [← hT] at hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact hTf ⟨x, hx, rfl⟩
      | algebraMap r =>
        have : ((algebraMap k K r : K) : E) = algebraMap k E r := rfl
        rw [this]; exact (awayE B f).algebraMap_mem r
      | add x y _ _ hx hy => simpa using add_mem hx hy
      | mul x y _ _ hx hy => simpa using mul_mem hx hy
    refine ⟨fB, hfQ0, hAaway, ?_⟩
    intro Q' hQ' hfQ'
    have hawayQ' : awayE B f ≤ locE B Q' := by
      unfold awayE
      apply Algebra.adjoin_le
      rintro x (hx | hx)
      · exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt B Q' hx
      · rw [Set.mem_singleton_iff.1 hx]
        exact Algebra.subset_adjoin (Or.inr ⟨fB, hfQ', rfl⟩)
    have hS'l := isLocalSubalgebra_locE_comap_val K hQ'
    have hAS' : A0 ≤ (locE B Q').comap (K.val : K →ₐ[k] E) :=
      fun x hx => (Subalgebra.mem_comap _ _ _).2 (hawayQ' (hAaway x hx))
    obtain ⟨R'', ⟨hR''A, hdom''⟩, -⟩ := hBase.centre hS'l hAS'
    have hlo'' : LiesOverPoint K B Q' R'' := liesOver_of_dominates_locE_comap K hdom''
    have hR''Y : R'' ∈ Yi := hA0Y hR''A
    apply Set.Subset.antisymm
    · refine spanIn_subset_spanIn_of_le le_rfl ?_
      rintro _ ⟨g, ⟨R', hR', hlo', hg⟩, rfl⟩
      have e' : R' = R'' := liesOver_unique_of_isVariety K hWv hYW1 hQ' hR' hR''Y hlo' hlo''
      rw [e', hS0 R'' hR''A] at hg
      exact spanIn_subset_spanIn_of_le hlo''.1 (subset_spanIn _ _) (coe_mem_spanIn_toE_image K hg)
    · refine spanIn_subset_spanIn_of_le le_rfl ?_
      rintro _ ⟨s0, hs0, rfl⟩
      refine subset_spanIn _ _ ⟨s0, ⟨R'', hR''Y, hlo'', ?_⟩, rfl⟩
      rw [hS0 R'' hR''A]; exact subset_spanIn _ _ hs0

  have hall : ∀ Q0 : Ideal B, Q0.IsPrime → ∃ f : B, f ∉ Q0 ∧ ∃ S0 : Set K, ∀ Q' : Ideal B, Q'.IsPrime → f ∉ Q' →
      spanIn (locE B Q') ((fun x : K => (x : E)) '' {f | ∃ R' ∈ Yi, LiesOverPoint K B Q' R' ∧ f ∈ c R'}) =
        spanIn (locE B Q') ((fun x : K => (x : E)) '' S0) := by
    intro Q0 hQ0
    obtain ⟨R0, hR0, hlo0⟩ := hEt Q0 hQ0
    obtain ⟨A0, hA0, hRA0, hA0Y⟩ := hYo2 R0 hR0
    obtain ⟨S0, -, hS0A, -, hS0⟩ := hcI A0 hA0 hA0Y
    obtain ⟨f, hf, -, hfe⟩ := hdata Q0 hQ0 R0 hR0 hlo0 A0 hA0 hRA0 hA0Y S0 hS0 hS0A
    exact ⟨f, hf, S0, hfe⟩
  choose! gf hgf gS hgS using hall

  have htop : Ideal.span (Set.range (fun Q0 : {Q0 : Ideal B // Q0.IsPrime} => gf Q0.1)) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hgf M hM.isPrime (hle (Ideal.subset_span ⟨⟨M, hM.isPrime⟩, rfl⟩))
  have h1mem : (1 : B) ∈ Ideal.span (Set.range (fun Q0 : {Q0 : Ideal B // Q0.IsPrime} => gf Q0.1)) := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨T0, hT0sub, hT0⟩ := Submodule.mem_span_finite_of_mem_span h1mem
  have hcov : ∀ Q' : Ideal B, Q'.IsPrime → ∃ t ∈ T0, t ∉ Q' := by
    intro Q' hQ'
    by_contra hno
    push Not at hno
    have hle : Ideal.span (T0 : Set B) ≤ Q' := Ideal.span_le.2 (fun t ht => hno t ht)
    exact hQ'.ne_top ((Ideal.eq_top_iff_one _).2 (hle hT0))
  have hTdata : ∀ t ∈ T0, ∃ St : Set K, ∀ Q' : Ideal B, Q'.IsPrime → t ∉ Q' →
      spanIn (locE B Q') ((fun x : K => (x : E)) '' {f | ∃ R' ∈ Yi, LiesOverPoint K B Q' R' ∧ f ∈ c R'}) =
        spanIn (locE B Q') ((fun x : K => (x : E)) '' St) := by
    intro t ht
    obtain ⟨⟨Q0, hQ0⟩, rfl⟩ := hT0sub ht
    exact ⟨gS Q0, hgS Q0 hQ0⟩

  obtain ⟨A, hA, hRA, hAY⟩ := hYo2 R hR
  obtain ⟨S, -, hSA, -, hS⟩ := hcI A hA hAY
  obtain ⟨fQ, hfQ, hAaway, hfQe⟩ := hdata Q hQ R hR hlo A hA hRA hAY S hS hSA
  have hs_main : ∀ s ∈ S, (s : E) ∈ spanIn (locE B Q) (idealOnChart K Yi c B) := by
    intro s hs
    have hsIS : ∀ Q' : Ideal B, Q'.IsPrime → fQ ∉ Q' →
        (s : E) ∈ spanIn (locE B Q') ((fun x : K => (x : E)) '' {f | ∃ R' ∈ Yi, LiesOverPoint K B Q' R' ∧ f ∈ c R'}) := by
      intro Q' hQ' hf'
      rw [hfQe Q' hQ' hf']
      exact subset_spanIn _ _ ⟨s, hs, rfl⟩
    have hn : ∀ t ∈ T0, ∃ nt : ℕ, ∀ Q' : Ideal B, Q'.IsPrime → t ∉ Q' →
        (fQ : E) ^ nt * s ∈ spanIn (locE B Q') ((fun x : K => (x : E)) '' {f | ∃ R' ∈ Yi, LiesOverPoint K B Q' R' ∧ f ∈ c R'}) := by
      intro t ht
      obtain ⟨St, hSt⟩ := hTdata t ht
      obtain ⟨nt, hnt⟩ := exists_pow_mul_mem_spanIn_of_forall_prime (B := B) (g := fQ * t) (T := (fun x : K => (x : E)) '' St) (s := (s : E)) (fun P' hP' hgP => by
        have hfP : fQ ∉ P' := fun h => hgP (P'.mul_mem_right t h)
        have htP : t ∉ P' := fun h => hgP (P'.mul_mem_left fQ h)
        have h1 := hsIS P' hP' hfP
        rw [hSt P' hP' htP] at h1
        obtain ⟨b, hbB, hbU, hb⟩ := (hBase.span_loc (Localizations.isLocalizationOf_localizationAt hP')).1 h1
        exact ⟨⟨b, hbB⟩, not_mem_of_isUnit_locAt hP' hbU, hb⟩)
      refine ⟨nt, fun Q' hQ' htQ' => ?_⟩
      rw [hSt Q' hQ' htQ']
      have htU : IsUnitIn (locE B Q') ((t : E) ^ nt) := CoarseIdeal.isUnitIn_pow (isUnitIn_localizationAt htQ') nt
      obtain ⟨-, ht0, hti⟩ := htU
      have h2 : ((fQ * t : B) : E) ^ nt * s ∈ spanIn (locE B Q') ((fun x : K => (x : E)) '' St) :=
        spanIn_subset_spanIn_of_le (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt B Q') (subset_spanIn _ _) hnt
      have e : (fQ : E) ^ nt * s = ((t : E) ^ nt)⁻¹ * (((fQ * t : B) : E) ^ nt * s) := by
        rw [eq_inv_mul_iff_mul_eq₀ ht0, Subalgebra.coe_mul, mul_pow]
        ring
      rw [e]
      have h3 := Submodule.smul_mem (Submodule.span (locE B Q') ((fun x : K => (x : E)) '' St))
        (⟨((t : E) ^ nt)⁻¹, hti⟩ : locE B Q') h2
      rw [Subalgebra.smul_def, smul_eq_mul] at h3
      exact h3
    choose! nt hnt using hn
    obtain ⟨m0, hm0⟩ := (hBase.mem_away (A := B) fQ.2 (coe_ne_zero_of_not_mem hfQ)).1 (hAaway s (hSA hs))
    have hbB : (fQ : E) ^ (m0 + ∑ t ∈ T0, nt t) * s ∈ B := by
      have e : (fQ : E) ^ (m0 + ∑ t ∈ T0, nt t) * s = (fQ : E) ^ (∑ t ∈ T0, nt t) * ((fQ : E) ^ m0 * s) := by
        rw [pow_add]; ring
      rw [e]
      exact mul_mem (pow_mem fQ.2 _) hm0
    have hbI : (fQ : E) ^ (m0 + ∑ t ∈ T0, nt t) * s ∈ idealOnChart K Yi c B := by
      refine ⟨hbB, fun Q' hQ' => ?_⟩
      obtain ⟨t, ht, htQ'⟩ := hcov Q' hQ'
      have hle : nt t ≤ m0 + ∑ t ∈ T0, nt t :=
        le_trans (Finset.single_le_sum (f := nt) (fun _ _ => Nat.zero_le _) ht) (Nat.le_add_left _ _)
      have e : (fQ : E) ^ (m0 + ∑ t ∈ T0, nt t) * s =
          (fQ : E) ^ (m0 + ∑ t ∈ T0, nt t - nt t) * ((fQ : E) ^ nt t * s) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [e]
      have h3 := Submodule.smul_mem
        (Submodule.span (locE B Q') ((fun x : K => (x : E)) '' {f | ∃ R' ∈ Yi, LiesOverPoint K B Q' R' ∧ f ∈ c R'}))
        (⟨(fQ : E) ^ (m0 + ∑ t ∈ T0, nt t - nt t), pow_mem (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt B Q' fQ.2) _⟩ : locE B Q')
        (hnt t ht Q' hQ' htQ')
      rw [Subalgebra.smul_def, smul_eq_mul] at h3
      exact h3
    have hfU : IsUnitIn (locE B Q) ((fQ : E) ^ (m0 + ∑ t ∈ T0, nt t)) := CoarseIdeal.isUnitIn_pow (isUnitIn_localizationAt hfQ) _
    obtain ⟨-, hf0, hfi⟩ := hfU
    have e : (s : E) = ((fQ : E) ^ (m0 + ∑ t ∈ T0, nt t))⁻¹ * ((fQ : E) ^ (m0 + ∑ t ∈ T0, nt t) * s) := by
      rw [← mul_assoc, inv_mul_cancel₀ hf0, one_mul]
    rw [e]
    have h3 := Submodule.smul_mem (Submodule.span (locE B Q) (idealOnChart K Yi c B))
      (⟨((fQ : E) ^ (m0 + ∑ t ∈ T0, nt t))⁻¹, hfi⟩ : locE B Q) (subset_spanIn _ _ hbI)
    rw [Subalgebra.smul_def, smul_eq_mul] at h3
    exact h3
  rintro _ ⟨f, hf, rfl⟩
  rw [hS R hRA] at hf
  have h2 : spanIn (Statement.mapToExtension K R) ((fun x : K => (x : E)) '' S) ⊆ spanIn (locE B Q) (idealOnChart K Yi c B) :=
    spanIn_subset_spanIn_of_le hlo.1 (by rintro _ ⟨s, hs, rfl⟩; exact hs_main s hs)
  exact h2 (coe_mem_spanIn_toE_image K hf)

theorem coe_mem_nonUnits_toE (K : IntermediateField k E) {R : Subalgebra k K} {y : K} (hy : y ∈ nonUnits R) :
    (y : E) ∈ nonUnits (Statement.mapToExtension K R) := by
  refine ⟨Subalgebra.mem_map.2 ⟨y, hy.1, rfl⟩, fun hU => hy.2 ⟨hy.1, fun h0 => hU.2.1 (by simp [h0]), ?_⟩⟩
  obtain ⟨z, hz, hze⟩ := Subalgebra.mem_map.1 hU.2.2
  have e : z = y⁻¹ := Subtype.ext (by rw [IntermediateField.coe_inv]; exact hze)
  rw [← e]; exact hz

theorem exists_chart_spec_subset_of_isVariety (K : IntermediateField k E) {X : Model k K} (hX : IsNormalVariety X) :
    ∀ R ∈ X, ∃ A0 : Subalgebra k K, IsAffineChart A0 ∧ R ∈ spec A0 ∧ spec A0 ⊆ X := by
  obtain ⟨⟨s, -, -, hch, hXs⟩, -⟩ := hX
  intro R hR
  rw [hXs] at hR
  obtain ⟨A0, hA0s, hRA0⟩ := Set.mem_iUnion₂.1 hR
  refine ⟨A0, hch A0 hA0s, hRA0, fun R' hR' => ?_⟩
  rw [hXs]; exact Set.mem_iUnion₂.2 ⟨A0, hA0s, hR'⟩

theorem exists_liesOver_of_toE_chart_le [IsAlgClosed k] [CharZero k] (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K)
    (V : Model k K) (R0 : Subalgebra k K) (hR0 : spec R0 ⊆ V)
    (hV : ∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace V W) (A : Subalgebra k E) (hle : Statement.mapToExtension K R0 ≤ A) :
    ∀ q : Ideal A, q.IsPrime → ∃ R ∈ X, LiesOverPoint K A q R := by
  intro q hq
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hBase : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k
  have hS := isLocalSubalgebra_locE_comap_val K hq
  have hAS : R0 ≤ (locE A q).comap (K.val : K →ₐ[k] E) := fun x hx =>
    (Subalgebra.mem_comap _ _ _).2 (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt A q (hle (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)))
  obtain ⟨R'', ⟨hR''A, hdom''⟩, -⟩ := hBase.centre hS hAS
  have hlo'' : LiesOverPoint K A q R'' := liesOver_of_dominates_locE_comap K hdom''
  obtain ⟨W, ⟨J, -, -, hWJ, -⟩, hVW⟩ := hV
  have hR''W : R'' ∈ normalizedBlowup X J := hWJ ▸ hVW.1 (hR0 hR''A)
  obtain ⟨R1, hR1, -, -, -, -, -, -, hdom1⟩ := hR''W
  refine ⟨R1, hR1, ⟨(Subalgebra.map_mono hdom1.1).trans hlo''.1, ?_⟩⟩
  rintro _ ⟨⟨y, hy, rfl⟩, hnu⟩
  have hyN : y ∈ nonUnits R1 := ⟨hy, fun hU => hnu (isUnitIn_toE_coe_of_isUnitIn K hU)⟩
  exact hlo''.2 (coe_mem_nonUnits_toE K (hdom1.2 hyN))

theorem exists_liesOver_offCentre_of_mem_idealOnChart_not_mem [IsAlgClosed k] [CharZero k] (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K)
    (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π) (B : Subalgebra k E) (Q : Ideal B) (hQ : Q.IsPrime) (f : E) (hf : f ∈ B)
    (hfP : f ∈ idealOnChart K X π B) (hfQ : (⟨f, hf⟩ : B) ∉ Q) : ∃ R ∈ X, LiesOverPoint K B Q R ∧ (1 : K) ∈ π R := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hBase : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hL : IsLocalSubalgebra (locE B Q) := Localizations.isLocalSubalgebra_localizationAt hQ
  have hsub : ((fun f : K => (f : E)) '' {f | ∃ R ∈ X, LiesOverPoint K B Q R ∧ f ∈ π R}) ⊆ nonUnits (locE B Q) := by
    rintro _ ⟨h, ⟨R, hR, hlo, hh⟩, rfl⟩
    obtain ⟨A0, hA0, hRA0, hA0X⟩ := exists_chart_spec_subset_of_isVariety K hX R hR
    obtain ⟨S, -, hSA, -, hS⟩ := hπ A0 hA0 hA0X
    have hh' : h ∈ spanIn R S := by rw [← hS R hRA0]; exact hh
    have hhR : h ∈ R := InvariantIdeals.spanIn_sub R (fun x hx => ChartGradings.le_of_mem_spec hRA0 (hSA hx)) hh'
    have hnu : ¬ IsUnitIn R h := by
      intro hU
      apply hno R hR hlo
      rw [hS R hRA0]
      have h2 := (Submodule.span R S).smul_mem (⟨h⁻¹, hU.2.2⟩ : R) hh'
      rw [Subalgebra.smul_def] at h2
      have e : (h⁻¹ * h : K) = 1 := inv_mul_cancel₀ hU.2.1
      simp only at h2
      have h3 : (h⁻¹ • h : K) = 1 := by rw [smul_eq_mul]; exact e
      rw [h3] at h2
      exact h2
    exact hlo.2 (coe_mem_nonUnits_toE K ⟨hhR, hnu⟩)
  have hspan : spanIn (locE B Q) ((fun f : K => (f : E)) '' {f | ∃ R ∈ X, LiesOverPoint K B Q R ∧ f ∈ π R}) ⊆
      nonUnits (locE B Q) := by
    rw [← hBase.nonU_add hL]; exact Submodule.span_mono hsub
  have hfN := hspan (hfP.2 Q hQ)
  exact hfN.2 (isUnitIn_localizationAt hfQ)

end Foliation.AllRanks.Global.Stages
