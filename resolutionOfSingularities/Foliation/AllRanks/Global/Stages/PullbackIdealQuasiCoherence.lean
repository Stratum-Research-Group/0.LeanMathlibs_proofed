import Foliation.AllRanks.Global.Stages.EtaleChartPrimesLieOver

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra ChartGradings Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Resolution Curves.GlobalStep

universe u

section Help

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem isUnitIn_toE_coe_of_isUnitIn {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) : IsUnitIn (Statement.mapToExtension K R) (x : E) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨⟨x, h1, rfl⟩, by exact_mod_cast h2, ⟨x⁻¹, h3, by simp⟩⟩

theorem isLocalSubalgebra_locE_comap_val {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) :
    IsLocalSubalgebra ((locE B Q).comap (K.val : K →ₐ[k] E)) := by
  have hL : IsLocalSubalgebra (locE B Q) := Localizations.isLocalSubalgebra_localizationAt hQ
  intro x hx
  have hx' : K.val x ∈ locE B Q := (Subalgebra.mem_comap _ _ _).1 hx
  rcases hL _ hx' with hU | hU
  · obtain ⟨-, hU0, hUi⟩ := hU
    left
    refine ⟨hx, fun h0 => hU0 (by simp [h0]), (Subalgebra.mem_comap _ _ _).2 ?_⟩
    rw [map_inv₀]; exact hUi
  · obtain ⟨hU1, hU0, hUi⟩ := hU
    right
    have e : K.val (1 - x) = 1 - K.val x := by simp
    refine ⟨(Subalgebra.mem_comap _ _ _).2 (e ▸ hU1), fun h0 => hU0 (by rw [← e, h0, map_zero]),
      (Subalgebra.mem_comap _ _ _).2 ?_⟩
    rw [map_inv₀, e]; exact hUi

theorem liesOver_of_dominates_locE_comap {B : Subalgebra k E} {Q : Ideal B} {R'' : Subalgebra k K}
    (hd : Dominates ((locE B Q).comap (K.val : K →ₐ[k] E)) R'') : LiesOverPoint K B Q R'' := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (Subalgebra.mem_comap _ _ _).1 (hd.1 hy)
  · rintro _ ⟨⟨y, hy, rfl⟩, hyU⟩
    have hyN : y ∈ nonUnits R'' := ⟨hy, fun hU => hyU (isUnitIn_toE_coe_of_isUnitIn K hU)⟩
    obtain ⟨hyS, hyS'⟩ := hd.2 hyN
    refine ⟨(Subalgebra.mem_comap _ _ _).1 hyS, fun hU => hyS' ?_⟩
    obtain ⟨-, h2, h3⟩ := hU
    exact ⟨hyS, fun h0 => h2 (by simp [h0]), (Subalgebra.mem_comap _ _ _).2 (by rw [map_inv₀]; exact h3)⟩

theorem coe_mem_spanIn_toE_image {R : Subalgebra k K} {S : Set K} {f : K} (hf : f ∈ spanIn R S) :
    (f : E) ∈ spanIn (Statement.mapToExtension K R) ((fun x : K => (x : E)) '' S) := by
  unfold spanIn at hf ⊢
  induction hf using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have hr : ((r : K) : E) ∈ Statement.mapToExtension K R := ⟨(r : K), r.2, rfl⟩
    have e : ((r • x : K) : E) = (⟨((r : K) : E), hr⟩ : Statement.mapToExtension K R) • (x : E) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul]; simp
    rw [e]; exact Submodule.smul_mem _ _ hx

end Help

section Help2

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_pow_mul_mem_spanIn_of_forall_prime {B : Subalgebra k E} {s : E} {T : Set E} {g : B}
    (h : ∀ P : Ideal B, P.IsPrime → g ∉ P → ∃ b : B, b ∉ P ∧ (b : E) * s ∈ spanIn B T) :
    ∃ n : ℕ, (g : E) ^ n * s ∈ spanIn B T := by
  let J : Ideal B :=
    { carrier := {b | (b : E) * s ∈ spanIn B T}
      add_mem' := by
        intro a b ha hb
        show ((a + b : B) : E) * s ∈ spanIn B T
        rw [Subalgebra.coe_add, add_mul]
        exact Submodule.add_mem _ ha hb
      zero_mem' := by
        show ((0 : B) : E) * s ∈ spanIn B T
        rw [Subalgebra.coe_zero, zero_mul]
        exact Submodule.zero_mem _
      smul_mem' := by
        intro c b hb
        show ((c • b : B) : E) * s ∈ spanIn B T
        have e : ((c • b : B) : E) * s = c • ((b : E) * s) := by
          rw [smul_eq_mul, Subalgebra.coe_mul, Subalgebra.smul_def, smul_eq_mul, mul_assoc]
        rw [e]
        exact Submodule.smul_mem _ _ hb }
  have hg : g ∈ J.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hJP, hP⟩
    by_contra hgP
    obtain ⟨b, hbP, hb⟩ := h P hP hgP
    exact hbP (hJP hb)
  obtain ⟨n, hn⟩ := hg
  refine ⟨n, ?_⟩
  have hn' : ((g ^ n : B) : E) * s ∈ spanIn B T := hn
  rwa [SubmonoidClass.coe_pow] at hn'

end Help2

theorem pullbackIdealQuasiCoherent {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) :
    PullbackIdealQuasiCoherent Good := by
  intro hk h0 hE K hKE F X π V Y CS hCP ρ n P hP Yi sys hsys hW c hcI B hB Q hQ R hR hlo
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hBase : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k
  have hEt := etaleChartPrimesLieOverPoints Good hk h0 hE K hKE F X π V Y CS hCP P hP Yi sys hsys hW B hB
  obtain ⟨W, hWm, hYW⟩ := hW
  have hWv : IsNormalVariety W := by
    obtain ⟨J, hJ, -, hWJ, -⟩ := hWm
    rw [hWJ]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hCP.2.1 hJ).1
  have hYo : IsOpenSubspace Yi Yi := ⟨subset_rfl, hYW.2⟩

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
      have e' : R' = R'' := liesOver_unique_of_isVariety K hWv hYW.1 hQ' hR' hR''Y hlo' hlo''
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
    obtain ⟨A0, hA0, hRA0, hA0Y⟩ := hYo.2 R0 hR0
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

  obtain ⟨A, hA, hRA, hAY⟩ := hYo.2 R hR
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

end Foliation.AllRanks.Global.Stages

end
