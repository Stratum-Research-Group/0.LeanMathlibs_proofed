import Foliation.Curves.GlobalStep.JoinSetting

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

namespace JoinDatum
section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (d : JoinDatum k K)

noncomputable def joinIdeal (C : ℕ) : IdealSheaf k K := deltaComparisonIdeal d.D d.X d.W d.β d.J₀ d.J₁ d.V₀ d.V₁ d.m C

noncomputable def joinIdealBlowup (C : ℕ) : Model k K := normalizedBlowup d.joinOpen (d.joinIdeal C)

theorem localEq₀_congr {R R' : Subalgebra k K} (h : d.pointBelow₀ R = d.pointBelow₀ R') : d.localEq₀ R = d.localEq₀ R' := by
  unfold localEq₀; rw [h]

theorem exists_generator_pull_β {R : Subalgebra k K} (hRl : IsLocalSubalgebra R) (h : ∃ R₀ ∈ d.V₀, Dominates R R₀) :
    ∃ e : K, e ≠ 0 ∧ e ∈ R ∧ pullback d.W d.β R = spanIn R {e} := by
  obtain ⟨R₀, hR₀, hd⟩ := h
  obtain ⟨e, he⟩ := (d.sees_V₀.2 R₀ hR₀).1
  have hR₀W := d.V₀_subset_blowup₀ hR₀
  obtain ⟨RW, hRW, hdW⟩ := d.over_blowup₀ R₀ hR₀W
  have hR₀l : IsLocalSubalgebra R₀ := Seeing.isLocalSubalgebra_of_mem_isVariety d.isVariety_blowup₀ hR₀W
  have he' : pullback d.W d.β R = spanIn R {e} :=
    Seeing.pull_principal_of_dominates d.isVariety_W d.β hRW hR₀l hRl hdW hd he
  have hdRW := Seeing.dominates_trans hd hdW
  exact ⟨e, Seeing.pull_generator_ne_zero d.isVariety_W d.isCoherentIdeal_β hRW hdRW he', Seeing.pull_generator_mem d.isVariety_W d.isCoherentIdeal_β hRW hRl hdRW he', he'⟩

theorem spanIn_pair_mul_unit {R : Subalgebra k K} {a q q' u : K} (hu : u ∈ R) (hu' : u⁻¹ ∈ R) (hu0 : u ≠ 0)
    (hq : q = q' * u) : spanIn R {a, a * q} = spanIn R {a, a * q'} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · have : a * q = (⟨u, hu⟩ : R) • (a * q') := by rw [Subalgebra.smul_def, smul_eq_mul, hq]; ring
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · have : a * q' = (⟨u⁻¹, hu'⟩ : R) • (a * q) := by
        rw [Subalgebra.smul_def, smul_eq_mul, hq]; field_simp
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))

theorem div_eq_localEq_div_mul_unit {R : Subalgebra k K} (hRl : IsLocalSubalgebra R) (h₀ : ∃ R₀ ∈ d.V₀, Dominates R R₀)
    (h₁ : ∃ R₁ ∈ d.V₁, Dominates R R₁) {G₀ G₁ : K} (hG₀ : IsDeltaLocalEquation d.D d.X d.blowup₀ d.m (d.pointBelow₀ R) G₀)
    (hG₁ : IsDeltaLocalEquation d.D d.X d.blowup₁ d.m (d.pointBelow₁ R) G₁) :
    ∃ u : K, u ∈ R ∧ u⁻¹ ∈ R ∧ u ≠ 0 ∧ G₁ / G₀ = d.localEq₁ R / d.localEq₀ R * u := by
  obtain ⟨hr0, hd0⟩ := d.pointBelow₀_spec h₀
  obtain ⟨hr1, hd1⟩ := d.swap.pointBelow₀_spec h₁
  have hg0 := d.localEq₀_spec h₀
  have hg1 := d.swap.localEq₀_spec h₁
  obtain ⟨a0, b0⟩ := d.div_mem_of_isDeltaLocalEquation_blowup₀ (d.V₀_subset_blowup₀ hr0) hG₀ hg0
  obtain ⟨a1, b1⟩ := d.swap.div_mem_of_isDeltaLocalEquation_blowup₀ (d.swap.V₀_subset_blowup₀ hr1) hG₁ hg1
  have n0 : d.localEq₀ R ≠ 0 := hg0.1
  have n1 : d.localEq₁ R ≠ 0 := hg1.1
  refine ⟨(G₁ / d.localEq₁ R) * (d.localEq₀ R / G₀), R.mul_mem (hd1.1 a1) (hd0.1 b0), ?_, ?_, ?_⟩
  · have : ((G₁ / d.localEq₁ R) * (d.localEq₀ R / G₀))⁻¹ = (d.localEq₁ R / G₁) * (G₀ / d.localEq₀ R) := by
      rw [mul_inv, inv_div, inv_div]
    rw [this]; exact R.mul_mem (hd1.1 b1) (hd0.1 a0)
  · exact mul_ne_zero (div_ne_zero hG₁.1 n1) (div_ne_zero n0 hG₀.1)
  · field_simp

theorem joinIdeal_eq_spanIn {R : Subalgebra k K} (hRl : IsLocalSubalgebra R) (h₀ : ∃ R₀ ∈ d.V₀, Dominates R R₀)
    (h₁ : ∃ R₁ ∈ d.V₁, Dominates R R₁) {e : K} (he : pullback d.W d.β R = spanIn R {e}) (C : ℕ) :
    d.joinIdeal C R = spanIn R {e ^ C, e ^ C * (d.localEq₁ R / d.localEq₀ R)} := by
  have hpow : powIdeal (pullback d.W d.β) C R = spanIn R {e ^ C} := IdealExtension.powIdeal_eq_spanIn_pow he C
  obtain ⟨hr0, hd0⟩ := d.pointBelow₀_spec h₀
  obtain ⟨hr1, hd1⟩ := d.swap.pointBelow₀_spec h₁
  unfold joinIdeal deltaComparisonIdeal spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨b, hb, R₀, hR₀, hdR₀, R₁, hR₁, hdR₁, G₀, G₁, hG₀, hG₁, hx⟩
    rw [hpow] at hb
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hb
    have e0 : R₀ = d.pointBelow₀ R := d.eq_pointBelow₀ hRl h₀ (d.V₀_subset_blowup₀ hR₀) hdR₀
    have e1 : R₁ = d.pointBelow₁ R := d.swap.eq_pointBelow₀ hRl h₁ (d.swap.V₀_subset_blowup₀ hR₁) hdR₁
    rw [e0] at hG₀
    rw [e1] at hG₁
    rcases hx with rfl | rfl
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · obtain ⟨u, hu, -, -, hq⟩ := d.div_eq_localEq_div_mul_unit hRl h₀ h₁ hG₀ hG₁
      have : r • e ^ C * (G₁ / G₀) = (r * ⟨u, hu⟩ : R) • (e ^ C * (d.localEq₁ R / d.localEq₀ R)) := by
        rw [hq, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul]; push_cast; ring
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  · rw [Submodule.span_le]
    have hb : e ^ C ∈ powIdeal (pullback d.W d.β) C R := by
      rw [hpow]; exact Submodule.subset_span rfl
    rintro x (rfl | rfl)
    · exact Submodule.subset_span ⟨e ^ C, hb, d.pointBelow₀ R, hr0, hd0, d.pointBelow₁ R, hr1, hd1, d.localEq₀ R, d.localEq₁ R,
        d.localEq₀_spec h₀, d.swap.localEq₀_spec h₁, Or.inl rfl⟩
    · exact Submodule.subset_span ⟨e ^ C, hb, d.pointBelow₀ R, hr0, hd0, d.pointBelow₁ R, hr1, hd1, d.localEq₀ R, d.localEq₁ R,
        d.localEq₀_spec h₀, d.swap.localEq₀_spec h₁, Or.inr rfl⟩

theorem exists_chart_joinOpen_generator (hSp : ChartsWithGeneratorCover.{u}) {R : Subalgebra k K} (hR : R ∈ d.joinOpen) :
    ∃ A : Subalgebra k K, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ d.joinOpen ∧ ∃ e ∈ A, e ≠ 0 ∧
      (∀ R' ∈ spec A, pullback d.W d.β R' = spanIn R' {e}) ∧ ∃ G₀ G₁ : K,
      (∀ R' ∈ spec A, IsDeltaLocalEquation d.D d.X d.blowup₀ d.m (d.pointBelow₀ R') G₀) ∧
      (∀ R' ∈ spec A, IsDeltaLocalEquation d.D d.X d.blowup₁ d.m (d.pointBelow₁ R') G₁) ∧ ∃ n : ℕ, e ^ n * (G₁ / G₀) ∈ A := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have h₀ : ∃ R₀ ∈ d.V₀, Dominates R R₀ := hR.2.1
  have h₁ : ∃ R₁ ∈ d.V₁, Dominates R R₁ := hR.2.2
  obtain ⟨hr0, hd0⟩ := d.pointBelow₀_spec h₀
  obtain ⟨hr1, hd1⟩ := d.swap.pointBelow₀_spec h₁
  obtain ⟨A₀, hA₀, hrA₀, hA₀V, -, G₀, hG₀⟩ :=
    hSp k K d.D d.X d.blowup₀ d.V₀ d.xGood d.isPrincipalizingBlowupModel_blowup₀ d.isPreGood_V₀ d.m d.m_pos d.exists_isDeltaLocalEquation_V₀ (d.pointBelow₀ R) hr0
  obtain ⟨A₁, hA₁, hrA₁, hA₁V, -, G₁, hG₁⟩ :=
    hSp k K d.D d.X d.blowup₁ d.V₁ d.xGood d.swap.isPrincipalizingBlowupModel_blowup₀ d.isPreGood_V₁ d.m d.m_pos d.exists_isDeltaLocalEquation_V₁ (d.pointBelow₁ R) hr1
  have o0 : IsOpenSubspace (spec A₀) d.blowup₀ := ⟨fun _ h => d.V₀_subset_blowup₀ (hA₀V h), fun _ h => ⟨A₀, hA₀, h, subset_rfl⟩⟩
  have o1 : IsOpenSubspace (spec A₁) d.blowup₁ :=
    ⟨fun _ h => d.swap.V₀_subset_blowup₀ (hA₁V h), fun _ h => ⟨A₁, hA₁, h, subset_rfl⟩⟩
  have p0 := ((ChartProperties.normalVarietyProperties k).preim d.isVariety_joinBlowup d.isVariety_blowup₀ d.over_joinBlowup_blowup₀ o0).1
  have p1 := ((ChartProperties.normalVarietyProperties k).preim d.isVariety_joinBlowup d.swap.isVariety_blowup₀ d.over_joinBlowup_blowup₁ o1).1
  have hU := (ChartProperties.normalVarietyProperties k).inter ((ChartProperties.normalVarietyProperties k).inter d.isOpenIn_joinOpen p0) p1
  have hRU : R ∈ d.joinOpen ∩ {R' ∈ d.joinBlowup | ∃ R'' ∈ spec A₀, Dominates R' R''} ∩
      {R' ∈ d.joinBlowup | ∃ R'' ∈ spec A₁, Dominates R' R''} :=
    ⟨⟨hR, hR.1, d.pointBelow₀ R, hrA₀, hd0⟩, hR.1, d.pointBelow₁ R, hrA₁, hd1⟩
  obtain ⟨A', hA', hRA', hA'U⟩ := hU.2 R hRU
  have hRl : IsLocalSubalgebra R := (hb.spec_iff.1 hRA').1

  have hoverW : LiesOver d.joinBlowup d.W := Seeing.over_trans d.over_joinBlowup_blowup₀ d.over_blowup₀
  have hpI := ((ChartProperties.idealSheafAxioms k).pull_idl d.isVariety_W (Seeing.isOpenIn_self d.isVariety_joinBlowup) hoverW d.isCoherentIdeal_β).1
  obtain ⟨S, hSfin, hSA, -, hSgen⟩ := hpI A' hA' (fun _ h => (hA'U h).1.1.1)
  obtain ⟨e₀, he₀, -, he₀R⟩ := d.exists_generator_pull_β hRl h₀
  obtain ⟨t, htS, ht0, htspan⟩ := hb.gen_of_princ hRl he₀ (by rw [← hSgen R hRA', he₀R])
  have hr : ∀ s ∈ S, ∃ r ∈ R, s = r * t := by
    intro s hs
    have h1 : s ∈ spanIn R {t} := by rw [← htspan]; exact Submodule.subset_span hs
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
    exact ⟨r, r.2, by rw [← hr, Subalgebra.smul_def, smul_eq_mul]⟩
  choose! r hrR hrs using hr
  obtain ⟨h0, hhA, hhU, hT⟩ := hb.spread hRA' (hSfin.image r) (by rintro _ ⟨s, hs, rfl⟩; exact hrR s hs)
  obtain ⟨hAc, hspecA⟩ := hb.away_chart hA' hhA hhU.2.1
  have hRA : R ∈ spec (away A' h0) := by rw [hspecA]; exact ⟨hRA', hhU⟩
  have hAsub : spec (away A' h0) ⊆ spec A' := by rw [hspecA]; exact fun R' h => h.1
  have hA'le : A' ≤ away A' h0 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have htA : t ∈ away A' h0 := hA'le (hSA htS)
  have hgen : ∀ R' ∈ spec (away A' h0), pullback d.W d.β R' = spanIn R' {t} := by
    intro R' hR'
    rw [hSgen R' (hAsub hR')]
    have hAR' : away A' h0 ≤ R' := (hb.spec_iff.1 hR').2.1
    have e : Submodule.span R' S = Submodule.span R' {t} := by
      apply le_antisymm
      · rw [Submodule.span_le]
        intro s hs
        rw [hrs s hs]
        have hrs' : r s ∈ R' := hAR' (hT ⟨s, hs, rfl⟩)
        have : r s * t = (⟨r s, hrs'⟩ : R') • t := by rw [Subalgebra.smul_def, smul_eq_mul]
        rw [SetLike.mem_coe, this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · exact Submodule.span_mono (Set.singleton_subset_iff.2 htS)
    unfold spanIn; rw [e]

  have hloc : ∀ R' ∈ spec (away A' h0), IsLocalSubalgebra R' := fun R' h => (hb.spec_iff.1 h).1
  have hVv : ∀ R' ∈ spec (away A' h0), R' ∈ d.joinOpen := fun R' h => (hA'U (hAsub h)).1.1
  have hG₀' : ∀ R' ∈ spec (away A' h0), IsDeltaLocalEquation d.D d.X d.blowup₀ d.m (d.pointBelow₀ R') G₀ := by
    intro R' hR'
    obtain ⟨-, R'', hR'', hdR''⟩ := (hA'U (hAsub hR')).1.2
    have := d.eq_pointBelow₀ (hloc R' hR') (hVv R' hR').2.1 (d.V₀_subset_blowup₀ (hA₀V hR'')) hdR''
    rw [← this]; exact hG₀ R'' hR''
  have hG₁' : ∀ R' ∈ spec (away A' h0), IsDeltaLocalEquation d.D d.X d.blowup₁ d.m (d.pointBelow₁ R') G₁ := by
    intro R' hR'
    obtain ⟨-, R'', hR'', hdR''⟩ := (hA'U (hAsub hR')).2
    have := d.swap.eq_pointBelow₀ (hloc R' hR') (hVv R' hR').2.2 (d.swap.V₀_subset_blowup₀ (hA₁V hR'')) hdR''
    show IsDeltaLocalEquation d.D d.X d.blowup₁ d.m (d.swap.pointBelow₀ R') G₁
    rw [← this]; exact hG₁ R'' hR''

  obtain ⟨hAt, hspect⟩ := hb.away_chart hAc htA ht0
  have hq : G₁ / G₀ ∈ away (away A' h0) t := by
    rw [hb.mem_local]
    intro R' hR'
    rw [hspect] at hR'
    obtain ⟨hR'A, htu⟩ := hR'
    have h1 : (1 : K) ∈ pullback d.W d.β R' := by
      rw [hgen R' hR'A]
      have : (1 : K) = (⟨t⁻¹, htu.2.2⟩ : R') • t := by
        rw [Subalgebra.smul_def, smul_eq_mul]; exact (inv_mul_cancel₀ ht0).symm
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hV := hVv R' hR'A
    exact (d.isUnitIn_div_of_one_mem_pull_β hV h1 (d.pointBelow₀_spec hV.2.1).1 (d.pointBelow₀_spec hV.2.1).2 (d.swap.pointBelow₀_spec hV.2.2).1
      (d.swap.pointBelow₀_spec hV.2.2).2 (hG₀' R' hR'A) (hG₁' R' hR'A)).1
  obtain ⟨n, hn⟩ := (hb.mem_away htA ht0).1 hq
  exact ⟨away A' h0, hAc, hRA, fun R' h => hVv R' h, t, htA, ht0, hgen, G₀, G₁, hG₀', hG₁', n, hn⟩

theorem joinIdeal_isCoherentIdeal_isCosupportedIn (hSp : ChartsWithGeneratorCover.{u}) : ∃ C₀₀ : ℕ, ∀ C₀ : ℕ, C₀₀ ≤ C₀ →
    IsCoherentIdeal d.joinOpen (d.joinIdeal C₀) ∧ IsCosupportedIn d.joinOpen (d.joinIdeal C₀) (pullback d.W d.β) := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  choose A hA hRA hAV e heA he0 hegen G₀ G₁ hG₀ hG₁ n hn using fun (i : {R // R ∈ d.joinOpen}) => d.exists_chart_joinOpen_generator hSp i.2
  have hopen : ∀ i, IsOpenSubspace (spec (A i)) d.joinBlowup := fun i =>
    ⟨fun _ h => d.joinOpen_subset (hAV i h), fun _ h => ⟨A i, hA i, h, subset_rfl⟩⟩
  obtain ⟨s, hs, hcov⟩ := (ChartProperties.normalVarietyProperties k).subcover (fun i => spec (A i)) d.isVariety_joinBlowup hopen
  refine ⟨hs.toFinset.sup n, fun C hC => ⟨?_, ?_⟩⟩
  · apply (ChartProperties.idealSheafAxioms k).loc
    intro R hR
    have hmem : R ∈ ⋃ i, spec (A i) := Set.mem_iUnion.2 ⟨⟨R, hR⟩, hRA ⟨R, hR⟩⟩
    rw [hcov] at hmem
    obtain ⟨i, his, hRi⟩ := Set.mem_iUnion₂.1 hmem
    have hni : n i ≤ C := le_trans (Finset.le_sup (hs.mem_toFinset.2 his)) hC
    refine ⟨A i, {e i ^ C, e i ^ C * (G₁ i / G₀ i)}, hA i, hRi, ⟨?_, fun R' hR' => ?_⟩,
      e i ^ C, Set.mem_insert _ _, pow_ne_zero _ (he0 i)⟩
    · rintro x (rfl | rfl)
      · exact (A i).pow_mem (heA i) C
      · have : e i ^ C * (G₁ i / G₀ i) = e i ^ (C - n i) * (e i ^ n i * (G₁ i / G₀ i)) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hni]
        rw [this]; exact (A i).mul_mem ((A i).pow_mem (heA i) _) (hn i)
    · have hV := hAV i hR'
      have hRl : IsLocalSubalgebra R' := (hb.spec_iff.1 hR').1
      rw [d.joinIdeal_eq_spanIn hRl hV.2.1 hV.2.2 (hegen i R' hR') C]
      obtain ⟨u, hu, hu', hu0, hq⟩ := d.div_eq_localEq_div_mul_unit hRl hV.2.1 hV.2.2 (hG₀ i R' hR') (hG₁ i R' hR')
      have hq' : d.localEq₁ R' / d.localEq₀ R' = G₁ i / G₀ i * u⁻¹ := by rw [hq]; field_simp
      exact spanIn_pair_mul_unit hu' (by rw [inv_inv]; exact hu) (inv_ne_zero hu0) hq'
  · intro R hR f hf
    obtain ⟨e', -, he'R, he'⟩ := d.exists_generator_pull_β (Seeing.isLocalSubalgebra_of_mem_isVariety d.isVariety_joinBlowup hR.1) hR.2.1
    rw [he'] at hf
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
    refine ⟨R.mul_mem r.2 he'R, C, ?_⟩
    rw [d.joinIdeal_eq_spanIn (Seeing.isLocalSubalgebra_of_mem_isVariety d.isVariety_joinBlowup hR.1) hR.2.1 hR.2.2 he' C, Seeing.spanIn_spanIn_of_le le_rfl]
    have : (r • e') ^ C = (r ^ C) • e' ^ C := by rw [smul_pow]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))

end
end JoinDatum
end Foliation.Curves.GlobalStep
