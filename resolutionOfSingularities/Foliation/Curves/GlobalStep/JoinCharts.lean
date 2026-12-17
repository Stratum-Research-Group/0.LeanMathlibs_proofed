import Foliation.Curves.GlobalStep.JoinIdeal

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section helpers
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_normalize_self (B : Subalgebra k K) : B ≤ normalization B := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral B x
  have : x = algebraMap B K ⟨x, hx⟩ := rfl
  rw [this]
  exact isIntegral_algebraMap

theorem normalize_le_normal_of_perfectBaseField [Desingularization.PerfectBaseField k] {S R : Subalgebra k K} (hSR : S ≤ R) (hR : IsNormal R) : normalization S ≤ R := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  unfold normalization
  rw [Algebra.adjoin_le_iff]
  intro y hy
  apply hR
  rw [hb.normal_val]
  intro O hO hRO
  exact (hb.normal_val.1 hy) O hO (le_trans hSR hRO)

theorem mem_of_dominates_of_inv_mem {R' R''' : Subalgebra k K} (hd : Dominates R' R''') {y : K} (hy0 : y ≠ 0) (hyR' : y ∈ R')
    (h : y ∈ R''' ∨ y⁻¹ ∈ R''') : y ∈ R''' := by
  rcases h with h | h
  · exact h
  · by_cases hu : IsUnitIn R''' y⁻¹
    · have := hu.2.2; rwa [inv_inv] at this
    · have hN : y⁻¹ ∈ nonUnits R''' := ⟨h, hu⟩
      exfalso
      exact (hd.2 hN).2 ⟨hd.1 h, inv_ne_zero hy0, by rw [inv_inv]; exact hyR'⟩

end helpers

namespace JoinDatum
section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (d : JoinDatum k K)

theorem joinIdealBlowup_dominates_joinOpen {C : ℕ} {R'' : Subalgebra k K} (h : R'' ∈ d.joinIdealBlowup C) : ∃ R ∈ d.joinOpen, Dominates R'' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R, hR, hd⟩

theorem isLocalSubalgebra_of_mem_joinIdealBlowup {C : ℕ} {R'' : Subalgebra k K} (h : R'' ∈ d.joinIdealBlowup C) : IsLocalSubalgebra R'' := by
  obtain ⟨-, -, -, -, -, A, -, hA, -⟩ := h
  exact ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hA).1

theorem joinIdealBlowup_dominates_V₀ {C : ℕ} {R'' : Subalgebra k K} (h : R'' ∈ d.joinIdealBlowup C) : ∃ R₀ ∈ d.V₀, Dominates R'' R₀ := by
  obtain ⟨R, hR, hd⟩ := d.joinIdealBlowup_dominates_joinOpen h
  obtain ⟨R₀, hR₀, hd₀⟩ := hR.2.1
  exact ⟨R₀, hR₀, Seeing.dominates_trans hd hd₀⟩

theorem joinIdealBlowup_dominates_V₁ {C : ℕ} {R'' : Subalgebra k K} (h : R'' ∈ d.joinIdealBlowup C) : ∃ R₁ ∈ d.V₁, Dominates R'' R₁ := by
  obtain ⟨R, hR, hd⟩ := d.joinIdealBlowup_dominates_joinOpen h
  obtain ⟨R₁, hR₁, hd₁⟩ := hR.2.2
  exact ⟨R₁, hR₁, Seeing.dominates_trans hd hd₁⟩

theorem pointBelow₀_of_dominates {R S : Subalgebra k K} (hS : IsLocalSubalgebra S) (h : ∃ R₀ ∈ d.V₀, Dominates R R₀) (hd : Dominates S R) :
    d.pointBelow₀ R = d.pointBelow₀ S := by
  have hsp := d.pointBelow₀_spec h
  exact d.eq_pointBelow₀ hS ⟨d.pointBelow₀ R, hsp.1, Seeing.dominates_trans hd hsp.2⟩ (d.V₀_subset_blowup₀ hsp.1) (Seeing.dominates_trans hd hsp.2)

theorem localEq₀_of_dominates {R S : Subalgebra k K} (hS : IsLocalSubalgebra S) (h : ∃ R₀ ∈ d.V₀, Dominates R R₀) (hd : Dominates S R) :
    d.localEq₀ R = d.localEq₀ S := d.localEq₀_congr (d.pointBelow₀_of_dominates hS h hd)

theorem localEq₁_of_dominates {R S : Subalgebra k K} (hS : IsLocalSubalgebra S) (h : ∃ R₁ ∈ d.V₁, Dominates R R₁) (hd : Dominates S R) :
    d.localEq₁ R = d.localEq₁ S := d.swap.localEq₀_of_dominates hS h hd

theorem localEq_div_mem_or_div_mem {C : ℕ} {R'' : Subalgebra k K} (h : R'' ∈ d.joinIdealBlowup C) :
    d.localEq₁ R'' / d.localEq₀ R'' ∈ R'' ∨ d.localEq₀ R'' / d.localEq₁ R'' ∈ R'' := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨R, hR, j, hj, hj0, A, hA, hR''A, hd⟩ := h
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety d.isVariety_joinBlowup (d.joinOpen_subset hR)
  have hR''l : IsLocalSubalgebra R'' := (hb.spec_iff.1 hR''A).1
  have hAR'' : A ≤ R'' := (hb.spec_iff.1 hR''A).2.1
  obtain ⟨e, he0, -, he⟩ := d.exists_generator_pull_β hRl hR.2.1
  have hmm := d.joinIdeal_eq_spanIn hRl hR.2.1 hR.2.2 he C
  rw [← d.localEq₀_of_dominates hR''l hR.2.1 hd, ← d.localEq₁_of_dominates hR''l hR.2.2 hd]
  have hg0 : d.localEq₀ R ≠ 0 := d.localEq₀_ne_zero hR.2.1
  have hg1 : d.localEq₁ R ≠ 0 := d.swap.localEq₀_ne_zero hR.2.2
  set q := d.localEq₁ R / d.localEq₀ R with hq
  have hq0 : q ≠ 0 := div_ne_zero hg1 hg0
  have heC : e ^ C ≠ 0 := pow_ne_zero _ he0
  have hdivA : ∀ f ∈ d.joinIdeal C R, f / j ∈ R'' := by
    intro f hf
    apply hAR''
    rw [hA]
    apply le_normalize_self
    exact Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)
  have hm1 : e ^ C ∈ d.joinIdeal C R := by
    rw [hmm]; exact Submodule.subset_span (Set.mem_insert _ _)
  have hm2 : e ^ C * q ∈ d.joinIdeal C R := by
    rw [hmm]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hu1 := hdivA _ hm1
  have hu2 := hdivA _ hm2
  rw [hmm] at hj
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hj
  simp only [Subalgebra.smul_def, smul_eq_mul] at hab
  have hsum : (a : K) * (e ^ C / j) + (b : K) * (e ^ C * q / j) = 1 := by
    have e0 : (a : K) * (e ^ C / j) + (b : K) * (e ^ C * q / j) = ((a : K) * e ^ C + (b : K) * (e ^ C * q)) / j := by ring
    rw [e0, hab, div_self hj0]
  have hx : (a : K) * (e ^ C / j) ∈ R'' := R''.mul_mem (hd.1 a.2) hu1
  rcases hR''l _ hx with hu | hu
  · left
    have hinv : (e ^ C / j)⁻¹ ∈ R'' := by
      have e1 : (e ^ C / j)⁻¹ = (a : K) * ((a : K) * (e ^ C / j))⁻¹ := by
        have ha0 : (a : K) ≠ 0 := by intro h0; apply hu.2.1; rw [h0, zero_mul]
        field_simp
      rw [e1]; exact R''.mul_mem (hd.1 a.2) hu.2.2
    have e2 : q = (e ^ C * q / j) * (e ^ C / j)⁻¹ := by field_simp
    rw [e2]; exact R''.mul_mem hu2 hinv
  · right
    have e3 : (1 : K) - (a : K) * (e ^ C / j) = (b : K) * (e ^ C * q / j) := by rw [← hsum]; ring
    rw [e3] at hu
    have hinv : (e ^ C * q / j)⁻¹ ∈ R'' := by
      have e1 : (e ^ C * q / j)⁻¹ = (b : K) * ((b : K) * (e ^ C * q / j))⁻¹ := by
        have hb0 : (b : K) ≠ 0 := by intro h0; apply hu.2.1; rw [h0, zero_mul]
        field_simp
      rw [e1]; exact R''.mul_mem (hd.1 b.2) hu.2.2
    have e2 : d.localEq₀ R / d.localEq₁ R = (e ^ C / j) * (e ^ C * q / j)⁻¹ := by rw [hq]; field_simp
    rw [e2]; exact R''.mul_mem hu1 hinv

theorem mem_joinIdealBlowup_of_mem_spec_normalize {C : ℕ} (hI : IsCoherentIdeal d.joinOpen (d.joinIdeal C)) {A₀ A₁ : Subalgebra k K} (hA₀ : IsAffineChart A₀)
    (hA₀V : spec A₀ ⊆ d.V₀) {G₀ : K} (hG₀ : ∀ R ∈ spec A₀, IsDeltaLocalEquation d.D d.X d.blowup₀ d.m R G₀) (hA₁ : IsAffineChart A₁)
    (hA₁V : spec A₁ ⊆ d.V₁) {G₁ : K} (hG₁ : ∀ R ∈ spec A₁, IsDeltaLocalEquation d.D d.X d.blowup₁ d.m R G₁) {x : K}
    (hx : x = G₁ / G₀ ∨ x = G₀ / G₁) :
    ∀ R' ∈ spec (normalization (Algebra.adjoin k ((A₀ : Set K) ∪ (A₁ : Set K) ∪ {x}))), R' ∈ d.joinIdealBlowup C := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  intro R' hR'
  set S := Algebra.adjoin k ((A₀ : Set K) ∪ (A₁ : Set K) ∪ {x}) with hS

  have hSfg : S.FG := by
    have e : S = A₀ ⊔ A₁ ⊔ Algebra.adjoin k {x} := by
      rw [hS, Algebra.adjoin_union, Algebra.adjoin_union, Algebra.adjoin_eq, Algebra.adjoin_eq]
    rw [e]
    exact (hA₀.1.sup hA₁.1).sup ⟨{x}, by rw [Finset.coe_singleton]⟩
  have hA₀S : A₀ ≤ S := fun y hy => Algebra.subset_adjoin (Or.inl (Or.inl hy))
  have hA₁S : A₁ ≤ S := fun y hy => Algebra.subset_adjoin (Or.inl (Or.inr hy))
  have hxS : x ∈ S := Algebra.subset_adjoin (Or.inr rfl)
  have hSfrac : SpansFractionField S := by
    intro y
    obtain ⟨a, ha, c, hc, hc0, rfl⟩ := hA₀.2.1 y
    exact ⟨a, hA₀S ha, c, hA₀S hc, hc0, rfl⟩
  have hB : IsAffineChart (normalization S) := ((ChartProperties.normalizationFinite k) hSfg hSfrac).1
  obtain ⟨hR'l, hBR'⟩ := hb.spec_iff.1 hR'
  have hR'pt : IsPoint R' := ⟨_, hB, hR'⟩
  obtain ⟨-, hR'norm, -⟩ := hb.pt hR'pt
  have hSR' : S ≤ R' := le_trans (le_normalize_self S) hBR'.1
  have hxR' : x ∈ R' := hSR' hxS

  obtain ⟨R₀, ⟨hR₀A, hd₀⟩, -⟩ := hb.centre hR'l (le_trans hA₀S hSR')
  obtain ⟨R₁, ⟨hR₁A, hd₁⟩, -⟩ := hb.centre hR'l (le_trans hA₁S hSR')
  have hR₀V := hA₀V hR₀A
  have hR₁V := hA₁V hR₁A
  have hR₀W : R₀ ∈ d.blowup₀ := d.V₀_subset_blowup₀ hR₀V
  have hR₁W : R₁ ∈ d.blowup₁ := d.swap.V₀_subset_blowup₀ hR₁V
  have hR₀l : IsLocalSubalgebra R₀ := Seeing.isLocalSubalgebra_of_mem_isVariety d.isVariety_blowup₀ hR₀W
  have hR₁l : IsLocalSubalgebra R₁ := Seeing.isLocalSubalgebra_of_mem_isVariety d.swap.isVariety_blowup₀ hR₁W

  obtain ⟨RW, hRW, hdW⟩ := d.over_blowup₀ R₀ hR₀W
  obtain ⟨RW', hRW', hdW'⟩ := d.swap.over_blowup₀ R₁ hR₁W
  have hWW : RW' = RW := (ChartProperties.normalVarietyProperties k).dom_eq d.isVariety_W hRW' hRW hR'l (Seeing.dominates_trans hd₁ hdW')
    (Seeing.dominates_trans hd₀ hdW)

  have hpJ : IsCoherentIdeal d.blowup₀ (pullback d.W d.J₁) :=
    ((ChartProperties.idealSheafAxioms k).pull_idl d.isVariety_W (Seeing.isOpenIn_self d.isVariety_blowup₀) d.over_blowup₀ d.isFrameSupportedIdeal_J₁.1).1
  obtain ⟨g, hg⟩ : IsPrincipalAt (pullback d.W d.J₁) R₁ := ((ChartProperties.normalizedBlowupChartDescription k).var d.isVariety_W d.isFrameSupportedIdeal_J₁.1).2.2.1 R₁ hR₁W
  have hprinc : ∃ g, spanIn R' (pullback d.W d.J₁ R₀) = spanIn R' {g} := by
    refine ⟨g, ?_⟩
    rw [Seeing.pull_eq_spanIn d.isVariety_W _ hRW hR₀l hdW, Seeing.spanIn_spanIn_of_le hd₀.1, ← hWW,
      ← Seeing.spanIn_spanIn_of_le hd₁.1 (d.J₁ RW'), ← Seeing.pull_eq_spanIn d.isVariety_W _ hRW' hR₁l hdW', hg,
      Seeing.spanIn_spanIn_of_le hd₁.1]
  obtain ⟨Rv, hRvWv', hdv⟩ := (ChartProperties.normalizedBlowupChartDescription k).up d.isVariety_blowup₀ hpJ hR₀W hR'l hR'norm hd₀ hprinc
  have hRvWv : Rv ∈ d.joinBlowup := by rw [d.joinBlowup_eq_nbl_blowup₀]; exact hRvWv'
  have hRvl : IsLocalSubalgebra Rv := Seeing.isLocalSubalgebra_of_mem_isVariety d.isVariety_joinBlowup hRvWv
  obtain ⟨P₀, hP₀, hdP₀⟩ := d.over_joinBlowup_blowup₀ Rv hRvWv
  have hP₀eq : P₀ = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq d.isVariety_blowup₀ hP₀ hR₀W hR'l (Seeing.dominates_trans hdv hdP₀) hd₀
  obtain ⟨P₁, hP₁, hdP₁⟩ := d.over_joinBlowup_blowup₁ Rv hRvWv
  have hP₁eq : P₁ = R₁ := (ChartProperties.normalVarietyProperties k).dom_eq d.swap.isVariety_blowup₀ hP₁ hR₁W hR'l (Seeing.dominates_trans hdv hdP₁) hd₁
  rw [hP₀eq] at hdP₀
  rw [hP₁eq] at hdP₁
  have h₀v : ∃ R ∈ d.V₀, Dominates Rv R := ⟨R₀, hR₀V, hdP₀⟩
  have h₁v : ∃ R ∈ d.V₁, Dominates Rv R := ⟨R₁, hR₁V, hdP₁⟩
  have hRvVv : Rv ∈ d.joinOpen := ⟨hRvWv, h₀v, h₁v⟩

  have hr0 : d.pointBelow₀ Rv = R₀ := (d.eq_pointBelow₀ hRvl h₀v hR₀W hdP₀).symm
  have hr1 : d.swap.pointBelow₀ Rv = R₁ := (d.swap.eq_pointBelow₀ hRvl h₁v hR₁W hdP₁).symm
  have hg0 := d.localEq₀_spec h₀v
  rw [hr0] at hg0
  have hg1 := d.swap.localEq₀_spec h₁v
  rw [hr1] at hg1
  obtain ⟨u0a, u0b⟩ := d.div_mem_of_isDeltaLocalEquation_blowup₀ hR₀W hg0 (hG₀ R₀ hR₀A)
  obtain ⟨u1a, u1b⟩ := d.swap.div_mem_of_isDeltaLocalEquation_blowup₀ hR₁W hg1 (hG₁ R₁ hR₁A)
  have hG₀0 : G₀ ≠ 0 := (hG₀ R₀ hR₀A).1
  have hG₁0 : G₁ ≠ 0 := (hG₁ R₁ hR₁A).1
  have hg00 : d.localEq₀ Rv ≠ 0 := hg0.1
  have hg10 : d.localEq₁ Rv ≠ 0 := hg1.1
  set q := d.localEq₁ Rv / d.localEq₀ Rv with hq
  set u := (d.localEq₁ Rv / G₁) * (G₀ / d.localEq₀ Rv) with hu
  have hmemU : ∀ T : Subalgebra k K, R₀ ≤ T → R₁ ≤ T → u ∈ T ∧ u⁻¹ ∈ T := by
    intro T h0 h1
    refine ⟨T.mul_mem (h1 u1a) (h0 u0b), ?_⟩
    have e : u⁻¹ = (G₁ / d.localEq₁ Rv) * (d.localEq₀ Rv / G₀) := by rw [hu]; field_simp
    rw [e]; exact T.mul_mem (h1 u1b) (h0 u0a)
  have hqx : q = (G₁ / G₀) * u := by rw [hq, hu]; field_simp
  have hqix : q⁻¹ = (G₀ / G₁) * u⁻¹ := by rw [hqx]; field_simp

  obtain ⟨e, he0, -, he⟩ := d.exists_generator_pull_β hRvl h₀v
  have hmm := d.joinIdeal_eq_spanIn hRvl h₀v h₁v he C
  have hprinc2 : ∃ g, spanIn R' (d.joinIdeal C Rv) = spanIn R' {g} := by
    rw [hmm, Seeing.spanIn_spanIn_of_le hdv.1]
    rcases hx with rfl | rfl
    · refine ⟨e ^ C, ?_⟩
      have hqR : q ∈ R' := by rw [hqx]; exact R'.mul_mem hxR' (hmemU R' hd₀.1 hd₁.1).1
      have hmem : e ^ C * q ∈ Submodule.span R' {e ^ C} :=
        Submodule.mem_span_singleton.2 ⟨⟨q, hqR⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
      unfold spanIn
      rw [Set.pair_comm, Submodule.span_insert_eq_span hmem]
    · refine ⟨e ^ C * q, ?_⟩
      have hqR : q⁻¹ ∈ R' := by rw [hqix]; exact R'.mul_mem hxR' (hmemU R' hd₀.1 hd₁.1).2
      have hq0 : q ≠ 0 := div_ne_zero hg10 hg00
      have hmem : e ^ C ∈ Submodule.span R' {e ^ C * q} :=
        Submodule.mem_span_singleton.2 ⟨⟨q⁻¹, hqR⟩, by
          rw [Subalgebra.smul_def, smul_eq_mul]; show q⁻¹ * (e ^ C * q) = e ^ C; field_simp⟩
      unfold spanIn
      rw [Submodule.span_insert_eq_span hmem]

  have hVvar : IsNormalVariety d.joinOpen := (ChartProperties.normalVarietyProperties k).openVar K d.joinOpen d.joinBlowup d.isVariety_joinBlowup d.isOpenIn_joinOpen ⟨Rv, hRvVv⟩
  obtain ⟨R3, hR3, hd3⟩ := (ChartProperties.normalizedBlowupChartDescription k).up hVvar hI hRvVv hR'l hR'norm hdv hprinc2
  have hR3V : R3 ∈ d.joinIdealBlowup C := hR3
  have hV01var : IsNormalVariety (d.joinIdealBlowup C) := ((ChartProperties.normalizedBlowupChartDescription k).var hVvar hI).1
  have hR3pt := Seeing.isPoint_of_mem_isVariety hV01var hR3V
  obtain ⟨hR3l, hR3norm, -⟩ := hb.pt hR3pt
  obtain ⟨Rs, hRs, hdRs⟩ := d.joinIdealBlowup_dominates_joinOpen hR3V
  have hRs_eq : Rs = Rv :=
    (ChartProperties.normalVarietyProperties k).dom_eq d.isVariety_joinBlowup (d.joinOpen_subset hRs) hRvWv hR'l (Seeing.dominates_trans hd3 hdRs) hdv
  rw [hRs_eq] at hdRs
  have hR₀R3 : R₀ ≤ R3 := (Seeing.dominates_trans hdRs hdP₀).1
  have hR₁R3 : R₁ ≤ R3 := (Seeing.dominates_trans hdRs hdP₁).1
  have hU3 := hmemU R3 hR₀R3 hR₁R3
  have hdich := d.localEq_div_mem_or_div_mem hR3V
  rw [← d.localEq₀_of_dominates hR3l h₀v hdRs, ← d.localEq₁_of_dominates hR3l h₁v hdRs] at hdich
  have hqi : d.localEq₀ Rv / d.localEq₁ Rv = q⁻¹ := by rw [hq, inv_div]
  rw [hqi] at hdich
  have hx0 : x ≠ 0 := by rcases hx with rfl | rfl <;> exact div_ne_zero (by assumption) (by assumption)
  have hxR3 : x ∈ R3 := by
    apply mem_of_dominates_of_inv_mem hd3 hx0 hxR'
    rcases hx with rfl | rfl
    · rcases hdich with h | h
      · left
        have e : G₁ / G₀ = q * u⁻¹ := by
          rw [hqx]; have : u ≠ 0 := by rw [hu]; exact mul_ne_zero (div_ne_zero hg10 hG₁0) (div_ne_zero hG₀0 hg00)
          field_simp
        rw [e]; exact R3.mul_mem h hU3.2
      · right
        have e : (G₁ / G₀)⁻¹ = q⁻¹ * u := by
          rw [hqix]; have : u ≠ 0 := by rw [hu]; exact mul_ne_zero (div_ne_zero hg10 hG₁0) (div_ne_zero hG₀0 hg00)
          field_simp
        rw [e]; exact R3.mul_mem h hU3.1
    · rcases hdich with h | h
      · right
        have e : (G₀ / G₁)⁻¹ = q * u⁻¹ := by
          rw [hqx]; have : u ≠ 0 := by rw [hu]; exact mul_ne_zero (div_ne_zero hg10 hG₁0) (div_ne_zero hG₀0 hg00)
          field_simp
        rw [e]; exact R3.mul_mem h hU3.2
      · left
        have e : G₀ / G₁ = q⁻¹ * u := by
          rw [hqix]; have : u ≠ 0 := by rw [hu]; exact mul_ne_zero (div_ne_zero hg10 hG₁0) (div_ne_zero hG₀0 hg00)
          field_simp
        rw [e]; exact R3.mul_mem h hU3.1

  have hSR3 : S ≤ R3 := by
    rw [hS, Algebra.adjoin_le_iff]
    rintro y ((hy | hy) | hy)
    · exact hR₀R3 ((hb.spec_iff.1 hR₀A).2.1 hy)
    · exact hR₁R3 ((hb.spec_iff.1 hR₁A).2.1 hy)
    · rw [hy]; exact hxR3
  have hBR3 := normalize_le_normal_of_perfectBaseField hSR3 hR3norm
  obtain ⟨Q, ⟨hQB, hdQ⟩, -⟩ := hb.centre hR3l hBR3
  have hQ : Q = R' := (ChartProperties.normalVarietyProperties k).dom_eq ((ChartProperties.normalVarietyProperties k).spec_var hB) hQB hR' hR'l (Seeing.dominates_trans hd3 hdQ)
    (Seeing.dominates_refl R')
  have hRR : R' = R3 := le_antisymm (hQ ▸ hdQ.1) hd3.1
  rw [hRR]; exact hR3V

end
end JoinDatum
end Foliation.Curves.GlobalStep
