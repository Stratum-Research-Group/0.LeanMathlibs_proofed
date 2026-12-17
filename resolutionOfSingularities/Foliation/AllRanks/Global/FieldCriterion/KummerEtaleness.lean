import Foliation.AllRanks.Global.FieldCriterion.DominationAndBlowupLemmas
import Foliation.AllRanks.Global.FieldCriterion.LocalizationAtPrimeLemmas

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness FieldCriterion Classical

section Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem kummerChart_awayE (K : IntermediateField k E) (C : Subalgebra k E) (hCK : ∀ a ∈ C, a ∈ K) {G0 : E}
    (hG : G0 ∈ C) (hG0 : G0 ≠ 0) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (hh : Fin t → E) (e : Fin t → ℕ) :
    KummerCharts.kummerChart K (InvariantIdeals.awayIn C G0) G m hh e = InvariantIdeals.awayIn (KummerCharts.kummerChart K C G m hh e) G0 := by
  apply le_antisymm
  · rintro x ⟨hxi, hxF⟩
    letI : Algebra C (InvariantIdeals.awayIn C G0) := (Subalgebra.inclusion (KummerCharts.le_awayIn C G0)).toRingHom.toAlgebra
    haveI := KummerCharts.awayIn_isLocalization C G0 hG hG0
    have : IsScalarTower C (InvariantIdeals.awayIn C G0) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hxi' : IsIntegral (InvariantIdeals.awayIn C G0) x := hxi
    obtain ⟨⟨s, hs⟩, hsx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Submonoid.powers (⟨G0, hG⟩ : C)) x hxi'
    obtain ⟨n, rfl⟩ := hs
    rw [Submonoid.smul_def, Algebra.smul_def] at hsx
    have hcoe : (algebraMap C E ((⟨G0, hG⟩ : C) ^ n)) = G0 ^ n := by simp
    rw [hcoe] at hsx
    have hmem : G0 ^ n * x ∈ KummerCharts.kummerChart K C G m hh e :=
      ⟨hsx, mul_mem (KummerCharts.mem_kummerField_of_mem K G m hh e (pow_mem (hCK G0 hG) n)) hxF⟩
    have hx : x = (G0 ^ n * x) * (G0⁻¹) ^ n := by
      rw [inv_pow]; field_simp
    rw [hx]
    exact mul_mem (KummerCharts.le_awayIn _ G0 hmem) (pow_mem (KummerCharts.inv_mem_awayIn _ G0) n)
  · refine awayIn_le_of_le_of_inv_mem ?_ ?_
    · rintro x ⟨hxi, hxF⟩
      exact ⟨KummerCharts.isIntegral_mono_subalgebra (KummerCharts.le_awayIn C G0) hxi, hxF⟩
    · refine ⟨?_, ?_⟩
      · show IsIntegral (InvariantIdeals.awayIn C G0) G0⁻¹
        exact isIntegral_algebraMap (R := InvariantIdeals.awayIn C G0) (A := E) (x := ⟨G0⁻¹, KummerCharts.inv_mem_awayIn C G0⟩)
      · exact KummerCharts.mem_kummerField_of_mem K G m hh e (inv_mem (hCK G0 hG))

theorem awayE_unit_pow_mul (D : Subalgebra k E) {u g : E} (hu : u ∈ D) (hui : u⁻¹ ∈ D) (hu0 : u ≠ 0)
    (hg0 : g ≠ 0) (n : ℕ) : InvariantIdeals.awayIn D (u ^ n * g) = InvariantIdeals.awayIn D g := by
  apply le_antisymm
  · refine awayIn_le_of_le_of_inv_mem (KummerCharts.le_awayIn D g) ?_
    rw [mul_inv, ← inv_pow]
    exact mul_mem (KummerCharts.le_awayIn D g (pow_mem hui n)) (KummerCharts.inv_mem_awayIn D g)
  · refine awayIn_le_of_le_of_inv_mem (KummerCharts.le_awayIn D _) ?_
    have hx : g⁻¹ = u ^ n * (u ^ n * g)⁻¹ := by field_simp
    rw [hx]
    exact mul_mem (KummerCharts.le_awayIn D _ (pow_mem hu n)) (KummerCharts.inv_mem_awayIn D _)

theorem awayE_mul_eq_awayE_awayE (D : Subalgebra k E) {a b : E} (haD : a ∈ D) (hbD : b ∈ D) (ha : a ≠ 0) (hb : b ≠ 0) :
    InvariantIdeals.awayIn D (a * b) = InvariantIdeals.awayIn (InvariantIdeals.awayIn D a) b :=
  awayE_awayE_eq_awayE_mul D haD hbD ha hb

theorem isUnitIn_of_spanIn_eq_spanIn_one {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {a : K} (ha : a ≠ 0)
    (h : spanIn R {a} = spanIn R {1}) : IsUnitIn R a := by
  have h1 : (1 : K) ∈ spanIn R {a} := by
    rw [h]; exact Submodule.subset_span rfl
  have h2 : a ∈ spanIn R {1} := by
    rw [← h]; exact Submodule.subset_span rfl
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 h2
  refine ⟨?_, ha, ?_⟩
  · rw [← hs]; simp [Algebra.smul_def]
  · have : a⁻¹ = (r : K) := by
      rw [Algebra.smul_def] at hr
      have hr' : (r : K) * a = 1 := hr
      exact (eq_inv_of_mul_eq_one_left hr').symm
    rw [this]; exact r.2

theorem toEFamily_append {K : IntermediateField k E} {t1 t2 : ℕ} (h : Fin t1 → K) (m : Fin t2 → K) :
    toEFamily (Fin.append h m) = Fin.append (toEFamily h) (toEFamily m) := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · simp [toEFamily]
  · simp [toEFamily]

end Gen

section Main

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem isEtaleOverAt_kummerChart_over_om (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {A : Subalgebra k K} {h : Fin La.length → K} {A' : Subalgebra k K} {m : Fin Mb.length → K}
    (hTA : IsTrivializedAffine V La A h) (hA'c : IsAffineChart A') (hA'sub : spec A' ⊆ normalizedBlowup V af) (hAA' : A ≤ A')
    (hm : ∀ c', m c' ≠ 0 ∧ ∀ R ∈ spec A', Mb.divisor c' R = spanIn R {m c'})
    (Q : Ideal (frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m))) (hQ : Q.IsPrime)
    {R : Subalgebra k K} (hRY : R ∈ normalizedBlowup V af) (hlies : Stages.LiesOverPoint K _ Q R)
    {R₀ : Subalgebra k K} (hR₀V : R₀ ∈ V) (hd : Dominates R R₀) (hOm : R₀ ∈ invertibleLocus V af Mb) :
    Stages.IsEtaleOverAt (frameKummerChart ff A La h) (frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m)) (Stages.idealSet Q) := by
  have : IsAlgClosed k := h0.1
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hLi : IsFrameList ff V La := hD.1.1
  have hVo : ff.IsFrameOpen V := hLi.1
  have hVv : IsNormalVariety V := isNormalVariety_of_isFrameOpen' K F X π ff hVo ⟨R₀, hR₀V⟩
  have hβ : IsCoherentIdeal ff.model ff.β := frameReducedIdealIsIdeal_holds k E K F X π h0 ff
  have hYo : ff.IsFrameOpen (normalizedBlowup V af) := isFrameOpen_nbl ff hβ hVo hD.2.1 hD.2.2.1
  have hYv : IsNormalVariety (normalizedBlowup V af) := isNormalVariety_of_isFrameOpen' K F X π ff hYo ⟨R, hRY⟩

  have hR₀Y : R₀ ∈ normalizedBlowup V af := by
    obtain ⟨g0, -, hg0⟩ := hOm.2.1
    exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).of_princ hVv hD.2.1 hR₀V).2 ⟨g0, hg0⟩
  have hlies0 : Stages.LiesOverPoint K (frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m)) Q R₀ := dominates_trans_of_dominates hlies (dominates_toE_toE K hd)

  have hA'B : Statement.mapToExtension K A' ≤ (frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m)) := KummerCharts.le_kummerChart K (Statement.mapToExtension K A') _ _ _ _ (mem_of_mem_toE K A')
  obtain ⟨p₁, hp₁, hl1⟩ := exists_liesOver_localizationAt_of_toE_le K hA'B hQ
  have hEq1 : Desingularization.LogRegularModels.localizationAt A' p₁ = R₀ :=
    eq_of_liesOver_of_liesOver K (normalizedBlowup V af) hYv _ (hA'sub ⟨p₁, hp₁, rfl⟩) R₀ hR₀Y (frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m)) Q hQ hl1 hlies0
  have hR₀A' : R₀ ∈ spec A' := ⟨p₁, hp₁, hEq1.symm⟩
  have hAB : Statement.mapToExtension K A ≤ (frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m)) := (Subalgebra.map_mono hAA').trans hA'B
  obtain ⟨p₂, hp₂, hl2⟩ := exists_liesOver_localizationAt_of_toE_le K hAB hQ
  have hEq2 : Desingularization.LogRegularModels.localizationAt A p₂ = R₀ :=
    eq_of_liesOver_of_liesOver K V hVv _ (hTA.2.1 ⟨p₂, hp₂, rfl⟩) R₀ hR₀V (frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m)) Q hQ hl2 hlies0
  have hR₀A : R₀ ∈ spec A := ⟨p₂, hp₂, hEq2.symm⟩

  have hmU : ∀ c', IsUnitIn R₀ (m c') := by
    intro c'
    have hz : IsDivisorZeroAt (Mb.divisor c') R₀ := hOm.2.2 R₀ hR₀Y (dominates_self R₀) c'
    have he : Mb.divisor c' R₀ = spanIn R₀ {m c'} := (hm c').2 R₀ hR₀A'
    exact isUnitIn_of_spanIn_eq_spanIn_one (hm c').1 (he.symm.trans hz)

  have hTfin : (Set.range m ∪ Set.range (fun c' => (m c')⁻¹)).Finite :=
    (Set.finite_range m).union (Set.finite_range _)
  have hTsub : Set.range m ∪ Set.range (fun c' => (m c')⁻¹) ⊆ (R₀ : Set K) := by
    rintro x (⟨c', rfl⟩ | ⟨c', rfl⟩)
    · exact (hmU c').1
    · exact (hmU c').2.2
  obtain ⟨g₁, hg₁, hu₁, hT₁⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_isUnitIn_subset_away k hR₀A' hTfin hTsub
  have hg₁0 : g₁ ≠ 0 := hu₁.2.1
  have hA''c := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k hA'c hg₁ hg₁0
  have hR₀A'' : R₀ ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away A' g₁) := by rw [hA''c.2]; exact ⟨hR₀A', hu₁⟩
  obtain ⟨f, hf, g, hg, huf, hug, hfg⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_away_eq_away_of_mem_spec k hTA.1 hA''c.1 hR₀A hR₀A''
  have hf0 : f ≠ 0 := huf.2.1
  have hg0 : g ≠ 0 := hug.2.1
  obtain ⟨n, hn⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_away_iff k hg₁ hg₁0).1 hg
  set a := g₁ ^ n * g with hadef
  have ha0 : a ≠ 0 := mul_ne_zero (pow_ne_zero _ hg₁0) hg0
  set Gb := g₁ * a with hGbdef
  have hGbA' : Gb ∈ A' := mul_mem hg₁ hn
  have hGbU : IsUnitIn R₀ Gb := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_mul hu₁ (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_mul (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_pow hu₁ n) hug)

  have hkey : InvariantIdeals.awayIn (Statement.mapToExtension K A') (Gb : E) = Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f) := by
    have hg₁E : ((g₁ : K) : E) ∈ Statement.mapToExtension K A' := coe_mem_toE_of_mem hg₁
    have hg₁E0 : ((g₁ : K) : E) ≠ 0 := fun h' => hg₁0 (by exact_mod_cast h')
    have haE : ((a : K) : E) ∈ Statement.mapToExtension K A' := coe_mem_toE_of_mem hn
    have haE0 : ((a : K) : E) ≠ 0 := fun h' => ha0 (by exact_mod_cast h')
    have hgE0 : ((g : K) : E) ≠ 0 := fun h' => hg0 (by exact_mod_cast h')
    rw [hfg, toE_away_eq_awayE_toE, toE_away_eq_awayE_toE, hGbdef]
    push_cast
    rw [awayE_mul_eq_awayE_awayE (Statement.mapToExtension K A') hg₁E haE hg₁E0 haE0, hadef]
    push_cast
    exact awayE_unit_pow_mul _ (KummerCharts.le_awayIn _ _ hg₁E) (KummerCharts.inv_mem_awayIn _ _) hg₁E0 hgE0 n

  have hKDA := hKD h0 ff V La A h hLi hTA
  have hAle : A ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A f := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hle : Statement.mapToExtension K A ≤ Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f) := Subalgebra.map_mono hAle
  have hchf : IsAffineChart (Desingularization.SemistableReduction.BirationalAlgebra.away A f) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).away_chart hTA.1 hf hf0).1
  have hKDf := (KummerCharts.kummerChartBaseChangeOpen K (Statement.mapToExtension K A) (InvariantIdeals.boundaryIdeal (Statement.mapToExtension K A) (piGens K X π A)) (toEFamily ff.equations) ff.rootDegree
    (toEFamily h) La.order hKDA (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) hle (mem_of_mem_toE K _) (hchf.1.map _)
    (fun P hP => localizationAt_away_eq hf hf0 hle P hP)).1

  have hroots : KummerCharts.kummerRoots (toEFamily ff.equations) ff.rootDegree (toEFamily (Fin.append h m)) (listOnBlowup V La Mb).order =
      KummerCharts.kummerRoots (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order ∪ {x | ∃ c', x ^ Mb.order c' = toEFamily m c'} := by
    rw [toEFamily_append]; exact KummerCharts.kummerRoots_append _ _ _ _ _ _
  have hMbe : ∀ c', 0 < Mb.order c' := fun c' => (hD.2.2.2.1.2 c').2.2
  have hS : {x : E | ∃ c', x ^ Mb.order c' = toEFamily m c'}.Finite := by
    refine (KummerCharts.kummerRoots_finite K (toEFamily ff.equations) ff.rootDegree (toEFamily m) Mb.order (fun i => (ff.equations i).2) (fun a => (m a).2)
      hKDf.rootDegree_pos hMbe).subset ?_
    intro x hx; exact Or.inr hx
  have hmf : ∀ c', m c' ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A f ∧ (m c')⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A f := by
    intro c'
    have hsub : Desingularization.SemistableReduction.BirationalAlgebra.away A' g₁ ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A f := by
      rw [hfg]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
    exact ⟨hsub (hT₁ (Or.inl ⟨c', rfl⟩)), hsub (hT₁ (Or.inr ⟨c', rfl⟩))⟩
  have hSu : ∀ x ∈ {x : E | ∃ c', x ^ Mb.order c' = toEFamily m c'}, ∃ n, 0 < n ∧ ∃ u ∈ Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f),
      u⁻¹ ∈ Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f) ∧ u ≠ 0 ∧ x ^ n = u := by
    rintro x ⟨c', hx⟩
    refine ⟨Mb.order c', hMbe c', toEFamily m c', coe_mem_toE_of_mem (hmf c').1, ?_, ?_, hx⟩
    · have hinv : (toEFamily m c')⁻¹ = (((m c')⁻¹ : K) : E) := (map_inv₀ K.val (m c')).symm
      rw [hinv]; exact coe_mem_toE_of_mem (hmf c').2
    · intro h'
      exact (hm c').1 (by
        have : ((m c' : K) : E) = 0 := h'
        exact_mod_cast this)
  obtain ⟨hle2, hfe⟩ := KummerCharts.isFiniteEtaleOver_kummerChart_adjoin_roots_of_units K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) _ (toEFamily ff.equations) ff.rootDegree (toEFamily h)
    La.order (toEFamily (Fin.append h m)) (listOnBlowup V La Mb).order hKDf _ hS hroots hSu
  have hfE0 : ((f : K) : E) ≠ 0 := fun h' => hf0 (by exact_mod_cast h')
  have hGbE0 : ((Gb : K) : E) ≠ 0 := fun h' => hGbU.2.1 (by exact_mod_cast h')
  have hA1 : InvariantIdeals.awayIn (frameKummerChart ff A La h) ((f : K) : E) =
      KummerCharts.kummerChart K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order := by
    rw [toE_away_eq_awayE_toE]
    exact (kummerChart_awayE K (Statement.mapToExtension K A) (mem_of_mem_toE K A) (coe_mem_toE_of_mem hf) hfE0 _ _ _ _).symm
  have hB1 : InvariantIdeals.awayIn (frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m)) ((Gb : K) : E) =
      KummerCharts.kummerChart K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) (toEFamily ff.equations) ff.rootDegree (toEFamily (Fin.append h m)) (listOnBlowup V La Mb).order := by
    rw [← hkey]
    exact (kummerChart_awayE K (Statement.mapToExtension K A') (mem_of_mem_toE K A') (coe_mem_toE_of_mem hGbA') hGbE0 _ _ _ _).symm
  have e1 : InvariantIdeals.IsEtaleOver (frameKummerChart ff A La h) (InvariantIdeals.awayIn (frameKummerChart ff A La h) ((f : K) : E)) :=
    isEtaleOver_awayIn_self _ (KummerCharts.le_kummerChart K _ _ _ _ _ (mem_of_mem_toE K A) (coe_mem_toE_of_mem hf)) hfE0
  rw [hA1] at e1
  have e3 := isEtaleOver_trans e1 ⟨hle2, hfe.2⟩
  rw [← hB1] at e3
  refine ⟨?_, ((Gb : K) : E), hA'B (coe_mem_toE_of_mem hGbA'), ?_, ?_⟩
  · rintro x ⟨hxi, hxF⟩
    exact ⟨KummerCharts.isIntegral_mono_subalgebra (Subalgebra.map_mono hAA') hxi,
      KummerCharts.kummerField_mono K _ _ _ _ _ _ (fun y hy => (Set.ext_iff.1 hroots y).2 (Or.inl hy)) x hxF⟩
  · intro hmem
    exact ((mem_idealSet_iff_mem_nonUnits_of_liesOver' K hQ hlies0 hGbU.1 (hA'B (coe_mem_toE_of_mem hGbA'))).1 hmem).2 hGbU
  · obtain ⟨hh, he⟩ := e3
    exact ⟨hh, he⟩

theorem nonEtaleLocus_notMem_om_of_isKummerChartSystem (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {CS : Stages.ChartSystem k E K} (hK : IsKummerChartSystem K F X π ff V La af Mb CS) :
    ∀ R ∈ Stages.nonEtaleLocus K CS (normalizedBlowup V af), ∀ R₀ ∈ V, Dominates R R₀ → R₀ ∉ invertibleLocus V af Mb := by
  rintro R ⟨hRY, c, Q, hQ, hlies, hnet⟩ R₀ hR₀V hd hOm
  obtain ⟨A, h, A', m, hTA, -, hA'c, hA'sub, hAA', hm, -, hAc, hBc⟩ := hK c
  revert Q
  rw [hAc, hBc]
  intro Q hQ hlies hnet
  exact hnet (isEtaleOverAt_kummerChart_over_om K F X π h0 hKD ff hD hTA hA'c hA'sub hAA' hm Q hQ hRY hlies hR₀V hd hOm)

theorem nEOver_of_isKummerChartSystem_of_trivializedAffineKummerData (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {CS : Stages.ChartSystem k E K} (hK : IsKummerChartSystem K F X π ff V La af Mb CS) :
    ∀ R ∈ Stages.nonEtaleLocus K CS (normalizedBlowup V af), ∀ R₀ ∈ V, Dominates R R₀ → R₀ ∉ invertibleLocus V af Mb ∧ ff.IsOverResidualLocus R₀ := by
  have : IsAlgClosed k := h0.1
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hNE := nonEtaleLocus_notMem_om_of_isKummerChartSystem K F X π h0 hKD ff hD hK
  intro R hR R₀ hR₀ hd
  refine ⟨hNE R hR R₀ hR₀ hd, ?_⟩
  by_contra hnot
  apply hNE R hR R₀ hR₀ hd
  refine ⟨hR₀, ⟨1, one_ne_zero, spanIn_one_of_not_overB K F X π ff hD.1.1.1 hD.2.1 hD.2.2.1 hR₀ hnot⟩, ?_⟩
  intro R' hR' hd' c
  exact ((hD.2.2.2.1.2 c).2.1) R' hR' (not_overB_of_dominates' K F X π ff hd' hnot)

end Main

end Foliation.AllRanks.Global.FieldCriterion
