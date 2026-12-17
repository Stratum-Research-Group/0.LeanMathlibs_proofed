import Foliation.AllRanks.Global.FieldCriterion.BlowupKummerCoverReduction
import Foliation.AllRanks.Global.FieldCriterion.TowerClaimBaseCase

noncomputable section

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness FieldCriterion Classical

section Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isUnitIn_div_of_span_eq {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : spanIn R {a} = spanIn R {b}) : IsUnitIn R (b / a) := by
  have h1 : b ∈ spanIn R {a} := by rw [h]; exact Submodule.subset_span rfl
  have h2 : a ∈ spanIn R {b} := by rw [← h]; exact Submodule.subset_span rfl
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 h2
  rw [Algebra.smul_def] at hr hs
  have hr' : (r : K) * a = b := hr
  have hs' : (s : K) * b = a := hs
  refine ⟨?_, div_ne_zero hb ha, ?_⟩
  · have : b / a = (r : K) := by rw [← hr']; field_simp
    rw [this]; exact r.2
  · have : (b / a)⁻¹ = (s : K) := by rw [inv_div, ← hs']; field_simp
    rw [this]; exact s.2

theorem kummerChart_mono_base (K : IntermediateField k E) {A A' : Subalgebra k E} (h : A ≤ A') {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (hh : Fin t → E) (e : Fin t → ℕ) :
    KummerCharts.kummerChart K A G m hh e ≤ KummerCharts.kummerChart K A' G m hh e := by
  rintro x ⟨hxi, hxF⟩
  exact ⟨KummerCharts.isIntegral_mono_subalgebra h hxi, hxF⟩

end Gen

section Main

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem frameKummerChart_isEtaleOverAt_normE_adjoin_union (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (ff : FrameData K F X π)
    {W : Model k K} {L : DivisorList k K} (hL : IsFrameList ff W L)
    {A1 A2 : Subalgebra k K} {h1 h2 : Fin L.length → K} (hT1 : IsTrivializedAffine W L A1 h1) (hT2 : IsTrivializedAffine W L A2 h2)
    (S : Set E) (hS : S = (frameKummerChart ff A1 L h1 : Set E) ∪ (frameKummerChart ff A2 L h2 : Set E))
    (P : Ideal (Stages.normE (Algebra.adjoin k S))) (hP : P.IsPrime) :
    Stages.IsEtaleOverAt (frameKummerChart ff A1 L h1) (Stages.normE (Algebra.adjoin k S)) (Stages.idealSet P) := by
  have : IsAlgClosed k := h0.1
  have : CharZero k := h0.2.1
  have : IsAlgClosed E := h0.2.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  set C1 := frameKummerChart ff A1 L h1 with hC1def
  set C2 := frameKummerChart ff A2 L h2 with hC2def
  have hC1C0 : C1 ≤ (Algebra.adjoin k S) := fun x hx => Algebra.subset_adjoin (by rw [hS]; exact Or.inl hx)
  have hC2C0 : C2 ≤ (Algebra.adjoin k S) := fun x hx => Algebra.subset_adjoin (by rw [hS]; exact Or.inr hx)
  have hC0N : (Algebra.adjoin k S) ≤ (Stages.normE (Algebra.adjoin k S)) := Stages.self_le_normE (Algebra.adjoin k S)
  have hC1N : C1 ≤ (Stages.normE (Algebra.adjoin k S)) := hC1C0.trans hC0N
  have hA1C1 : Statement.mapToExtension K A1 ≤ C1 := KummerCharts.le_kummerChart K (Statement.mapToExtension K A1) _ _ _ _ (mem_of_mem_toE K A1)
  have hA2C2 : Statement.mapToExtension K A2 ≤ C2 := KummerCharts.le_kummerChart K (Statement.mapToExtension K A2) _ _ _ _ (mem_of_mem_toE K A2)

  obtain ⟨p1, hp1, l1⟩ := exists_liesOver_localizationAt_of_toE_le K (hA1C1.trans hC1N) hP
  obtain ⟨p2, hp2, l2⟩ := exists_liesOver_localizationAt_of_toE_le K (hA2C2.trans (hC2C0.trans hC0N)) hP
  set R0 := Desingularization.LogRegularModels.localizationAt A1 p1 with hR0def
  have hR0A1 : R0 ∈ spec A1 := ⟨p1, hp1, rfl⟩
  have hR0W : R0 ∈ W := hT1.2.1 hR0A1
  have hR2W : Desingularization.LogRegularModels.localizationAt A2 p2 ∈ W := hT2.2.1 ⟨p2, hp2, rfl⟩
  have hWv : IsNormalVariety W := isNormalVariety_of_isFrameOpen' K F X π ff hL.1 ⟨R0, hR0W⟩
  have he : Desingularization.LogRegularModels.localizationAt A2 p2 = R0 :=
    eq_of_liesOver_of_liesOver K W hWv _ hR2W R0 hR0W (Stages.normE (Algebra.adjoin k S)) P hP l2 l1
  have hR0A2 : R0 ∈ spec A2 := ⟨p2, hp2, he.symm⟩

  set u : Fin L.length → K := fun j => h1 j / h2 j with hudef
  have hu : ∀ j, IsUnitIn R0 (u j) := by
    intro j
    have e1 := (hT1.2.2 j).2 R0 hR0A1
    have e2 := (hT2.2.2 j).2 R0 hR0A2
    exact isUnitIn_div_of_span_eq (hT2.2.2 j).1 (hT1.2.2 j).1 (e2.symm.trans e1)
  have hTfin : (Set.range u ∪ Set.range (fun j => (u j)⁻¹)).Finite :=
    (Set.finite_range u).union (Set.finite_range _)
  have hTsub : Set.range u ∪ Set.range (fun j => (u j)⁻¹) ⊆ (R0 : Set K) := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (hu j).1
    · exact (hu j).2.2
  obtain ⟨g₁, hg₁, hu₁, hT₁⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_isUnitIn_subset_away k hR0A1 hTfin hTsub
  have hg₁0 : g₁ ≠ 0 := hu₁.2.1
  have hA''c := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k hT1.1 hg₁ hg₁0
  have hR0A'' : R0 ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away A1 g₁) := by rw [hA''c.2]; exact ⟨hR0A1, hu₁⟩
  obtain ⟨f, hf, g, hg, huf, hug, hfg⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_away_eq_away_of_mem_spec k hT2.1 hA''c.1 hR0A2 hR0A''
  have hf0 : f ≠ 0 := huf.2.1
  have hg0 : g ≠ 0 := hug.2.1
  obtain ⟨n, hn⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_away_iff k hg₁ hg₁0).1 hg
  set a := g₁ ^ n * g with hadef
  have ha0 : a ≠ 0 := mul_ne_zero (pow_ne_zero _ hg₁0) hg0
  set Gb := g₁ * a with hGbdef
  have hGbA1 : Gb ∈ A1 := mul_mem hg₁ hn
  have hGbU : IsUnitIn R0 Gb := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_mul hu₁ (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_mul (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_pow hu₁ n) hug)
  set D := Desingularization.SemistableReduction.BirationalAlgebra.away A2 f with hDdef

  have hkey : InvariantIdeals.awayIn (Statement.mapToExtension K A1) (Gb : E) = Statement.mapToExtension K D := by
    have hg₁E : ((g₁ : K) : E) ∈ Statement.mapToExtension K A1 := mem_toE hg₁
    have hg₁E0 : ((g₁ : K) : E) ≠ 0 := fun h' => hg₁0 (by exact_mod_cast h')
    have haE : ((a : K) : E) ∈ Statement.mapToExtension K A1 := mem_toE hn
    have haE0 : ((a : K) : E) ≠ 0 := fun h' => ha0 (by exact_mod_cast h')
    have hgE0 : ((g : K) : E) ≠ 0 := fun h' => hg0 (by exact_mod_cast h')
    rw [hfg, toE_away, toE_away, hGbdef]
    push_cast
    rw [awayE_mul_eq_awayE_awayE (Statement.mapToExtension K A1) hg₁E haE hg₁E0 haE0, hadef]
    push_cast
    exact awayE_unit_pow_mul _ (KummerCharts.le_awayIn _ _ hg₁E) (KummerCharts.inv_mem_awayIn _ _) hg₁E0 hgE0 n
  have hGbE0 : ((Gb : K) : E) ≠ 0 := fun h' => hGbU.2.1 (by exact_mod_cast h')

  have hA''D : Desingularization.SemistableReduction.BirationalAlgebra.away A1 g₁ ≤ D := by
    rw [hfg]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have huD : ∀ j, u j ∈ D ∧ (u j)⁻¹ ∈ D := fun j =>
    ⟨hA''D (hT₁ (Or.inl ⟨j, rfl⟩)), hA''D (hT₁ (Or.inr ⟨j, rfl⟩))⟩

  have hKD1 := hKD h0 ff W L A1 h1 hL hT1
  have hKD2 := hKD h0 ff W L A2 h2 hL hT2
  have hA2D : A2 ≤ D := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hle2 : Statement.mapToExtension K A2 ≤ Statement.mapToExtension K D := Subalgebra.map_mono hA2D
  have hchf : IsAffineChart D := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).away_chart hT2.1 hf hf0).1
  have hKDD := (KummerCharts.kummerChartBaseChangeOpen K (Statement.mapToExtension K A2) (InvariantIdeals.boundaryIdeal (Statement.mapToExtension K A2) (piGens K X π A2)) (toEFamily ff.equations) ff.rootDegree
    (toEFamily h2) L.order hKD2 (Statement.mapToExtension K D) hle2 (mem_of_mem_toE K _) (hchf.1.map _)
    (fun P hP => localizationAt_away_eq hf hf0 hle2 P hP)).1

  have hu' : ∀ j, toEFamily u j ≠ 0 ∧ toEFamily u j ∈ Statement.mapToExtension K D ∧ (toEFamily u j)⁻¹ ∈ Statement.mapToExtension K D := by
    intro j
    refine ⟨fun h' => (hu j).2.1 (Subtype.ext h'), mem_toE (huD j).1, ?_⟩
    have hinv : (toEFamily u j)⁻¹ = (((u j)⁻¹ : K) : E) := (map_inv₀ K.val (u j)).symm
    rw [hinv]; exact mem_toE (huD j).2
  obtain ⟨-, hk1, hk2, hfe1, hfe2⟩ := KummerCharts.kummerChartChangeOfTrivialization K (Statement.mapToExtension K D) _ (toEFamily ff.equations) ff.rootDegree (toEFamily h2) L.order hKDD
    (toEFamily u) hu'
  have hh1 : (fun j => toEFamily u j * toEFamily h2 j) = toEFamily h1 := by
    funext j
    have : (toEFamily u j * toEFamily h2 j) = (((u j * h2 j : K)) : E) := by simp [toEFamily]
    rw [this, hudef]
    simp only
    rw [div_mul_cancel₀ _ (hT2.2.2 j).1]
    rfl
  set C12 := KummerCharts.kummerChart K (Statement.mapToExtension K D) (toEFamily ff.equations) ff.rootDegree (Fin.append (toEFamily h2) (toEFamily u)) (Fin.append L.order L.order)
    with hC12def
  have hk2' : KummerCharts.kummerChart K (Statement.mapToExtension K D) (toEFamily ff.equations) ff.rootDegree (toEFamily h1) L.order ≤ C12 := by
    rw [← hh1]; exact hk2
  have hfe2' : ∃ hle : KummerCharts.kummerChart K (Statement.mapToExtension K D) (toEFamily ff.equations) ff.rootDegree (toEFamily h1) L.order ≤ C12,
      KummerCharts.IsFiniteEtaleOver hle := by
    rw [← hh1]; exact ⟨hk2, hfe2⟩

  have hC1a : InvariantIdeals.awayIn C1 ((Gb : K) : E) = KummerCharts.kummerChart K (Statement.mapToExtension K D) (toEFamily ff.equations) ff.rootDegree (toEFamily h1) L.order := by
    rw [← hkey]
    exact (kummerChart_awayE K (Statement.mapToExtension K A1) (mem_of_mem_toE K A1) (mem_toE hGbA1) hGbE0 _ _ _ _).symm

  have hDC12 : Statement.mapToExtension K D ≤ C12 := KummerCharts.le_kummerChart K (Statement.mapToExtension K D) _ _ _ _ (mem_of_mem_toE K D)
  have hC1C12 : C1 ≤ C12 := by
    refine (KummerCharts.le_awayIn C1 ((Gb : K) : E)).trans ?_
    rw [hC1a]; exact hk2'
  have hC2C12 : C2 ≤ C12 := (kummerChart_mono_base K hle2 _ _ _ _).trans hk1
  have hC0C12 : (Algebra.adjoin k S) ≤ C12 := by
    rw [Algebra.adjoin_le_iff, hS]
    rintro x (hx | hx)
    · exact hC1C12 hx
    · exact hC2C12 hx
  have hGbinv : ((Gb : K) : E)⁻¹ ∈ Statement.mapToExtension K D := by rw [← hkey]; exact KummerCharts.inv_mem_awayIn _ _

  set F0 := IntermediateField.adjoin k ((Algebra.adjoin k S) : Set E) with hF0def
  have hC0F0 : ∀ x ∈ (Algebra.adjoin k S), x ∈ F0 := fun x hx => IntermediateField.subset_adjoin k _ hx
  have hfracF0 : ∀ C : Subalgebra k E, C ≤ (Algebra.adjoin k S) → ∀ a ∈ C, ∀ b ∈ C, a / b ∈ F0 := fun C hC a ha b hb =>
    div_mem (hC0F0 a (hC ha)) (hC0F0 b (hC hb))
  have hField : ∀ x ∈ KummerCharts.kummerField K (toEFamily ff.equations) ff.rootDegree (Fin.append (toEFamily h2) (toEFamily u)) (Fin.append L.order L.order),
      x ∈ F0 := by
    intro x hx
    rw [KummerCharts.kummerField_eq_sup_adjoin] at hx
    revert hx x
    rw [← SetLike.le_def]
    refine sup_le ?_ ?_
    · intro x hx
      obtain ⟨a1, ha1, b1, hb1, -, rfl⟩ := hKD1.exists_eq_div x hx
      exact hfracF0 _ (hA1C1.trans hC1C0) a1 ha1 b1 hb1
    · rw [IntermediateField.adjoin_le_iff, KummerCharts.kummerRoots_append]
      rintro x (hx | ⟨j, hx⟩)
      · obtain ⟨a1, ha1, b1, hb1, -, rfl⟩ := KummerCharts.exists_kummerChart_div_eq K _ _ _ _ _ _ hKD2 x
          (KummerCharts.kummerRoots_subset_kummerField K _ _ _ _ hx)
        exact hfracF0 _ hC2C0 a1 ha1 b1 hb1
      · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (toEFamily h2 j) (hKD2.equationOrder_pos j)
        have hr0 : r ≠ 0 := by
          rintro rfl
          rw [zero_pow (hKD2.equationOrder_pos j).ne'] at hr
          exact (hKD2.equation_mem_ne_zero j).2 hr.symm
        have hxr : (x * r) ^ L.order j = toEFamily h1 j := by
          rw [mul_pow, hx, hr, ← hh1]
        have hxrF : x * r ∈ F0 := by
          obtain ⟨a1, ha1, b1, hb1, -, he1⟩ := KummerCharts.exists_kummerChart_div_eq K _ _ _ _ _ _ hKD1 (x * r)
            (KummerCharts.kummerRoots_subset_kummerField K _ _ _ _ (Or.inr ⟨j, hxr⟩))
          rw [he1]; exact hfracF0 _ hC1C0 a1 ha1 b1 hb1
        have hrF : r ∈ F0 := by
          obtain ⟨a1, ha1, b1, hb1, -, he1⟩ := KummerCharts.exists_kummerChart_div_eq K _ _ _ _ _ _ hKD2 r
            (KummerCharts.kummerRoots_subset_kummerField K _ _ _ _ (Or.inr ⟨j, hr⟩))
          rw [he1]; exact hfracF0 _ hC2C0 a1 ha1 b1 hb1
        have : x = (x * r) / r := by field_simp
        rw [this]; exact div_mem hxrF hrF

  have hNa : InvariantIdeals.awayIn (Stages.normE (Algebra.adjoin k S)) ((Gb : K) : E) = C12 := by
    apply le_antisymm
    · refine awayIn_le_of_le_of_inv_mem ?_ (hDC12 hGbinv)
      rintro x ⟨hxi, hxF⟩
      refine ⟨?_, ?_⟩
      · show IsIntegral (Statement.mapToExtension K D) x
        exact KummerCharts.isIntegral_trans_subalgebra (Statement.mapToExtension K D) (Algebra.adjoin k S) (fun c hc => (hC0C12 hc).1) hxi
      · have hle : F0 ≤ KummerCharts.kummerField K (toEFamily ff.equations) ff.rootDegree (Fin.append (toEFamily h2) (toEFamily u)) (Fin.append L.order L.order) := by
          rw [hF0def, IntermediateField.adjoin_le_iff]
          intro y hy; exact (hC0C12 hy).2
        exact hle hxF
    · rintro x ⟨hxi, hxF⟩
      have hxi' : IsIntegral (InvariantIdeals.awayIn (Statement.mapToExtension K A1) ((Gb : K) : E)) x := by rw [hkey]; exact hxi
      letI : Algebra (Statement.mapToExtension K A1) (InvariantIdeals.awayIn (Statement.mapToExtension K A1) ((Gb : K) : E)) :=
        (Subalgebra.inclusion (KummerCharts.le_awayIn (Statement.mapToExtension K A1) _)).toRingHom.toAlgebra
      haveI := KummerCharts.awayIn_isLocalization (Statement.mapToExtension K A1) ((Gb : K) : E) (mem_toE hGbA1) hGbE0
      have : IsScalarTower (Statement.mapToExtension K A1) (InvariantIdeals.awayIn (Statement.mapToExtension K A1) ((Gb : K) : E)) E :=
        IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      obtain ⟨⟨s, hs⟩, hsx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
        (Submonoid.powers (⟨((Gb : K) : E), mem_toE hGbA1⟩ : Statement.mapToExtension K A1)) x hxi'
      obtain ⟨n', rfl⟩ := hs
      rw [Submonoid.smul_def, Algebra.smul_def] at hsx
      have hcoe : (algebraMap (Statement.mapToExtension K A1) E ((⟨((Gb : K) : E), mem_toE hGbA1⟩ : Statement.mapToExtension K A1) ^ n')) =
          ((Gb : K) : E) ^ n' := by simp
      rw [hcoe] at hsx
      have hmem : ((Gb : K) : E) ^ n' * x ∈ (Stages.normE (Algebra.adjoin k S)) := by
        refine ⟨?_, ?_⟩
        · show IsIntegral (Algebra.adjoin k S) (((Gb : K) : E) ^ n' * x)
          exact KummerCharts.isIntegral_mono_subalgebra (hA1C1.trans hC1C0) hsx
        · show ((Gb : K) : E) ^ n' * x ∈ F0
          exact mul_mem (pow_mem (hC0F0 _ (hA1C1.trans hC1C0 (mem_toE hGbA1))) n') (hField x hxF)
      have hx : x = (((Gb : K) : E) ^ n' * x) * (((Gb : K) : E)⁻¹) ^ n' := by
        rw [inv_pow]; field_simp
      rw [hx]
      exact mul_mem (KummerCharts.le_awayIn _ _ hmem) (pow_mem (KummerCharts.inv_mem_awayIn _ _) n')

  have e1 : InvariantIdeals.IsEtaleOver C1 (InvariantIdeals.awayIn C1 ((Gb : K) : E)) :=
    isEtaleOver_awayIn_self _ (hA1C1 (mem_toE hGbA1)) hGbE0
  rw [hC1a] at e1
  obtain ⟨hle3, hfe3⟩ := hfe2'
  have e3 := isEtaleOver_trans e1 ⟨hle3, hfe3.2⟩
  rw [← hNa] at e3
  refine ⟨hC1N, ((Gb : K) : E), hC0N (hC1C0 (hA1C1 (mem_toE hGbA1))), ?_, ?_⟩
  · intro hmem
    have hGbR0 : Gb ∈ R0 := hGbU.1
    exact ((mem_idealSet_iff_mem_nonUnits_of_liesOver' K hP l1 hGbR0 (hC0N (hC1C0 (hA1C1 (mem_toE hGbA1))))).1 hmem).2 hGbU
  · obtain ⟨hh, he⟩ := e3
    exact ⟨hh, he⟩

end Main

end Foliation.AllRanks.Global.FieldCriterion
