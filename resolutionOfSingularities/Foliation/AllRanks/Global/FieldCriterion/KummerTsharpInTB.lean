import Foliation.AllRanks.Global.FieldCriterion.ReesValuationsFromCharts
import Foliation.AllRanks.Global.FieldCriterion.TowerClaimFromLocalFields

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem coe_mem_spanIn_toE (K : IntermediateField k E) {R : Subalgebra k K} {T : Set K} {x : K} (hx : x ∈ spanIn R T) :
    ((x : K) : E) ∈ spanIn (Statement.mapToExtension K R) ((fun g : K => (g : E)) '' T) := by
  show _ ∈ ((Submodule.span (Statement.mapToExtension K R) ((fun g : K => (g : E)) '' T) : Submodule (Statement.mapToExtension K R) E) : Set E)
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    have := Submodule.add_mem _ hx hy
    simpa using this
  | smul r x _ hx =>
    have hr : (((r : R) : K) : E) ∈ Statement.mapToExtension K R := Subalgebra.mem_map.2 ⟨(r : K), r.2, rfl⟩
    have := Submodule.smul_mem (Submodule.span (Statement.mapToExtension K R) ((fun g : K => (g : E)) '' T)) (⟨_, hr⟩ : Statement.mapToExtension K R) hx
    rw [Subalgebra.smul_def] at this
    rw [Subalgebra.smul_def]
    simpa using this

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem kummerTsharpLeTB : KummerTsharpLeTB K F X π := by
  intro hS ff U La hLP A h hAh θ hθ
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hX : IsNormalVariety X := hS.2.2.2.2.1
  have hUt : ff.IsFrameOpen U := hLP.1.1
  have hle : Statement.mapToExtension K A ≤ frameKummerChart ff A La h :=
    fun x hx => KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ (mem_of_mem_toE K A) hx
  have hPA : piGens K X π A ⊆ frameKummerChart ff A La h := piGens_subset_frameKummerChart ff A La h
  obtain ⟨Sπ, hSπA, hSπ⟩ := piGens_coherent hS ff hUt hAh.1 hAh.2.1
  have hloc : ∀ Q : Ideal (frameKummerChart ff A La h), Q.IsPrime → ∃ R' ∈ spec A, ∃ R₁ ∈ X,
      Dominates R' R₁ ∧ Stages.LiesOverPoint K (frameKummerChart ff A La h) Q R' ∧
      Stages.LiesOverPoint K (frameKummerChart ff A La h) Q R₁ ∧ pullback X π R' = spanIn R' (π R₁) := by
    intro Q hQ
    obtain ⟨p', hp', hl'⟩ := liesOver_of_toE_le K hle hQ
    have hR' : Desingularization.LogRegularModels.localizationAt A p' ∈ spec A := ⟨p', hp', rfl⟩
    have hR'U := hAh.2.1 hR'
    have hUv : IsNormalVariety U := isNormalVariety_of_isFrameOpen K F X π ff hUt ⟨_, hR'U⟩
    have hRl : IsLocalSubalgebra (Desingularization.LogRegularModels.localizationAt A p') := Seeing.isLocalSubalgebra_of_mem_isVariety hUv hR'U
    obtain ⟨R₀, hR₀, hd⟩ := exists_dominated_mem_W K F X π ff hUt hR'U
    obtain ⟨J', -, -, hWeq, -⟩ := ff.isNormalizedBlowupModel
    have hR₀' := hR₀
    rw [hWeq] at hR₀'
    obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd1⟩ := hR₀'
    have hd' : Dominates (Desingularization.LogRegularModels.localizationAt A p') R₁ := dominates_trans hd hd1
    exact ⟨_, hR', R₁, hR₁, hd', hl', dominates_trans hl' (dominates_toE K hd'), Seeing.pull_eq_spanIn hX π hR₁ hRl hd'⟩
  have hAloc : ∀ Q : Ideal (frameKummerChart ff A La h), ∀ x ∈ frameKummerChart ff A La h, x ∈ Stages.locE _ Q :=
    fun Q x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)

  have hPG : ∀ Q : Ideal (frameKummerChart ff A La h), Q.IsPrime → piGens K X π A ⊆
      spanIn (Stages.locE _ Q) ((fun f : K => (f : E)) ''
        {f | ∃ R ∈ X, Stages.LiesOverPoint K (frameKummerChart ff A La h) Q R ∧ f ∈ π R}) := by
    intro Q hQ
    rintro p ⟨g, hgA, hgall, rfl⟩
    obtain ⟨R', hR', R₁, hR₁, -, hl', hl1, hpull⟩ := hloc Q hQ
    have hg := hgall R' hR'
    rw [hpull] at hg
    have h1 := FrameOfVariety.spanIn_mono hl'.1 (coe_mem_spanIn_toE K hg)
    refine Submodule.span_mono ?_ h1
    rintro x ⟨g', hg', rfl⟩
    exact ⟨g', ⟨R₁, hR₁, hl1, hg'⟩, rfl⟩
  have idl_of : ∀ g, g ∈ frameKummerChart ff A La h → g ∈ spanIn (frameKummerChart ff A La h) (piGens K X π A) →
      g ∈ Stages.idealOnChart K X π (frameKummerChart ff A La h) := by
    intro g hgA hgs
    refine ⟨hgA, fun Q hQ => ?_⟩
    have h1 := FrameOfVariety.spanIn_mono (fun x hx => hAloc Q x hx) hgs
    exact Submodule.span_le.2 (hPG Q hQ) h1

  have hGP : ∀ Q : Ideal (frameKummerChart ff A La h), Q.IsPrime →
      (fun f : K => (f : E)) '' {f | ∃ R ∈ X, Stages.LiesOverPoint K (frameKummerChart ff A La h) Q R ∧ f ∈ π R} ⊆
        spanIn (Stages.locE _ Q) (piGens K X π A) := by
    intro Q hQ
    rintro x ⟨g, ⟨R, hRX, hlR, hgR⟩, rfl⟩
    obtain ⟨R', hR', R₁, hR₁, hd', hl', hl1, -⟩ := hloc Q hQ
    have hRR : R = R₁ := pointsUnderPrimeEqual K X hX R hRX R₁ hR₁ _ Q hQ hlR hl1
    subst hRR
    have hg : g ∈ pullback X π R' := Submodule.subset_span ⟨R, hRX, hd', hgR⟩
    rw [hSπ R' hR'] at hg
    have h1 := FrameOfVariety.spanIn_mono hl'.1 (coe_mem_spanIn_toE K hg)
    refine Submodule.span_mono ?_ h1
    rintro y ⟨s, hs, rfl⟩
    exact ⟨s, hSπA hs, fun R'' hR'' => by rw [hSπ R'' hR'']; exact Submodule.subset_span hs, rfl⟩
  have span_of : ∀ g ∈ Stages.idealOnChart K X π (frameKummerChart ff A La h),
      g ∈ spanIn (frameKummerChart ff A La h) (piGens K X π A) := by
    rintro g ⟨hgA, hgl⟩
    let I : Ideal (frameKummerChart ff A La h) := Ideal.span {x | (x : E) ∈ piGens K X π A}
    have hmem : (⟨g, hgA⟩ : frameKummerChart ff A La h) ∈ I := by
      by_contra hno
      have hC : (I : Submodule (frameKummerChart ff A La h) (frameKummerChart ff A La h)).colon
          ({(⟨g, hgA⟩ : frameKummerChart ff A La h)} : Set (frameKummerChart ff A La h)) ≠ ⊤ := by
        intro htop
        have h1 : (1 : frameKummerChart ff A La h) ∈ (I : Submodule (frameKummerChart ff A La h)
            (frameKummerChart ff A La h)).colon ({(⟨g, hgA⟩ : frameKummerChart ff A La h)} : Set (frameKummerChart ff A La h)) := by
          rw [htop]; exact Submodule.mem_top
        rw [Submodule.mem_colon_singleton, one_smul] at h1
        exact hno h1
      obtain ⟨M, hM, hCM⟩ := Ideal.exists_le_maximal _ hC
      have hf := Submodule.span_le.2 (hGP M hM.isPrime) (hgl M hM.isPrime)
      obtain ⟨b, hb, y, hy, e⟩ := exists_mul_mem_ideal_span_of_mem_span_locAt hM.isPrime hPA hf
      apply hb
      apply hCM
      rw [Submodule.mem_colon_singleton]
      have : b • (⟨g, hgA⟩ : frameKummerChart ff A La h) = y := Subtype.ext (by rw [e]; rfl)
      rw [this]; exact hy
    show g ∈ ((Submodule.span (frameKummerChart ff A La h) (piGens K X π A) :
      Submodule (frameKummerChart ff A La h) E) : Set E)
    have hmap : ∀ y ∈ I, ((y : frameKummerChart ff A La h) : E) ∈
        (Submodule.span (frameKummerChart ff A La h) (piGens K X π A) : Set E) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem s hs => exact Submodule.subset_span hs
      | zero => simp
      | add x y _ _ hx hy =>
        have := Submodule.add_mem _ hx hy
        simpa using this
      | smul a x _ hx =>
        have := Submodule.smul_mem (Submodule.span (frameKummerChart ff A La h) (piGens K X π A)) a hx
        rw [Subalgebra.smul_def] at this
        simpa using this
    exact hmap _ hmem
  obtain ⟨hFE, δ, hδT, hθδ⟩ := hθ
  have hθA : ∀ b ∈ frameKummerChart ff A La h, θ b ∈ frameKummerChart ff A La h := fun b hb => by
    rw [hθδ ⟨b, hb⟩]; exact (δ ⟨b, hb⟩).2
  refine ⟨hFE, hθA, fun f hf => ?_⟩
  have hfA : f ∈ frameKummerChart ff A La h := hf.1
  have hθf : θ f ∈ spanIn (frameKummerChart ff A La h) (piGens K X π A) := by
    rw [hθδ ⟨f, hfA⟩]; exact hδT.2 ⟨f, hfA⟩ (span_of f hf)
  exact idl_of _ (hθA f hfA) hθf

end Foliation.AllRanks.Global.FieldCriterion
