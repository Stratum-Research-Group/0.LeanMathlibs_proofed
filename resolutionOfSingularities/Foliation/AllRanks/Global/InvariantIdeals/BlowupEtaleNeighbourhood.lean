import Mathlib
import Foliation.AllRanks.Global.InvariantIdeals.LyingOverEtaleBaseChange
import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealDefinitions
import Foliation.AllRanks.Global.LocalGoodness.NormalizedBlowupCharts
import Foliation.AllRanks.Global.LocalGoodness.GoodStarCongruence
import Foliation.AllRanks.Global.Stages.RootChartEtaleBaseChangeProof
import Foliation.Compat.Algebra.ValuativeBlowupProperties
import Foliation.Compat.Algebra.LocallyGeneratedIdeals

noncomputable section

universe u

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegral_mono_subalgebra_field {K : Type u} [Field K] [Algebra k K] {X Y : Subalgebra k K} (h : X ≤ Y) {x : K}
    (hx : IsIntegral X x) : IsIntegral Y x := by
  letI : Algebra X Y := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower X Y K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.tower_top

theorem isIntegral_of_isIntegral_toE (K : IntermediateField k E) (R : Subalgebra k K) {x : K}
    (hx : IsIntegral (Statement.mapToExtension K R) (x : E)) : IsIntegral R x := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  let f : R →+* Statement.mapToExtension K R := {
    toFun := fun r => ⟨((r : K) : E), ⟨(r : K), r.2, rfl⟩⟩
    map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hfs : Function.Surjective f := by
    rintro ⟨_, ⟨y, hy, rfl⟩⟩; exact ⟨⟨y, hy⟩, rfl⟩
  have hl : p ∈ Polynomial.lifts f := (Polynomial.lifts_iff_coeff_lifts p).2 fun n => hfs _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
  refine ⟨q, hqm, ?_⟩
  apply (K.val : K →+* E).injective
  rw [map_zero, Polynomial.hom_eval₂]
  have hcomp : (K.val : K →+* E).comp (algebraMap R K) = (algebraMap (Statement.mapToExtension K R) E).comp f := RingHom.ext fun r => rfl
  rw [hcomp, ← Polynomial.eval₂_map, hq]
  exact hpx

variable [Desingularization.PerfectBaseField k]

theorem exists_pow_mul_mem_of_mem_blc {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} (hA : IsAffineChart A) {S : Set K}
    (hSA : S ⊆ A) {s : K} (hsS : s ∈ S) (hs0 : s ≠ 0) :
    ∀ x ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s, ∃ n : ℕ, s ^ n * x ∈ A := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hsA : s ∈ A := hSA hsS
  obtain ⟨hac, -⟩ := hB.away_chart hA hsA hs0
  have hle : Algebra.adjoin k ((A : Set K) ∪ (fun g => g / s) '' S) ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A s := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
    · rintro _ ⟨g, hg, rfl⟩
      show g / s ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A s
      rw [div_eq_mul_inv]
      exact mul_mem (Algebra.subset_adjoin (Or.inl (hSA hg))) (Algebra.subset_adjoin (Or.inr rfl))
  have hle2 : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A s := by
    refine Algebra.adjoin_le ?_
    intro x hx
    exact hac.2.2 x (isIntegral_mono_subalgebra_field hle hx)
  intro x hx
  exact (hB.mem_away hsA hs0).1 (hle2 hx)

variable (K : IntermediateField k E)

theorem subalgebra_le_blc {A : Subalgebra k K} (S : Set K) (s : K) : A ≤ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s :=
  fun _ hx => LocalGoodness.mem_normalize_of_mem (Algebra.subset_adjoin (Or.inl hx))

theorem toE_blc_le_normalizedBlowupChart_sectionsOnPiece {A : Subalgebra k K} (hA : IsAffineChart A) {c : IdealSheaf k K} {S : Set K}
    (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn A c S) {s : K} (hs : s ∈ S) (C : Subalgebra k E) (hAC : Statement.mapToExtension K A ≤ C) :
    Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) ≤ normalizedBlowupChart C (sectionsOnPiece K c A) ((s : K) : E) ∧
    (∀ T : Subalgebra k E, Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) ≤ T → C ≤ T →
      ∀ y ∈ normalizedBlowupChart C (sectionsOnPiece K c A) ((s : K) : E), IsIntegral T y) ∧
    ∀ y ∈ normalizedBlowupChart C (sectionsOnPiece K c A) ((s : K) : E), y ∈ fractionFieldIn C := by
  set B := Algebra.adjoin k ((A : Set K) ∪ (fun g ↦ g / s) '' S) with hBdef
  have hSon : ∀ g ∈ S, ((g : K) : E) ∈ sectionsOnPiece K c A := fun g hg ↦
    ⟨g, hS.1 hg, fun R hR ↦ by rw [hS.2 R hR]; exact Submodule.subset_span hg, rfl⟩
  have hBle : Statement.mapToExtension K B ≤ blowupChart C (sectionsOnPiece K c A) ((s : K) : E) := by
    rw [show Statement.mapToExtension K B = Algebra.adjoin k (K.val '' ((A : Set K) ∪ (fun g ↦ g / s) '' S)) from AlgHom.map_adjoin _ _]
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨x, hx | ⟨g, hg, rfl⟩, rfl⟩
    · exact Or.inl (hAC (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩))
    · refine Or.inr ⟨((g : K) : E), hSon g hg, ?_⟩
      simp
  have hfr : fractionFieldIn (Statement.mapToExtension K A) ≤ fractionFieldIn C := IntermediateField.adjoin.mono k _ _ (fun x hx => hAC hx)
  have hblE : ∀ T : Subalgebra k E, Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) ≤ T → C ≤ T →
      blowupChart C (sectionsOnPiece K c A) ((s : K) : E) ≤ T := by
    intro T hT1 hT2
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hT2 hx) ?_)
    rintro _ ⟨_, ⟨f, hfA, hfc, rfl⟩, rfl⟩
    have hfS : f ∈ Submodule.span A S := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).span_local.2 fun R hR ↦ by
      rw [← hS.2 R hR]; exact hfc R hR
    refine hT1 (Subalgebra.mem_map.2 ⟨f / s, LocalGoodness.mem_normalize_of_mem (LocalGoodness.quotient_mem_adjoin_quotients_of_mem_span hfS), ?_⟩)
    simp
  refine ⟨?_, fun T hT1 hT2 y hy => KummerCharts.isIntegral_mono_subalgebra (hblE T hT1 hT2) hy.1, fun y hy => hy.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, ?_⟩
  · show ((x : K) : E) ∈ integralClosure _ E
    exact KummerCharts.isIntegral_mono_subalgebra hBle (LocalGoodness.isIntegral_toE (LocalGoodness.isIntegral_of_mem_normalize hx))
  · exact hfr (LocalGoodness.mem_fracE_toE hA x.2)

theorem etale_normalizedBlowupChart_sectionsOnPiece_over_toE_blc {A : Subalgebra k K} (hA : IsAffineChart A) {c : IdealSheaf k K} {S : Set K} (hSf : S.Finite)
    (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn A c S) {s : K} (hs : s ∈ S) (C : Subalgebra k E) (hAC : Statement.mapToExtension K A ≤ C)
    (hEt : IsEtaleInclusion hAC) :
    ∃ h : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) ≤ normalizedBlowupChart C (sectionsOnPiece K c A) ((s : K) : E), IsEtaleInclusion h := by
  obtain ⟨h1, h2, h3⟩ := toE_blc_le_normalizedBlowupChart_sectionsOnPiece K hA hS hs C hAC
  have hbc : IsAffineChart (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).blc_chart hA hSf).1
  have hBN : Statement.mapToExtension K A ≤ Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) := Subalgebra.map_mono (subalgebra_le_blc K S s)
  have hI : sectionsOnPiece K c A ⊆ C := by
    rintro _ ⟨f, hf, -, rfl⟩
    exact hAC (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)
  have hsI : ((s : K) : E) ∈ sectionsOnPiece K c A :=
    ⟨s, hS.1 hs, fun R hR ↦ by rw [hS.2 R hR]; exact Submodule.subset_span hs, rfl⟩
  have hCD : C ≤ normalizedBlowupChart C (sectionsOnPiece K c A) ((s : K) : E) :=
    le_normalizedBlowupChart C _ hI _ (Submodule.subset_span hsI)
  refine ⟨h1, Stages.EtaleBaseChange.isEtaleInclusion_of_integral_compositum (Statement.mapToExtension K A) (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s)) C
    (normalizedBlowupChart C (sectionsOnPiece K c A) ((s : K) : E)) K hBN hAC hEt (fun x hx => LocalGoodness.mem_of_mem_toE K _ x hx) ?_ h1 hCD h2 ?_⟩
  · intro x hxK hint
    exact Subalgebra.mem_map.2 ⟨⟨x, hxK⟩, hbc.2.2 _ (isIntegral_of_isIntegral_toE K _ hint), rfl⟩
  · intro x hx
    exact IntermediateField.adjoin.mono k _ _ (fun y hy => Or.inr hy) (h3 x hx)

theorem isIntegrallyClosed_of_etale_over {U V : Subalgebra k E} (h : U ≤ V) (hU : IsIntegrallyClosed U) (hEt : IsEtaleInclusion h) :
    IsIntegrallyClosed V := by
  letI : Algebra U V := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : Algebra.Etale U V := hEt
  exact Curves.GaloisCharts.isIntegrallyClosed_of_etale_of_normal (Subalgebra.inclusion_injective h)

theorem exists_prime_normalizedBlowupChart_liesOver_blc {A : Subalgebra k K} (hA : IsAffineChart A) {c : IdealSheaf k K} {S : Set K} (hSf : S.Finite)
    (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn A c S) {s : K} (hs : s ∈ S) (hs0 : s ≠ 0) (C : Subalgebra k E) (hAC : Statement.mapToExtension K A ≤ C)
    (hEt : IsEtaleInclusion hAC) (h1 : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) ≤ normalizedBlowupChart C (sectionsOnPiece K c A) ((s : K) : E))
    {R R' : Subalgebra k K} (hRA : R ∈ spec A) (hR' : R' ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s)) (hdom : Dominates R' R)
    (qC : Ideal C) (hqC : qC.IsPrime)
    (hqR : ∀ b : K, ∀ hb : b ∈ A, ((⟨(b : E), hAC (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩)⟩ : C) ∈ qC ↔ b ∈ nonUnits R)) :
    ∃ Q : Ideal (normalizedBlowupChart C (sectionsOnPiece K c A) ((s : K) : E)), Q.IsPrime ∧ ∀ b : K, ∀ hb : b ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s,
      ((⟨(b : E), h1 (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩)⟩ : normalizedBlowupChart C (sectionsOnPiece K c A) ((s : K) : E)) ∈ Q ↔
        b ∈ nonUnits R') := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨-, h2, h3⟩ := toE_blc_le_normalizedBlowupChart_sectionsOnPiece K hA hS hs C hAC
  have hBN : Statement.mapToExtension K A ≤ Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) := Subalgebra.map_mono (subalgebra_le_blc K S s)
  have hI : sectionsOnPiece K c A ⊆ C := by
    rintro _ ⟨f, hf, -, rfl⟩
    exact hAC (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)
  have hsI : ((s : K) : E) ∈ sectionsOnPiece K c A :=
    ⟨s, hS.1 hs, fun R hR ↦ by rw [hS.2 R hR]; exact Submodule.subset_span hs, rfl⟩
  have hCD : C ≤ normalizedBlowupChart C (sectionsOnPiece K c A) ((s : K) : E) :=
    le_normalizedBlowupChart C _ hI _ (Submodule.subset_span hsI)
  obtain ⟨-, hB'R'⟩ := hB.spec_iff.1 hR'
  obtain ⟨p', hp', hp'iff, -, -⟩ := hB.atPrime hB'R'.1 hR'
  haveI := hp'
  let e : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s ≃ₐ[k] Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) :=
    Subalgebra.equivMapOfInjective (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) K.val Subtype.val_injective
  let P'' : Ideal (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s)) := p'.comap (e.symm : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) →+* Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s)
  have hP''p : P''.IsPrime := Ideal.comap_isPrime _ _
  have hmemP : ∀ b : K, ∀ hb : b ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s,
      ((⟨(b : E), Subalgebra.mem_map.2 ⟨b, hb, rfl⟩⟩ : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s)) ∈ P'' ↔ b ∈ nonUnits R') := by
    intro b hb
    have he : (e.symm ⟨(b : E), Subalgebra.mem_map.2 ⟨b, hb, rfl⟩⟩ : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) = ⟨b, hb⟩ := by
      rw [AlgEquiv.symm_apply_eq]
      rfl
    show (e.symm ⟨(b : E), Subalgebra.mem_map.2 ⟨b, hb, rfl⟩⟩ : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) ∈ p' ↔ _
    rw [he, hp'iff]
    constructor
    · intro hU
      exact ⟨hB'R'.1 hb, hU⟩
    · intro hN
      exact hN.2
  have hden : ∀ x ∈ Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s), ∃ n : ℕ, ((s : K) : E) ^ n * x ∈ Statement.mapToExtension K A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_mem_blc hA hS.1 hs hs0 y hy
    refine ⟨n, Subalgebra.mem_map.2 ⟨s ^ n * y, hn, ?_⟩⟩
    simp
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  have hpq : ∀ b (hb : b ∈ Statement.mapToExtension K A), (⟨b, hBN hb⟩ : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s)) ∈ P'' ↔
      (⟨b, hAC hb⟩ : C) ∈ qC := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hb
    have l1 := hmemP a (subalgebra_le_blc K S s ha)
    have l2 := hqR a ha
    refine l1.trans (Iff.trans ?_ l2.symm)
    constructor
    · intro hN
      refine ⟨hAR ha, fun hU => hN.2 ⟨hdom.1 hU.1, hU.2.1, hdom.1 hU.2.2⟩⟩
    · intro hN
      exact hdom.2 hN
  obtain ⟨Q, hQ, hQiff⟩ := exists_prime_liesOver_etale_baseChange (Statement.mapToExtension K A) (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s)) C
    (normalizedBlowupChart C (sectionsOnPiece K c A) ((s : K) : E)) hBN hAC hEt h1 hCD h2 ((s : K) : E)
    (Subalgebra.mem_map.2 ⟨s, hS.1 hs, rfl⟩) (by simpa using hs0) hden P'' hP''p qC hqC hpq
  refine ⟨Q, hQ, fun b hb => ?_⟩
  exact (hQiff (b : E) (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩)).trans (hmemP b hb)

theorem mem_spanIn_toE_image {R : Subalgebra k K} {T : Set K} {x : K} (hx : x ∈ spanIn R T) :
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

theorem spanIn_sectionsOnPiece_pull_eq {W : Model k K} {πW : IdealSheaf k K} {V : Model k K} (hW : IsNormalVariety W) (hπ : IsCoherentIdeal W πW)
    (hVW : V ⊆ W) {A : Subalgebra k K} (hA : IsAffineChart A) (hAV : spec A ⊆ V) {B' : Subalgebra k K} (hAB' : A ≤ B')
    (C : Subalgebra k E) (hC : Statement.mapToExtension K B' ≤ C) :
    sectionsOnPiece K πW A ⊆ sectionsOnPiece K (pullback V πW) B' ∧ spanIn C (sectionsOnPiece K πW A) = spanIn C (sectionsOnPiece K (pullback V πW) B') := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hsub : sectionsOnPiece K πW A ⊆ sectionsOnPiece K (pullback V πW) B' := by
    rintro _ ⟨f, hfA, hfπ, rfl⟩
    refine ⟨f, hAB' hfA, fun R'' hR'' => ?_, rfl⟩
    obtain ⟨hloc, hB'R⟩ := hB.spec_iff.1 hR''
    obtain ⟨R0, ⟨hR0A, hdom⟩, -⟩ := hB.centre hloc (hAB'.trans hB'R.1)
    exact Submodule.subset_span ⟨R0, hAV hR0A, hdom, hfπ R0 hR0A⟩
  obtain ⟨Sπ, -, hSπA, -, hSπ⟩ := hπ A hA (hAV.trans hVW)
  let T : Set K := {f | f ∈ A ∧ ∀ R ∈ spec A, f ∈ πW R}
  have hST : Sπ ⊆ T := fun t ht => ⟨hSπA ht, fun R hR => by rw [hSπ R hR]; exact Submodule.subset_span ht⟩
  have hsub2 : sectionsOnPiece K (pullback V πW) B' ⊆ spanIn (Statement.mapToExtension K B') (sectionsOnPiece K πW A) := by
    rintro _ ⟨f, hfB', hfp, rfl⟩
    have hfK : f ∈ spanIn B' T := by
      refine hB.span_local.2 fun R'' hR'' => ?_
      obtain ⟨hloc, hB'R⟩ := hB.spec_iff.1 hR''
      obtain ⟨R0, ⟨hR0A, hdom0⟩, -⟩ := hB.centre hloc (hAB'.trans hB'R.1)
      have hG : {g | ∃ R ∈ V, Dominates R'' R ∧ g ∈ πW R} ⊆ spanIn R'' T := by
        rintro g ⟨R, hRV, hdom, hg⟩
        have hRR0 : R = R0 := hV.dom_eq hW (hVW hRV) (hVW (hAV hR0A)) hloc hdom hdom0
        subst hRR0
        rw [hSπ R hR0A] at hg
        exact Submodule.span_mono hST (Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_subset_spanIn_of_le hdom0.1 Sπ hg)
      have hf := hfp R'' hR''
      exact (Submodule.span_le.2 hG) hf
    have h2 := mem_spanIn_toE_image K hfK
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨t, ⟨htA, htπ⟩, rfl⟩
    exact ⟨t, htA, htπ, rfl⟩
  refine ⟨hsub, Set.Subset.antisymm (Submodule.span_mono hsub) ?_⟩
  refine Submodule.span_le.2 fun x hx => ?_
  exact Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_subset_spanIn_of_le hC _ (hsub2 hx)

end Foliation.AllRanks.Global.InvariantIdeals
