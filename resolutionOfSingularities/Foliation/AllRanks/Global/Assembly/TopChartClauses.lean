import Mathlib
import Foliation.AllRanks.Global.Assembly.TrivialisedKummerModelStatements
import Foliation.AllRanks.Global.Assembly.LocalizationAwaySubalgebra
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceFactsProved
import Foliation.AllRanks.Global.EtaleSpreading.TrivialisedAffineKummerData

open Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Statement.RationalCharts

universe u

namespace Foliation.AllRanks.Global.Assembly

section

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem exists_away_goodCover_trivAffine (hS : LocalGoodness.FoliationSetting K F X π) (ff : LocalGoodness.FrameData K F X π) {V : Model k K}
    {La : LocalGoodness.DivisorList k K} (hP : LocalGoodness.IsListedPiece ff V La) {A : Subalgebra k K} {h : Fin La.length → K}
    (hAh : LocalGoodness.IsTrivializedAffine V La A h) {p : Ideal A} (hp : p.IsPrime) :
    ∃ a : A, a ∉ p ∧ ((a : A) : K) ≠ 0 ∧ LocalGoodness.IsTrivializedAffine V La (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K)) h ∧
      InvariantIdeals.IsGoodAdmissibleCover K F (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K))) (LocalGoodness.frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K)) La h)
        (LocalGoodness.piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K))) := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hKD : LocalGoodness.TrivializedAffineKummerData K F X π := EtaleSpreading.isKummerDatum_of_trivAffine
  have hg0 : LocalGoodness.GoodStarLocal K F X π := LocalGoodness.goodStarLocal_holds
  have hadm : InvariantIdeals.IsAdmissibleCover (Statement.mapToExtension K A) (LocalGoodness.frameKummerChart ff A La h) (LocalGoodness.piGens K X π A) :=
    KummerCharts.kummerChart_isAdmissibleCover K (Statement.mapToExtension K A) (LocalGoodness.piGens K X π A) (LocalGoodness.toEFamily ff.equations) ff.rootDegree (LocalGoodness.toEFamily h) La.order
      (hKD hS ff V La A h hP.1 hAh) (LocalGoodness.piGens_subset K X π A)
  have hpi := LocalGoodness.pull_principal_of_isFrameOpen_of_isNormalVariety hS.2.2.2.2.1 ff hP.1.1
  let e : A ≃ₐ[k] Statement.mapToExtension K A := Subalgebra.equivMapOfInjective A K.val Subtype.val_injective
  let P : Ideal (Statement.mapToExtension K A) := p.comap e.symm.toRingEquiv.toRingHom
  have hPp : P.IsPrime := Ideal.IsPrime.comap _
  obtain ⟨g, hgP, -, hgood⟩ :=
    (hg0 hS V hpi (LocalGoodness.identityEtaleNbhd hAh.1 hAh.2.1) (LocalGoodness.frameKummerChart ff A La h) hadm).1 (hP.2 A h hAh) P hPp
  set a : A := e.symm g with ha
  have hga : e a = g := e.apply_symm_apply g
  have hgf : ((g : Statement.mapToExtension K A) : E) = (((a : A) : K) : E) := (congrArg (fun x : Statement.mapToExtension K A => (x : E)) hga).symm
  have hap : a ∉ p := hgP
  have hU : IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (a : K) := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hp a).2 hap
  have hf0 : ((a : A) : K) ≠ 0 := hU.2.1
  have ht := LocalGoodness.isTrivializedAffine_away hAh a.2 hf0
  refine ⟨a, hap, hf0, ht, ?_, ?_⟩
  · exact KummerCharts.kummerChart_isAdmissibleCover K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K))) (LocalGoodness.piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K)))
      (LocalGoodness.toEFamily ff.equations) ff.rootDegree (LocalGoodness.toEFamily h) La.order (hKD hS ff V La _ h hP.1 ht) (LocalGoodness.piGens_subset K X π _)
  · have h4 : InvariantIdeals.IsFoliationGood K F (InvariantIdeals.awayIn (LocalGoodness.frameKummerChart ff A La h) (((a : A) : K) : E))
        (LocalGoodness.piGens K X π A) := by
      rw [← hgf]; exact hgood
    rw [← LocalGoodness.kummerChartAwayEq_of_trivializedAffineKummerData K F X π hKD hS ff V La A h hP.1 hAh _ a.2 hf0] at h4
    have hle : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K)) ≤ LocalGoodness.frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K)) La h :=
      fun x hx => KummerCharts.le_kummerChart K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K))) _ _ _ _ (LocalGoodness.mem_of_mem_toE K _) hx
    exact LocalGoodness.isGood_congr (LocalGoodness.piGeneratorsAwaySpan K F X π hS ff V La A h hP.1 hAh _ a.2 hf0 _ hle).symm h4

theorem exists_away_principal_centre [Desingularization.PerfectBaseField k] (hS : LocalGoodness.FoliationSetting K F X π) (ff : LocalGoodness.FrameData K F X π) {V : Model k K}
    (hV : ff.IsFrameOpen V) {A : Subalgebra k K} (hA : IsAffineChart A) (hAV : spec A ⊆ V) {R : Subalgebra k K}
    (hR : R ∈ spec A) :
    ∃ b ∈ A, IsUnitIn R b ∧ ∃ t ∈ A, t ≠ 0 ∧ ∀ R' ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away A b), pullback X π R' = spanIn R' {t} := by
  classical
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨S, hSA, hSgen⟩ := LocalGoodness.piGens_coherent hS ff hV hA hAV
  obtain ⟨T, hTS, hTfin, hTspan⟩ := hB.fin_span (hB.chart hA).1 hSA
  have hT' : ∀ R' ∈ spec A, pullback X π R' = spanIn R' T := by
    intro R' hR'
    have hle : A ≤ R' := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR'
    rw [hSgen R' hR', ← Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.spanIn_spanIn hle S, ← hTspan, Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.spanIn_spanIn hle T]
  obtain ⟨g, hg0, hg⟩ := LocalGoodness.pull_principal_of_isFrameOpen_of_isNormalVariety hS.2.2.2.2.1 ff hV R (hAV hR)
  have hRloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := (hB.spec_iff.1 hR).1
  have hRT : spanIn R T = spanIn R {g} := by rw [← hT' R hR, hg]
  obtain ⟨t, htT, ht0, htspan⟩ := hB.gen_of_princ hRloc hg0 hRT
  have hdivR : ∀ s ∈ T, s / t ∈ R := by
    intro s hs
    have hs' : s ∈ spanIn R {t} := by rw [← htspan]; exact Submodule.subset_span hs
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hs'
    have hr' : s = (r : K) * t := by rw [← hr]; rfl
    rw [hr', mul_div_assoc, div_self ht0, mul_one]
    exact r.2
  obtain ⟨b, hbA, hbU, hbT⟩ := hB.spread hR (hTfin.image fun s => s / t)
    (by rintro _ ⟨s, hs, rfl⟩; exact hdivR s hs)
  refine ⟨b, hbA, hbU, t, hSA (hTS htT), ht0, ?_⟩
  intro R' hR'
  have hb0 : b ≠ 0 := hbU.2.1
  have hR'A : R' ∈ spec A := LocalGoodness.spec_away_le hA hbA hb0 hR'
  have hle' : Desingularization.SemistableReduction.BirationalAlgebra.away A b ≤ R' := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR'
  rw [hT' R' hR'A]
  show ((Submodule.span R' T : Submodule R' K) : Set K) = ((Submodule.span R' {t} : Submodule R' K) : Set K)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro s hs
    have hst : s / t ∈ R' := hle' (hbT ⟨s, hs, rfl⟩)
    refine Submodule.mem_span_singleton.2 ⟨⟨s / t, hst⟩, ?_⟩
    show s / t * t = s
    field_simp
  · exact Submodule.span_mono (Set.singleton_subset_iff.2 htT)

theorem frameKummerField_kummer_abelian (ff : LocalGoodness.FrameData K F X π) (hr : ff.numEquations = 0) (La : LocalGoodness.DivisorList k K)
    (h : Fin La.length → K) {A : Subalgebra k E} {piA : Ideal A}
    (hD : KummerCharts.IsKummerDatum K A piA (LocalGoodness.toEFamily ff.equations) ff.rootDegree (LocalGoodness.toEFamily h) La.order) :
    K ≤ LocalGoodness.frameKummerField ff La h ∧ IsKummerRadicalExtension K (LocalGoodness.frameKummerField ff La h) ∧
      IsAbelianOverSubfield K (LocalGoodness.frameKummerField ff La h) := by
  refine ⟨fun x hx => KummerCharts.mem_kummerField_of_mem K _ _ _ _ hx, ?_, ?_⟩
  · refine ⟨La.length, h, La.order, hD.equationOrder_pos, fun a h0 => (hD.equation_mem_ne_zero a).2 (by simp [LocalGoodness.toEFamily, h0]), ?_⟩
    unfold LocalGoodness.frameKummerField KummerCharts.kummerField KummerCharts.kummerExtension
    congr 2
    ext z
    simp only [KummerCharts.kummerRoots, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨i, -⟩ | ⟨a, ha⟩)
      · have := i.2; omega
      · exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩
      exact Or.inr ⟨a, ha⟩
  · haveI := hD.isAlgClosed_base
    haveI := hD.charZero_base
    haveI := hD.isAlgClosed_ambient
    obtain ⟨-, hgal, hcomm, -⟩ := KummerCharts.kummerExtension_finite_isGalois_kummerCharacter_injective K (LocalGoodness.toEFamily ff.equations) ff.rootDegree (LocalGoodness.toEFamily h) La.order
      hD.isAlgClosed_base hD.charZero_base hD.isAlgClosed_ambient hD.rootDegree_pos hD.equationOrder_pos hD.frame_mem_ne_zero hD.equation_mem_ne_zero
    set L' := KummerCharts.kummerExtension K (LocalGoodness.toEFamily ff.equations) ff.rootDegree (LocalGoodness.toEFamily h) La.order with hL'
    haveI := hgal
    have key : ∀ (ρ : E ≃ₐ[K] E) (x : L'), ρ (x : E) = ((ρ.restrictNormal L' x : L') : E) := by
      intro ρ x
      exact (AlgEquiv.restrictNormal_commutes ρ L' x).symm
    intro σ τ z hz
    have hz' : z ∈ L' := hz
    set z' : L' := ⟨z, hz'⟩
    have h1 : σ (τ z) = (((σ.restrictNormal L' * τ.restrictNormal L') z' : L') : E) := by
      show σ (τ (z' : E)) = _
      rw [key τ z', key σ, AlgEquiv.mul_apply]
    have h2 : τ (σ z) = (((τ.restrictNormal L' * σ.restrictNormal L') z' : L') : E) := by
      show τ (σ (z' : E)) = _
      rw [key σ z', key τ, AlgEquiv.mul_apply]
    rw [h1, h2, hcomm]

theorem fg_integralClosureInField_of_spanning {A : Subalgebra k K} (hA : A.FG) {L : IntermediateField k E} (hKL : K ≤ L) (s : Finset E)
    (hs : ∀ x ∈ s, x ∈ integralClosureInField K A L)
    (hspan : ∀ x ∈ integralClosureInField K A L, x ∈ Submodule.span (Statement.mapToExtension K A) (s : Set E)) : (integralClosureInField K A L).FG := by
  classical
  obtain ⟨tA, htA⟩ := hA.map K.val
  have hAle : ∀ x ∈ Statement.mapToExtension K A, x ∈ integralClosureInField K A L := by
    intro x hx
    refine ⟨?_, hKL (LocalGoodness.mem_of_mem_toE K A x hx)⟩
    show IsIntegral (Statement.mapToExtension K A) x
    exact (isIntegral_algebraMap (R := Statement.mapToExtension K A) (A := E) (x := ⟨x, hx⟩))
  refine ⟨tA ∪ s, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    rw [Finset.coe_union] at hx
    rcases hx with hx | hx
    · exact hAle x (by rw [Statement.mapToExtension, ← htA]; exact Algebra.subset_adjoin hx)
    · exact hs x hx
  · intro x hx
    have hx' := hspan x hx
    have hTA : ∀ y ∈ Statement.mapToExtension K A, y ∈ Algebra.adjoin k ((↑(tA ∪ s) : Set E)) := by
      intro y hy
      have : y ∈ Algebra.adjoin k (tA : Set E) := by rw [htA]; exact hy
      exact Algebra.adjoin_mono (by rw [Finset.coe_union]; exact Set.subset_union_left) this
    refine Submodule.span_induction (p := fun y _ => y ∈ Algebra.adjoin k ((↑(tA ∪ s) : Set E)))
      (fun y hy => Algebra.subset_adjoin (by rw [Finset.coe_union]; exact Or.inr hy)) ?_ ?_ ?_ hx'
    · exact zero_mem _
    · intro y z _ _ hy hz; exact add_mem hy hz
    · intro a y _ hy
      rw [Algebra.smul_def]
      exact mul_mem (hTA _ a.2) hy

theorem etale_inclusion_congr {T1 T2 C1 C2 : Subalgebra k E} (h1 : T1 = T2) (h2 : C1 = C2) (hle1 : T1 ≤ C1)
    (hle2 : T2 ≤ C2) (het : (Subalgebra.inclusion hle1).toRingHom.Etale) :
    (Subalgebra.inclusion hle2).toRingHom.Etale := by
  subst h1 h2; exact het

theorem awayE_eq_awaySubalgebra (C : Subalgebra k E) (f : E) : InvariantIdeals.awayIn C f = Curves.GaloisCharts.awaySubalgebra k C f := by
  unfold InvariantIdeals.awayIn Curves.GaloisCharts.awaySubalgebra
  rw [Set.insert_eq, Set.union_comm]

theorem awayMap_etale_of_inclusion_etale {T C : Subalgebra k E} (hTC : T ≤ C) (g : T) (hg : (g : E) ≠ 0)
    (het : (Subalgebra.inclusion (awaySubalgebra_mono' hTC (x := (g : E))
      (y := (((Subalgebra.inclusion hTC).toRingHom g : C) : E)) rfl)).toRingHom.Etale) :
    (Localization.awayMap (Subalgebra.inclusion hTC).toRingHom g).Etale := by
  letI : Algebra T (Curves.GaloisCharts.awaySubalgebra k T (g : E)) := Curves.GaloisCharts.algebraAwaySub k T g
  haveI : IsLocalization.Away g (Curves.GaloisCharts.awaySubalgebra k T (g : E)) := Curves.GaloisCharts.isLocalization_awaySubalgebra k T g hg
  letI : Algebra C (Curves.GaloisCharts.awaySubalgebra k C (((Subalgebra.inclusion hTC).toRingHom g : C) : E)) :=
    Curves.GaloisCharts.algebraAwaySub k C ((Subalgebra.inclusion hTC).toRingHom g)
  haveI : IsLocalization.Away ((Subalgebra.inclusion hTC).toRingHom g)
      (Curves.GaloisCharts.awaySubalgebra k C (((Subalgebra.inclusion hTC).toRingHom g : C) : E)) :=
    Curves.GaloisCharts.isLocalization_awaySubalgebra k C ((Subalgebra.inclusion hTC).toRingHom g) hg
  let e0 : Localization.Away g ≃ₐ[T] Curves.GaloisCharts.awaySubalgebra k T (g : E) :=
    IsLocalization.algEquiv (Submonoid.powers g) _ _
  let e : Localization.Away ((Subalgebra.inclusion hTC).toRingHom g) ≃ₐ[C]
      Curves.GaloisCharts.awaySubalgebra k C (((Subalgebra.inclusion hTC).toRingHom g : C) : E) :=
    IsLocalization.algEquiv (Submonoid.powers ((Subalgebra.inclusion hTC).toRingHom g)) _ _
  have hcomp : (e.toRingHom).comp (Localization.awayMap (Subalgebra.inclusion hTC).toRingHom g) =
      (Subalgebra.inclusion (awaySubalgebra_mono' hTC (x := (g : E))
        (y := (((Subalgebra.inclusion hTC).toRingHom g : C) : E)) rfl)).toRingHom.comp e0.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    ext x
    simp only [RingHom.comp_apply, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
    rfl
  have heq : Localization.awayMap (Subalgebra.inclusion hTC).toRingHom g =
      (e.symm.toRingHom.comp (Subalgebra.inclusion (awaySubalgebra_mono' hTC (x := (g : E))
        (y := (((Subalgebra.inclusion hTC).toRingHom g : C) : E)) rfl)).toRingHom).comp e0.toRingHom := by
    ext y
    have := congrArg (fun φ => φ y) hcomp
    simp only [RingHom.comp_apply] at this ⊢
    rw [← this]
    exact (e.symm_apply_apply _).symm
  rw [heq]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e0.bijective)
    (RingHom.Etale.stableUnderComposition _ _ het (RingHom.Etale.of_bijective e.symm.bijective))

theorem spanIn_piGens_eq_of_principal [Desingularization.PerfectBaseField k] {A : Subalgebra k K} {f : K} (hfA : f ∈ A)
    (hf : ∀ R ∈ spec A, pullback X π R = spanIn R {f}) (C : Subalgebra k E) (hC : Statement.mapToExtension K A ≤ C) :
    spanIn C (LocalGoodness.piGens K X π A) = spanIn C {((f : K) : E)} := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hfP : ((f : K) : E) ∈ LocalGoodness.piGens K X π A :=
    ⟨f, hfA, fun R hR => by rw [hf R hR]; exact Submodule.subset_span rfl, rfl⟩
  show ((Submodule.span C (LocalGoodness.piGens K X π A) : Submodule C E) : Set E) =
    ((Submodule.span C {((f : K) : E)} : Submodule C E) : Set E)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨g, hg, hgR, rfl⟩
    have hgA : g ∈ spanIn A {f} := hB.span_local.2 fun R hR => by rw [← hf R hR]; exact hgR R hR
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hgA : g ∈ Submodule.span A {f})
    have hr' : g = (r : K) * f := by rw [← hr]; rfl
    have hrC : (((r : K) : E)) ∈ C := hC (Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩)
    refine Submodule.mem_span_singleton.2 ⟨⟨_, hrC⟩, ?_⟩
    show (((r : K) : E)) * ((f : K) : E) = ((g : K) : E)
    rw [hr']; push_cast; rfl
  · exact Submodule.span_mono (Set.singleton_subset_iff.2 hfP)

end

end Foliation.AllRanks.Global.Assembly
