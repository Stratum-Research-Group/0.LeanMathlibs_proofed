import Foliation.AllRanks.Global.EtaleSpreading.NormalisationAdmissible
import Foliation.AllRanks.Global.LocalGoodness.PiPrincipalNearPoints
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceCriteria

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem vgPoint_model_dominates_base (P : StrongVGPoint K F X π) : ∀ R ∈ P.model, ∃ R₀ ∈ X, Dominates R R₀ := by
  intro R hR
  obtain ⟨J0, -, -, hWeq, -⟩ := P.isNormalizedBlowupModel
  rw [hWeq] at hR
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd0⟩ := hR
  exact ⟨R₀, hR₀, hd0⟩

theorem centre_principal_on_adapted (P : StrongVGPoint K F X π) {V : Model k K} (hV : IsAdaptedNbhd P V) :
    ∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ pullback X π R = spanIn R {g} := by
  intro R hR
  obtain ⟨J0, -, -, -, hprinc⟩ := P.isNormalizedBlowupModel
  exact hprinc R (hV.1.1 hR)

theorem piGens_away_eq_on_adapted [Desingularization.PerfectBaseField k] (hS : FoliationSetting K F X π) (P : StrongVGPoint K F X π) {V : Model k K}
    (hV : IsAdaptedNbhd P V) {A : Subalgebra k K} (hA : IsAffineChart A) (hAV : spec A ⊆ V) {f : K} (hfA : f ∈ A)
    (hf0 : f ≠ 0) (C : Subalgebra k E) (hC : Statement.mapToExtension K (away A f) ≤ C) :
    spanIn C (piGens K X π (away A f)) = spanIn C (piGens K X π A) := by
  have hX : IsNormalVariety X := hS.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := hS.2.2.2.2.2.2.1
  have hOver : LiesOver (spec A) X := fun R hR => vgPoint_model_dominates_base P R (hV.1.1 (hAV hR))
  obtain ⟨S, -, hSA, -, hSgen⟩ :=
    ((ChartProperties.idealSheafAxioms k).pull_idl hX (LocalGoodness.isOpenIn_spec_self hA) hOver hπ).1 A hA subset_rfl
  have hAle : A ≤ away A f := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hspec := spec_away_le hA hfA hf0
  have hSpi : ∀ s ∈ S, ((s : K) : E) ∈ piGens K X π A := fun s hs =>
    ⟨s, hSA hs, fun R hR => by rw [hSgen R hR]; exact Submodule.subset_span hs, rfl⟩
  apply Set.Subset.antisymm
  · show ((Submodule.span C (piGens K X π (away A f)) : Submodule C E) : Set E) ⊆
      (Submodule.span C (piGens K X π A) : Set E)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro x ⟨g, hg, hgR, rfl⟩
    have hgS : g ∈ spanIn (away A f) S :=
      (ChartProperties.subalgebraSpectrumProperties k).span_local.2 fun R hR => by rw [← hSgen R (hspec hR)]; exact hgR R hR
    have hgS' : g ∈ Submodule.span (away A f) S := hgS
    refine Submodule.span_induction (p := fun y _ => ((y : K) : E) ∈ (Submodule.span C (piGens K X π A) : Set E))
      (fun y hy => Submodule.subset_span (hSpi y hy)) ?_ ?_ ?_ hgS'
    · simp
    · intro y z _ _ hy hz
      have := (Submodule.span C (piGens K X π A)).add_mem hy hz
      simpa using this
    · intro a y _ hy
      have haC : ((a : K) : E) ∈ C := hC ⟨(a : K), a.2, rfl⟩
      have := (Submodule.span C (piGens K X π A)).smul_mem (⟨((a : K) : E), haC⟩ : C) hy
      rw [Subalgebra.smul_def] at this ⊢
      simpa using this
  · show ((Submodule.span C (piGens K X π A) : Submodule C E) : Set E) ⊆
      (Submodule.span C (piGens K X π (away A f)) : Set E)
    apply Submodule.span_mono
    rintro x ⟨g, hg, hgR, rfl⟩
    exact ⟨g, hAle hg, fun R hR => hgR R (hspec hR), rfl⟩

theorem normalizationIn_away_eq_on_adapted [Desingularization.PerfectBaseField k] (hS : FoliationSetting K F X π) (P : StrongVGPoint K F X π) {V : Model k K}
    (hV : IsAdaptedNbhd P V) {A : Subalgebra k K} (hA : IsAffineChart A) (hAV : spec A ⊆ V) {f : K} (hfA : f ∈ A)
    (hf0 : f ≠ 0) :
    InvariantIdeals.normalizationIn (Statement.mapToExtension K (away A f)) (kummerExtension K P.roots P.rootDegree) =
      InvariantIdeals.awayIn (InvariantIdeals.normalizationIn (Statement.mapToExtension K A) (kummerExtension K P.roots P.rootDegree)) (f : E) := by
  have hAle : A ≤ away A f := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hle : Statement.mapToExtension K A ≤ Statement.mapToExtension K (away A f) := Subalgebra.map_mono hAle
  have hch : IsAffineChart (away A f) := ((ChartProperties.subalgebraSpectrumProperties k).away_chart hA hfA hf0).1
  have hk3 := KummerCharts.kummerChartBaseChangeOpen K (Statement.mapToExtension K A) (InvariantIdeals.boundaryIdeal (Statement.mapToExtension K A) (piGens K X π A)) (toEFamily P.equations) P.rootDegree
    (Fin.elim0 : Fin 0 → E) (Fin.elim0 : Fin 0 → ℕ) (isKummerDatum_of_adapted hS P V hV A hA hAV)
    (Statement.mapToExtension K (away A f)) hle (mem_of_mem_toE K _) (hch.1.map _) (fun Q hQ => localizationAt_away_eq hfA hf0 hle Q hQ)
  rw [normalizationIn_kprime_eq_kummerChart hS P, normalizationIn_kprime_eq_kummerChart hS P, hk3.2,
    awayIn_eq_sup (fun x hx => KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ (mem_of_mem_toE K A) hx)]

variable (K F X π)

def AdaptedChartsGoodStar : Prop :=
  FoliationSetting K F X π → ∀ (P : StrongVGPoint K F X π) (V : Model k K), IsAdaptedNbhd P V →
    ∀ A : Subalgebra k K, IsAffineChart A → spec A ⊆ V →
      InvariantIdeals.IsFoliationGoodProjective K F (InvariantIdeals.normalizationIn (Statement.mapToExtension K A) (kummerExtension K P.roots P.rootDegree)) (piGens K X π A)

theorem adaptedChartsNormalisationGood_of_goodStar (h : AdaptedChartsGoodStar K F X π) : AdaptedChartsNormalisationGood K F X π := by
  intro hS P V hV y' hy'
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨A₀, hA₀, hyA₀, hA₀V⟩ := hV.1.2 y' hy'
  have hadm := isAdmissibleCover_of_adapted hS P V hV A₀ hA₀ hA₀V
  have hG := h hS P V hV A₀ hA₀ hA₀V
  obtain ⟨p, hp, rfl⟩ := hyA₀
  let e : A₀ ≃ₐ[k] Statement.mapToExtension K A₀ := Subalgebra.equivMapOfInjective A₀ K.val Subtype.val_injective
  let Pp : Ideal (Statement.mapToExtension K A₀) := p.comap e.symm.toRingEquiv.toRingHom
  have hPp : Pp.IsPrime := Ideal.IsPrime.comap _
  obtain ⟨g, hgP, -, hgood⟩ :=
    exists_good_away piLocallyPrincipalNbhd hS (centre_principal_on_adapted P hV) (identityEtaleNbhd hA₀ hA₀V) hadm hG Pp hPp
  set a : A₀ := e.symm g with ha
  have hga : e a = g := e.apply_symm_apply g
  have hgf : ((g : Statement.mapToExtension K A₀) : E) = (((a : A₀) : K) : E) := (congrArg (fun x : Statement.mapToExtension K A₀ => (x : E)) hga).symm
  have hap : a ∉ p := hgP
  have hU : IsUnitIn (Desingularization.LogRegularModels.localizationAt A₀ p) (a : K) := (AwaySubalgebras.isUnitIn_localizationAt_iff hp a).2 hap
  have hf0 : ((a : A₀) : K) ≠ 0 := hU.2.1
  have hch := (ChartProperties.subalgebraSpectrumProperties k).away_chart hA₀ a.2 hf0
  have hsub : spec (away A₀ (a : K)) ⊆ V := (spec_away_le hA₀ a.2 hf0).trans hA₀V
  refine ⟨away A₀ (a : K), hch.1, ?_, hsub, ?_⟩
  · rw [hch.2]
    exact ⟨⟨p, hp, rfl⟩, hU⟩
  · have h4 : InvariantIdeals.IsFoliationGood K F (InvariantIdeals.awayIn (InvariantIdeals.normalizationIn (Statement.mapToExtension K A₀) (kummerExtension K P.roots P.rootDegree)) (((a : A₀) : K) : E))
        (piGens K X π A₀) := by
      rw [← hgf]; exact hgood
    rw [← normalizationIn_away_eq_on_adapted hS P hV hA₀ hA₀V a.2 hf0] at h4
    have hle : Statement.mapToExtension K (away A₀ (a : K)) ≤
        InvariantIdeals.normalizationIn (Statement.mapToExtension K (away A₀ (a : K))) (kummerExtension K P.roots P.rootDegree) :=
      InvariantIdeals.le_admissibleCover (isAdmissibleCover_of_adapted hS P V hV _ hch.1 hsub)
    exact isGood_congr (piGens_away_eq_on_adapted hS P hV hA₀ hA₀V a.2 hf0 _ hle).symm h4

end Foliation.AllRanks.Global.EtaleSpreading
