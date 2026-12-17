import Foliation.AllRanks.Global.EtaleSpreading.PreGoodOfLocalCovers
import Foliation.AllRanks.Global.EtaleSpreading.TrivialisedAffineKummerData
import Foliation.AllRanks.Global.KummerCharts.KummerChartAdmissibleCover

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem isKummerDatum_of_adapted (hS : FoliationSetting K F X π) (P : StrongVGPoint K F X π) (V : Model k K) (hV : IsAdaptedNbhd P V)
    (A : Subalgebra k K) (hA : IsAffineChart A) (hAV : spec A ⊆ V) :
    KummerCharts.IsKummerDatum K (Statement.mapToExtension K A) (InvariantIdeals.boundaryIdeal (Statement.mapToExtension K A) (piGens K X π A)) (toEFamily P.equations) P.rootDegree
      (Fin.elim0 : Fin 0 → E) (Fin.elim0 : Fin 0 → ℕ) := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hc := Local.Uniformization.toE_fg_isIntegrallyClosed_of_isChart (K := K) hA
  have hm : 0 < P.rootDegree := P.isStronglyVeryGood_roots.1.1.1
  have hGn : ∀ i, toEFamily P.equations i = P.roots i ^ P.rootDegree := fun i => (P.isStronglyVeryGood_roots.1.1.2.2.1 i).symm
  refine ⟨hS.1, hS.2.1, hS.2.2.1, hc.2.1, hc.2.2.2, hc.1, hc.2.2.1, hm, fun a => a.elim0,
    fun i => ⟨(P.equations i).2, fun h0 => ?_⟩, fun a => a.elim0, ?_⟩
  · apply vgPoint_root_ne_zero P i
    have h2 : P.roots i ^ P.rootDegree = 0 := by rw [← hGn]; exact h0
    exact (pow_eq_zero_iff hm.ne').mp h2
  intro p hp hnot
  obtain ⟨c, hcP, hcp⟩ : ∃ c : Statement.mapToExtension K A, (c : E) ∈ piGens K X π A ∧ c ∉ p := by
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    apply hnot
    rw [InvariantIdeals.boundaryIdeal, Ideal.span_le]
    intro c hc
    exact hno c hc
  obtain ⟨f, hfA, hfpull, hcf⟩ := hcP
  let φ : A →+* Statement.mapToExtension K A := (Subalgebra.equivMapOfInjective A K.val Subtype.val_injective).toRingEquiv.toRingHom
  have hφ : ∀ a : A, ((φ a : Statement.mapToExtension K A) : E) = ((a : K) : E) := fun a => rfl
  let p₀ : Ideal A := p.comap φ
  have hp₀ : p₀.IsPrime := Ideal.comap_isPrime φ p
  have hRA : Desingularization.LogRegularModels.localizationAt A p₀ ∈ spec A := ⟨p₀, hp₀, rfl⟩
  have hRV : Desingularization.LogRegularModels.localizationAt A p₀ ∈ V := hAV hRA
  have hfp₀ : (⟨f, hfA⟩ : A) ∉ p₀ := by
    intro hmem
    apply hcp
    have : φ ⟨f, hfA⟩ = c := Subtype.ext (by rw [hφ]; exact hcf.symm)
    rw [← this]
    exact hmem
  have hf0 : f ≠ 0 := by
    rintro rfl
    apply hcp
    have : c = 0 := Subtype.ext (by rw [hcf]; rfl)
    rw [this]
    exact zero_mem p
  have hfinv : f⁻¹ ∈ Desingularization.LogRegularModels.localizationAt A p₀ := Algebra.subset_adjoin (Or.inr ⟨⟨f, hfA⟩, hfp₀, rfl⟩)
  have h1 : (1 : K) ∈ pullback X π (Desingularization.LogRegularModels.localizationAt A p₀) := by
    have hf := hfpull _ hRA
    have h2 := Submodule.smul_mem
      (Submodule.span (Desingularization.LogRegularModels.localizationAt A p₀) {g | ∃ R' ∈ X, Dominates (Desingularization.LogRegularModels.localizationAt A p₀) R' ∧ g ∈ π R'})
      (⟨f⁻¹, hfinv⟩ : Desingularization.LogRegularModels.localizationAt A p₀) hf
    rw [Subalgebra.smul_def, smul_eq_mul] at h2
    have h3 : ((⟨f⁻¹, hfinv⟩ : Desingularization.LogRegularModels.localizationAt A p₀) : K) * f = 1 := inv_mul_cancel₀ hf0
    rw [h3] at h2
    exact h2
  have hle : (Desingularization.LogRegularModels.localizationAt A p₀).map K.val ≤ Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) p := by
    rw [Desingularization.LogRegularModels.localizationAt, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨x, hx | ⟨b, hb, rfl⟩, rfl⟩
    · apply Algebra.subset_adjoin
      refine ⟨⟨(x : E), Subalgebra.mem_map.2 ⟨x, hx, rfl⟩⟩, 1, fun h1p => hp.ne_top ((Ideal.eq_top_iff_one p).2 h1p), ?_⟩
      simp
    · apply Algebra.subset_adjoin
      refine ⟨1, φ b, hb, ?_⟩
      simp [hφ]
  have htrans : ∀ g : K, g ∈ Desingularization.LogRegularModels.localizationAt A p₀ → (g : E) ∈ Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) p :=
    fun g hg => hle (Subalgebra.mem_map.2 ⟨g, hg, rfl⟩)
  have hunit : ∀ g : K, IsUnitIn (Desingularization.LogRegularModels.localizationAt A p₀) g →
      (g : E) ∈ Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) p ∧ (g : E)⁻¹ ∈ Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) p := by
    intro g hg
    refine ⟨htrans g hg.1, ?_⟩
    have := htrans g⁻¹ hg.2.2
    simpa using this
  obtain ⟨hZ, hG⟩ := centre_eq_iUnion_dataZeros hS P V hV
  refine ⟨fun i => hunit _ ?_, fun a => a.elim0⟩
  exact isUnitIn_of_mem_of_not_nonUnits (hG i _ hRV) (fun hn => ((hZ _ hRV).2 ⟨i, hn⟩) h1)

theorem normalizationIn_kprime_eq_kummerChart (hS : FoliationSetting K F X π) (P : StrongVGPoint K F X π) (A : Subalgebra k K) :
    InvariantIdeals.normalizationIn (Statement.mapToExtension K A) (kummerExtension K P.roots P.rootDegree) =
      KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily P.equations) P.rootDegree (Fin.elim0 : Fin 0 → E) (Fin.elim0 : Fin 0 → ℕ) := by
  have : IsAlgClosed k := hS.1
  have hm : 0 < P.rootDegree := P.isStronglyVeryGood_roots.1.1.1
  have hF := KummerCharts.kummerField_empty_eq_kummerExtension K (toEFamily P.equations) P.roots P.rootDegree (fun i => P.isStronglyVeryGood_roots.1.1.2.2.1 i)
    (fun z hz => KummerCharts.mem_intermediateField_of_pow_eq_one K hm hz)
  unfold KummerCharts.kummerChart InvariantIdeals.normalizationIn
  rw [hF]

theorem isAdmissibleCover_of_adapted (hS : FoliationSetting K F X π) (P : StrongVGPoint K F X π) (V : Model k K) (hV : IsAdaptedNbhd P V)
    (A : Subalgebra k K) (hA : IsAffineChart A) (hAV : spec A ⊆ V) :
    InvariantIdeals.IsAdmissibleCover (Statement.mapToExtension K A) (InvariantIdeals.normalizationIn (Statement.mapToExtension K A) (kummerExtension K P.roots P.rootDegree)) (piGens K X π A) := by
  rw [normalizationIn_kprime_eq_kummerChart hS P A]
  exact KummerCharts.kummerChart_isAdmissibleCover K (Statement.mapToExtension K A) (piGens K X π A) (toEFamily P.equations) P.rootDegree (Fin.elim0 : Fin 0 → E)
    (Fin.elim0 : Fin 0 → ℕ) (isKummerDatum_of_adapted hS P V hV A hA hAV) (piGens_subset K X π A)

variable (K F X π)

def AdaptedChartsNormalisationGood : Prop :=
  FoliationSetting K F X π → ∀ (P : StrongVGPoint K F X π) (V : Model k K), IsAdaptedNbhd P V →
    ∀ y' ∈ V, ∃ A : Subalgebra k K, IsAffineChart A ∧ y' ∈ spec A ∧ spec A ⊆ V ∧
      InvariantIdeals.IsFoliationGood K F (InvariantIdeals.normalizationIn (Statement.mapToExtension K A) (kummerExtension K P.roots P.rootDegree)) (piGens K X π A)

theorem adaptedPreGood_of_adaptedChartsNormalisationGood (h : AdaptedChartsNormalisationGood K F X π) : AdaptedNbhdIsPreGood K F X π := by
  apply adaptedPreGood_of_zariskiLocalGoodCovers
  intro hS P V hV y' hy'
  obtain ⟨A, hA, hyA, hAV, hg⟩ := h hS P V hV y' hy'
  exact ⟨A, hA, hyA, hAV, isAdmissibleCover_of_adapted hS P V hV A hA hAV, hg⟩

end Foliation.AllRanks.Global.EtaleSpreading
