import Foliation.AllRanks.Global.LocalGoodness.TrivialisedAffineKummerData
import Foliation.AllRanks.Global.EtaleSpreading.CentreIsUnionOfDataZeros
import Foliation.AllRanks.Global.EtaleSpreading.BadLocusIsFrame
namespace Foliation.AllRanks.Global.EtaleSpreading end Foliation.AllRanks.Global.EtaleSpreading

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem _root_.Foliation.AllRanks.Global.EtaleSpreading.isKummerDatum_of_trivAffine : TrivializedAffineKummerData K F X π := by
  have h1a : EtaleSpreading.BoundaryLocusIsFrame K F X π := EtaleSpreading.badLocusClosedInCentre K F X π
  intro hS ff V La A h hL htr
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hc := Local.Uniformization.toE_fg_isIntegrallyClosed_of_isChart (K := K) htr.1
  refine ⟨hS.1, hS.2.1, hS.2.2.1, hc.2.1, hc.2.2.2, hc.1, hc.2.2.1, ff.rootDegree_pos, fun a => (hL.2 a).2.2,
    fun i => ⟨(ff.equations i).2, fun h0 => ff.equations_ne_zero i (Subtype.ext h0)⟩,
    fun a => ⟨(h a).2, fun h0 => (htr.2.2 a).1 (Subtype.ext h0)⟩, ?_⟩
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
  have hRV : Desingularization.LogRegularModels.localizationAt A p₀ ∈ V := htr.2.1 hRA
  have hfp₀ : (⟨f, hfA⟩ : A) ∉ p₀ := by
    intro hm
    apply hcp
    have : φ ⟨f, hfA⟩ = c := Subtype.ext (by rw [hφ]; exact hcf.symm)
    rw [← this]
    exact hm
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
  have hnB := not_isOverResidualLocus_of_one_mem_pull h1a hS ff hL.1 hRV h1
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
  have hRξ : Desingularization.LogRegularModels.localizationAt A p₀ ∈ ff.Vξ := by
    obtain ⟨W', hw1, hw2⟩ := hL.1
    rcases Set.eq_empty_or_nonempty ff.residualLocus with hB | hB
    · exact (hw2 hB).2.1 hRV
    · exact (hw1 hB).2.2 _ hRV hnB
  obtain ⟨hZ, hG⟩ := EtaleSpreading.centre_eq_iUnion_dataZeros hS ff.toStrongVGPoint ff.Vξ (EtaleSpreading.frame_isAdaptedNbhd ff)
  dsimp only [FrameData.toStrongVGPoint] at hZ hG
  refine ⟨fun i => hunit _ ?_, fun a => hunit _ ?_⟩
  · refine isUnitIn_of_mem_of_not_nonUnits (hG i _ hRξ) (fun hn => ?_)
    exact ((hZ _ hRξ).2 ⟨i, hn⟩) h1
  · have hDz := (hL.2 a).2.1 _ hRV hnB
    have heq := (htr.2.2 a).2 _ hRA
    have := GluingBlowupData.isUnitIn_div_of_spanIn_eq (one_ne_zero) (heq.symm.trans hDz)
    simpa using this

section

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

end
