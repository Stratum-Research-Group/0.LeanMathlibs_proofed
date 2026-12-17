import Foliation.AllRanks.Global.InvariantIdeals.EtaleIntegralQuotients
import Foliation.AllRanks.Global.Stages.RootChartEtaleBaseChangeProof
import Foliation.AllRanks.Global.FieldCriterion.TransportOfGoodCovers
import Foliation.AllRanks.Global.FieldCriterion.TowerClaimFromLocalFields
import Foliation.AllRanks.Global.FieldCriterion.ConjugateEtaleCharts
import Foliation.AllRanks.Global.FieldCriterion.ValuationRingsContainingNormalisations
import Foliation.AllRanks.Global.FieldCriterion.NormalizationLocalAlongEtaleMap
import Foliation.AllRanks.Global.Stages.IntegrallyClosedSubalgebra
import Foliation.AllRanks.Global.KummerCharts.KummerChartNormal
import Foliation.AllRanks.Global.InvariantIdeals.LocalizationAwayLemmas
import Foliation.AllRanks.Global.InvariantIdeals.EtaleBaseChangeStabilityClause

noncomputable section

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification
open Statement.RationalCharts

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegrallyClosed_iff_isIntClosedInFracE (C : Subalgebra k E) : IsIntegrallyClosed C ↔ Stages.IsIntClosedInFracE C := by
  rw [KummerCharts.isIntegrallyClosed_subalgebra_iff]
  exact ⟨fun h x hx hi => h x hi hx, fun h x hi hx => h x hx hi⟩

theorem mem_prime_iff_mem_nonUnits_locAt {L : Type u} [Field L] [Algebra k L] {A : Subalgebra k L} {p : Ideal A} (hp : p.IsPrime)
    (a : A) : a ∈ p ↔ (a : L) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A p) := by
  constructor
  · intro ha
    have h1 : (1 : A) ∉ p := fun h1 => hp.ne_top ((Ideal.eq_top_iff_one p).2 h1)
    have h := FieldCriterion.quotient_mem_nonUnits_localizationAt hp ha h1
    simpa using h
  · intro hN
    obtain ⟨x, y, hx, hy, hxy⟩ := FieldCriterion.exists_quotient_of_mem_nonUnits_localizationAt hp hN
    have hy0 : (y : L) ≠ 0 := by
      intro h0
      apply hy
      rw [show y = 0 from Subtype.ext (by simpa using h0)]
      exact p.zero_mem
    have e : a * y = x := Subtype.ext (by
      show (a : L) * (y : L) = (x : L)
      rw [hxy, div_mul_cancel₀ _ hy0])
    have hm : a * y ∈ p := by rw [e]; exact hx
    rcases hp.mem_or_mem hm with h | h
    · exact h
    · exact absurd h hy

theorem mem_idealSet_iff {B : Subalgebra k E} {Q : Ideal B} {x : E} (hx : x ∈ B) :
    x ∈ Stages.idealSet Q ↔ (⟨x, hx⟩ : B) ∈ Q := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    rw [← this]
    exact hy
  · intro h
    exact ⟨_, h, rfl⟩

theorem mem_adjoin_of_toE_isChart_le (K : IntermediateField k E) {B0 : Subalgebra k K} (hB0 : IsAffineChart B0) {C : Subalgebra k E}
    (hle : Statement.mapToExtension K B0 ≤ C) (x : K) : (x : E) ∈ IntermediateField.adjoin k (C : Set E) := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hB0.2.1 x
  have haC : ((a : K) : E) ∈ C := hle (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)
  have hbC : ((b : K) : E) ∈ C := hle (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩)
  have e : ((a / b : K) : E) = (a : E) / (b : E) := map_div₀ K.val a b
  rw [e]
  exact IntermediateField.div_mem _ (IntermediateField.subset_adjoin k _ haC)
    (IntermediateField.subset_adjoin k _ hbC)

theorem exists_prime_awayE_comap_eq {A : Subalgebra k E} (p : Ideal A) (hp : p.IsPrime) {f : E} (hfA : f ∈ A) (hf0 : f ≠ 0)
    (hfp : (⟨f, hfA⟩ : A) ∉ p) :
    ∃ p1 : Ideal (awayIn A f), p1.IsPrime ∧ ∀ x : E, ∀ hx : x ∈ A,
      ((⟨x, KummerCharts.le_awayIn A f hx⟩ : awayIn A f) ∈ p1 ↔ (⟨x, hx⟩ : A) ∈ p) := by
  letI := (Subalgebra.inclusion (KummerCharts.le_awayIn A f)).toRingHom.toAlgebra
  obtain ⟨hpr, htr⟩ := isPrime_map_awayIn p hp hfA hf0 hfp
  refine ⟨_, hpr, fun x hx => (htr ⟨x, KummerCharts.le_awayIn A f hx⟩ 0 (by simpa using hx)).trans ?_⟩
  exact Iff.of_eq (congrArg (· ∈ p) (Subtype.ext (by simp)))

set_option maxHeartbeats 1000000 in

theorem normE_adjoin_union_etale {B C1 C2 : Subalgebra k E} (h1 : B ≤ C1) (het : IsEtaleOver B C2) (hC1 : IsIntegrallyClosed C1) :
    C1 ≤ Stages.normE (Algebra.adjoin k ((C1 : Set E) ∪ C2)) ∧
    C2 ≤ Stages.normE (Algebra.adjoin k ((C1 : Set E) ∪ C2)) ∧
    IsEtaleOver C1 (Stages.normE (Algebra.adjoin k ((C1 : Set E) ∪ C2))) := by
  obtain ⟨h2, het2⟩ := het
  have hsub : ∀ x ∈ Algebra.adjoin k ((C1 : Set E) ∪ C2), x ∈ Stages.normE (Algebra.adjoin k ((C1 : Set E) ∪ C2)) := by
    intro x hx
    refine Algebra.mem_inf.2 ⟨?_, IntermediateField.subset_adjoin k _ hx⟩
    exact isIntegral_algebraMap (R := Algebra.adjoin k ((C1 : Set E) ∪ C2)) (A := E) (x := ⟨x, hx⟩)
  have hC1D : C1 ≤ Stages.normE (Algebra.adjoin k ((C1 : Set E) ∪ C2)) :=
    fun x hx => hsub x (Algebra.subset_adjoin (Or.inl hx))
  have hC2D : C2 ≤ Stages.normE (Algebra.adjoin k ((C1 : Set E) ∪ C2)) :=
    fun x hx => hsub x (Algebra.subset_adjoin (Or.inr hx))
  have hF : IntermediateField.adjoin k ((Algebra.adjoin k ((C1 : Set E) ∪ C2) : Subalgebra k E) : Set E) ≤
      IntermediateField.adjoin k ((IntermediateField.adjoin k (C1 : Set E) : Set E) ∪ C2) := by
    rw [IntermediateField.adjoin_le_iff]
    have h : Algebra.adjoin k ((C1 : Set E) ∪ C2) ≤
        (IntermediateField.adjoin k ((IntermediateField.adjoin k (C1 : Set E) : Set E) ∪ C2)).toSubalgebra := by
      refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · intro y hy
        exact IntermediateField.subset_adjoin k _ (Or.inl (IntermediateField.subset_adjoin k _ hy))
      · intro y hy
        exact IntermediateField.subset_adjoin k _ (Or.inr hy)
    exact h
  refine ⟨hC1D, hC2D, hC1D, ?_⟩
  exact Stages.EtaleBaseChange.isEtaleInclusion_of_integral_compositum B C1 C2 (Stages.normE (Algebra.adjoin k ((C1 : Set E) ∪ C2)))
    (IntermediateField.adjoin k (C1 : Set E)) h1 h2 het2
    (fun x hx => IntermediateField.subset_adjoin k _ hx)
    (fun x hx hi => ((isIntegrallyClosed_iff_isIntClosedInFracE C1).1 hC1) x (FieldCriterion.mem_fracE_of_mem_adjoin hx) hi)
    hC1D hC2D
    (fun T hT1 hT2 x hx => isIntegral_mono_subalgebra' (Algebra.adjoin_le (Set.union_subset hT1 hT2)) (Algebra.mem_inf.1 hx).1)
    (fun x hx => hF (Algebra.mem_inf.1 hx).2)

set_option maxHeartbeats 1000000 in

theorem le_fibreProductNormalization_and_etale (K : IntermediateField k E) (σ : E ≃ₐ[K] E) (B0 : Subalgebra k K) {A1 A2 : Subalgebra k E}
    (het1 : IsEtaleOver (Statement.mapToExtension K B0) A1) (het2 : IsEtaleOver (Statement.mapToExtension K B0) A2) (hic1 : IsIntegrallyClosed A1)
    (hic2 : IsIntegrallyClosed A2) (hfg2 : A2.FG) :
    A1 ≤ Stages.fibreProductNormalization K A1 A2 σ ∧ IsEtaleOver A1 (Stages.fibreProductNormalization K A1 A2 σ) ∧
      IsEtaleOver (Stages.autImage K σ A2) (Stages.fibreProductNormalization K A1 A2 σ) ∧ IsIntegrallyClosed (Stages.fibreProductNormalization K A1 A2 σ) := by
  have hets : IsEtaleOver (Statement.mapToExtension K B0) (Stages.autImage K σ A2) := by
    have h := FieldCriterion.isEtaleOver_autImage K σ (A := Statement.mapToExtension K B0) (D := A2) het2
    rw [FieldCriterion.autImage_toE_eq_self] at h
    exact h
  have hics : IsIntegrallyClosed (Stages.autImage K σ A2) := by
    have h := Stages.isNormalDomE_autImage K σ (B := A2) ⟨hfg2, (isIntegrallyClosed_iff_isIntClosedInFracE A2).1 hic2⟩
    exact (isIntegrallyClosed_iff_isIntClosedInFracE _).2 h.2
  obtain ⟨hA1D, -, hetL⟩ := normE_adjoin_union_etale het1.1 hets hic1
  obtain ⟨-, -, hetR⟩ := normE_adjoin_union_etale hets.1 het1 hics
  rw [Set.union_comm] at hetR
  exact ⟨hA1D, hetL, hetR, (isIntegrallyClosed_iff_isIntClosedInFracE _).2 (Stages.isIntClosedInFracE_normE _)⟩

set_option maxHeartbeats 4000000 in

theorem exists_etaleNeighborhood_fibreProduct_at_prime [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (K : IntermediateField k E)
    (hKE : Algebra.IsAlgebraic K E) (V : Model k K) (N : EtaleNeighborhood K V) (Nal : Subalgebra k K → EtaleNeighborhood K V)
    (hNal : ∀ R ∈ V, (Nal R).LiesOver R) (p : Ideal N.etaleRing) (hp : p.IsPrime) :
    ∃ (A' : Subalgebra k E) (R : Subalgebra k K) (σ : E ≃ₐ[K] E), R ∈ V ∧
      (IsEtaleOver N.etaleRing A' ∧ IsIntegrallyClosed A' ∧ IsEtaleOver ((Nal R).etaleRing.map (σ.toAlgHom.restrictScalars k)) A') ∧
      (∀ J : IdealSheaf k K, IsCoherentIdeal V J → spanIn A' (sectionsOnPiece K J N.piece) = spanIn A' (sectionsOnPiece K J (Nal R).piece)) ∧
      ∃ q : Ideal A', q.IsPrime ∧ ∀ x : N.etaleRing, (x ∈ p ↔ ∀ hx : (x : E) ∈ A', (⟨x, hx⟩ : A') ∈ q) := by
  classical
  have hbase := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hinB : ∀ b : K, b ∈ N.piece → (b : E) ∈ N.etaleRing := fun b hb => N.piece_le_etaleRing (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩)

  haveI := hp
  let φ : N.piece →+* N.etaleRing := ((Subalgebra.inclusion N.piece_le_etaleRing).comp (K.val.subalgebraMap N.piece)).toRingHom
  obtain ⟨p0, hp0, hmem0⟩ : ∃ p0 : Ideal N.piece, p0.IsPrime ∧
      ∀ b : K, ∀ hb : b ∈ N.piece, ((b : E) ∈ Stages.idealSet p ↔ (⟨b, hb⟩ : N.piece) ∈ p0) :=
    ⟨p.comap φ, Ideal.IsPrime.comap φ, fun b hb => by rw [mem_idealSet_iff (hinB b hb)]; rfl⟩
  obtain ⟨R0, hR0⟩ : ∃ R0 : Subalgebra k K, R0 = Desingularization.LogRegularModels.localizationAt N.piece p0 := ⟨_, rfl⟩
  have hR0s : R0 ∈ spec N.piece := ⟨p0, hp0, hR0⟩
  have hR0V : R0 ∈ V := N.spec_piece_subset hR0s
  have htrN : ∀ b : K, b ∈ N.piece → ((b : E) ∈ Stages.idealSet p ↔ b ∈ nonUnits R0) := by
    intro b hb
    rw [hmem0 b hb, hR0]
    exact mem_prime_iff_mem_nonUnits_locAt hp0 ⟨b, hb⟩

  obtain ⟨hR0M, q, hq, hqtr⟩ := hNal R0 hR0V
  obtain ⟨f, hfB, g, hgB, hfU, hgU, hfg⟩ := hbase.refine N.isChart_piece (Nal R0).isChart_piece hR0s hR0M
  have hf0 : f ≠ 0 := hfU.2.1
  have hg0 : g ≠ 0 := hgU.2.1
  have hfE0 : (f : E) ≠ 0 := fun h => hf0 (by simpa using h)
  have hgE0 : (g : E) ≠ 0 := fun h => hg0 (by simpa using h)
  have hfA : (f : E) ∈ N.etaleRing := hinB f hfB
  have hgA : (g : E) ∈ (Nal R0).etaleRing := (Nal R0).piece_le_etaleRing (Subalgebra.mem_map.2 ⟨g, hgB, rfl⟩)
  have hB0ch : IsAffineChart (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f) := (hbase.away_chart N.isChart_piece hfB hf0).1
  have hNBR0 : N.piece ≤ R0 := by
    rw [hR0]
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hB0R : Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f ≤ R0 := by
    show Algebra.adjoin k ((N.piece : Set K) ∪ {f⁻¹}) ≤ R0
    exact Algebra.adjoin_le (Set.union_subset (fun x hx => hNBR0 hx) (Set.singleton_subset_iff.2 hfU.2.2))
  have het1 : IsEtaleOver (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f)) (awayIn N.etaleRing f) := by
    have h := FieldCriterion.isEtaleOver_awayIn ⟨N.piece_le_etaleRing, N.etale⟩ (FieldCriterion.mem_toE hfB) hfE0
    rw [← FieldCriterion.toE_away] at h
    exact h
  have het2 : IsEtaleOver (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f)) (awayIn (Nal R0).etaleRing g) := by
    have h := FieldCriterion.isEtaleOver_awayIn ⟨(Nal R0).piece_le_etaleRing, (Nal R0).etale⟩ (FieldCriterion.mem_toE hgB) hgE0
    rw [← FieldCriterion.toE_away, ← hfg] at h
    exact h
  have hic1 : IsIntegrallyClosed (awayIn N.etaleRing f) := isIntegrallyClosed_awayIn N.isIntegrallyClosed hfA hfE0
  have hic2 : IsIntegrallyClosed (awayIn (Nal R0).etaleRing g) :=
    isIntegrallyClosed_awayIn (Nal R0).isIntegrallyClosed hgA hgE0
  have hfgB0 : (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f)).FG := hB0ch.1.map _
  have hfg1 : (awayIn N.etaleRing f).FG := fg_of_isEtaleOver hfgB0 het1
  have hfg2 : (awayIn (Nal R0).etaleRing g).FG := fg_of_isEtaleOver hfgB0 het2

  have hfp : (⟨(f : E), hfA⟩ : N.etaleRing) ∉ p := fun h => ((htrN f hfB).1 ((mem_idealSet_iff hfA).2 h)).2 hfU
  obtain ⟨p1, hp1, htr1⟩ := exists_prime_awayE_comap_eq p hp hfA hfE0 hfp
  have hgq : (⟨(g : E), hgA⟩ : (Nal R0).etaleRing) ∉ q := fun h => ((hqtr g hgB).1 h).2 hgU
  obtain ⟨q2, hq2, htr2⟩ := exists_prime_awayE_comap_eq q hq hgA hgE0 hgq

  have hlo1 : Stages.LiesOverPoint K (awayIn N.etaleRing f) p1 R0 := by
    have h := FieldCriterion.liesOver_of_trace K hp0 hp1 (N.piece_le_etaleRing.trans (KummerCharts.le_awayIn _ _)) (fun b hb => by
      rw [mem_idealSet_iff (KummerCharts.le_awayIn _ _ (hinB b hb)), htr1 _ (hinB b hb), ← mem_idealSet_iff (hinB b hb), ← hR0]
      exact htrN b hb)
    rw [← hR0] at h
    exact h
  obtain ⟨p', hp', hR0eq⟩ := hR0M
  have hlo2 : Stages.LiesOverPoint K (awayIn (Nal R0).etaleRing g) q2 R0 := by
    have hinM : ∀ b : K, b ∈ (Nal R0).piece → (b : E) ∈ (Nal R0).etaleRing :=
      fun b hb => (Nal R0).piece_le_etaleRing (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩)
    have h := FieldCriterion.liesOver_of_trace K hp' hq2 ((Nal R0).piece_le_etaleRing.trans (KummerCharts.le_awayIn _ _)) (fun b hb => by
      rw [mem_idealSet_iff (KummerCharts.le_awayIn _ _ (hinM b hb)), htr2 _ (hinM b hb), ← hR0eq]
      exact hqtr b hb)
    rw [← hR0eq] at h
    exact h

  haveI : IsNoetherianRing (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f) := (hbase.chart hB0ch).1
  have hKA1 := mem_adjoin_of_toE_isChart_le K hB0ch het1.1
  have hKA2 := mem_adjoin_of_toE_isChart_le K hB0ch het2.1
  have hRL : ∀ C : Subalgebra k E, (∀ x : K, (x : E) ∈ IntermediateField.adjoin k (C : Set E)) →
      ∀ r ∈ Statement.mapToExtension K R0, r ∈ IntermediateField.adjoin k (C : Set E) := by
    rintro C hC _ ⟨x, -, rfl⟩
    exact hC x
  obtain ⟨M1, hM1, hloc1⟩ := exists_maximal_integralClosureIn_locE_eq_of_etale K (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f) R0 hB0R (awayIn N.etaleRing f) het1.1 het1.2
    ((isIntegrallyClosed_iff_isIntClosedInFracE _).1 hic1) p1 hp1 (hRL _ hKA1) hlo1
  obtain ⟨M2, hM2, hloc2⟩ := exists_maximal_integralClosureIn_locE_eq_of_etale K (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f) R0 hB0R (awayIn (Nal R0).etaleRing g) het2.1 het2.2
    ((isIntegrallyClosed_iff_isIntClosedInFracE _).1 hic2) q2 hq2 (hRL _ hKA2) hlo2

  obtain ⟨hlocR, -, -, -, hFR, hICR, -⟩ := hbase.pt ⟨N.piece, N.isChart_piece, hR0s⟩
  haveI : IsLocalRing R0 := hbase.loc_iff.1 hlocR

  obtain ⟨σ, P, hP, hP1, -⟩ := Stages.existsFibrePrimeOverCentres (k := k) (E := E) inferInstance inferInstance K hKE R0
    hICR hFR (awayIn N.etaleRing f) (awayIn (Nal R0).etaleRing g) hKA1 hKA2 (finiteDimensional_adjoin_of_fg_of_isAlgebraic K hKE _ hfg1) (finiteDimensional_adjoin_of_fg_of_isAlgebraic K hKE _ hfg2)
    p1 q2 hp1 hq2 M1 M2 hM1 hM2 hloc1 hloc2
  obtain ⟨hA1D, hetL, hetR, hicD⟩ := le_fibreProductNormalization_and_etale K σ (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f) het1 het2 hic1 hic2 hfg2
  have hB0D : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f) ≤ Stages.fibreProductNormalization K (awayIn N.etaleRing f) (awayIn (Nal R0).etaleRing g) σ :=
    het1.1.trans hA1D
  have hB0D' : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away (Nal R0).piece g) ≤ Stages.fibreProductNormalization K (awayIn N.etaleRing f) (awayIn (Nal R0).etaleRing g) σ := by
    rw [← hfg]
    exact hB0D
  have hN : IsEtaleOver N.etaleRing (Stages.fibreProductNormalization K (awayIn N.etaleRing f) (awayIn (Nal R0).etaleRing g) σ) :=
    FieldCriterion.isEtaleOver_trans (FieldCriterion.isEtaleOver_awayIn_self N.etaleRing hfA hfE0) hetL
  have hσ : IsEtaleOver (Stages.autImage K σ (Nal R0).etaleRing) (Stages.autImage K σ (awayIn (Nal R0).etaleRing g)) :=
    FieldCriterion.isEtaleOver_autImage K σ (FieldCriterion.isEtaleOver_awayIn_self (Nal R0).etaleRing hgA hgE0)
  have hM : IsEtaleOver (Stages.autImage K σ (Nal R0).etaleRing) (Stages.fibreProductNormalization K (awayIn N.etaleRing f) (awayIn (Nal R0).etaleRing g) σ) :=
    FieldCriterion.isEtaleOver_trans hσ hetR
  refine ⟨Stages.fibreProductNormalization K (awayIn N.etaleRing f) (awayIn (Nal R0).etaleRing g) σ, R0, σ, hR0V, ⟨hN, hicD, hM⟩, ?_, P, hP, ?_⟩
  · intro J hJ
    rw [spanIn_sectionsOnPiece_away K hJ N.isChart_piece N.spec_piece_subset hfB hf0 _ hB0D,
      spanIn_sectionsOnPiece_away K hJ (Nal R0).isChart_piece (Nal R0).spec_piece_subset hgB hg0 _ hB0D', hfg]
  · intro x
    have hxA1 : (x : E) ∈ awayIn N.etaleRing f := KummerCharts.le_awayIn _ _ x.2
    have e1 : x ∈ p ↔ (⟨(x : E), hxA1⟩ : awayIn N.etaleRing f) ∈ p1 := by
      rw [htr1 (x : E) x.2]
    have e2 : (⟨(x : E), hxA1⟩ : awayIn N.etaleRing f) ∈ p1 ↔ (x : E) ∈ Stages.idealSet P := by
      rw [← mem_idealSet_iff hxA1]
      constructor
      · intro h
        have h' : (x : E) ∈ Stages.idealSet P ∩ ((awayIn N.etaleRing f : Subalgebra k E) : Set E) := by
          rw [hP1]
          exact h
        exact h'.1
      · intro h
        rw [← hP1]
        exact ⟨h, hxA1⟩
    constructor
    · intro hx hxD
      exact (mem_idealSet_iff hxD).1 ((e1.trans e2).1 hx)
    · intro h
      exact (e1.trans e2).2 ((mem_idealSet_iff (hA1D hxA1)).2 (h (hA1D hxA1)))

theorem etaleNeighborhood_fibreProduct_exists : EtaleNeighbourhoodFibreProducts.{u} := by
  intro k E _ _ _ _ _ _ K hKE W πW V _ N Nal hNal
  choose A' R σ hRV hEt hSpan q hq hqx using
    fun (p : {p : Ideal N.etaleRing // p.IsPrime}) => exists_etaleNeighborhood_fibreProduct_at_prime K hKE V N Nal hNal p.1 p.2
  exact ⟨{p : Ideal N.etaleRing // p.IsPrime}, A', R, σ, hRV, hEt, hSpan,
    fun p hp => ⟨⟨p, hp⟩, q ⟨p, hp⟩, hq ⟨p, hp⟩, hqx ⟨p, hp⟩⟩⟩

end Foliation.AllRanks.Global.InvariantIdeals

namespace Foliation.AllRanks.Global.InvariantIdeals

universe v

theorem etaleNeighborhood_fibreProduct_exists' : EtaleNeighbourhoodFibreProducts.{v} := etaleNeighborhood_fibreProduct_exists

end Foliation.AllRanks.Global.InvariantIdeals
