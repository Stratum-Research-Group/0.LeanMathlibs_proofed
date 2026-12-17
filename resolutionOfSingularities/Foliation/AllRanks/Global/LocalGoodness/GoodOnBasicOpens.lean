import Foliation.AllRanks.Global.LocalGoodness.LogTangentFreeLocally
import Foliation.AllRanks.Global.LocalGoodness.LogTangentGenericRank

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification InvariantIdeals Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

attribute [local instance] algebraAway

set_option synthInstance.maxHeartbeats 200000

def PiLocallyPrincipalNbhd (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) :
    Prop :=
  FoliationSetting K F X π → ∀ (V : Model k K), (∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ pullback X π R = spanIn R {g}) →
    ∀ (N : EtaleNeighborhood K V) (p : Ideal N.etaleRing), p.IsPrime → ∃ b : N.etaleRing, b ∉ p ∧ ∃ s0 ∈ piGens K X π N.piece,
      ∀ x ∈ piGens K X π N.piece, ∃ a ∈ awayIn N.etaleRing (b : E), x = a * s0

theorem awayE_awayE (C : Subalgebra k E) {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    awayIn (awayIn C x) y = awayIn C (y * x) := by
  have hyx : y * x ∈ C := mul_mem hy hx
  apply le_antisymm
  · refine FieldCriterion.awayIn_le_of_le_of_inv_mem (FieldCriterion.awayIn_le_of_le_of_inv_mem (KummerCharts.le_awayIn C _) ?_) ?_
    · rw [show x⁻¹ = y * (y * x)⁻¹ by field_simp]
      exact mul_mem (KummerCharts.le_awayIn C _ hy) (KummerCharts.inv_mem_awayIn C _)
    · rw [show y⁻¹ = x * (y * x)⁻¹ by field_simp]
      exact mul_mem (KummerCharts.le_awayIn C _ hx) (KummerCharts.inv_mem_awayIn C _)
  · refine FieldCriterion.awayIn_le_of_le_of_inv_mem ((KummerCharts.le_awayIn C x).trans (KummerCharts.le_awayIn _ y)) ?_
    rw [mul_inv]
    exact mul_mem (KummerCharts.inv_mem_awayIn _ y) (KummerCharts.le_awayIn _ y (KummerCharts.inv_mem_awayIn C x))

theorem awayE_le_mul (C : Subalgebra k E) {x y : E} (hy : y ∈ C) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    awayIn C x ≤ awayIn C (x * y) := by
  refine FieldCriterion.awayIn_le_of_le_of_inv_mem (KummerCharts.le_awayIn C _) ?_
  rw [show x⁻¹ = y * (x * y)⁻¹ by field_simp]
  exact mul_mem (KummerCharts.le_awayIn C _ hy) (KummerCharts.inv_mem_awayIn C _)

theorem piIdeal_principal {A D : Subalgebra k E} {P : Set E} {b s0 : E} (hs0P : s0 ∈ P)
    (h : ∀ x ∈ P, ∃ a ∈ awayIn A b, x = a * s0) (hD : awayIn A b ≤ D) (hPD : P ⊆ D) :
    ∃ p : D, boundaryIdeal D P = Ideal.span {p} := by
  refine ⟨⟨s0, hPD hs0P⟩, le_antisymm ?_ ?_⟩
  · rw [boundaryIdeal, Ideal.span_le]
    rintro c hc
    obtain ⟨a, ha, hca⟩ := h c hc
    rw [SetLike.mem_coe, Ideal.mem_span_singleton']
    exact ⟨⟨a, hD ha⟩, Subtype.ext hca.symm⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span hs0P

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

set_option maxHeartbeats 1000000 in

theorem exists_good_away (hPP : PiLocallyPrincipalNbhd K F X π) (hS : FoliationSetting K F X π) {V : Model k K}
    (hpi : ∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ pullback X π R = spanIn R {g}) (N : EtaleNeighborhood K V) {C' : Subalgebra k E}
    (hadm : IsAdmissibleCover N.etaleRing C' (piGens K X π N.piece)) (hG : IsFoliationGoodProjective K F C' (piGens K X π N.piece))
    (p : Ideal N.etaleRing) (hp : p.IsPrime) : ∃ g : N.etaleRing, g ∉ p ∧
      (∃ q : awayIn N.etaleRing (g : E), boundaryIdeal (awayIn N.etaleRing (g : E)) (piGens K X π N.piece) = Ideal.span {q}) ∧
      IsFoliationGood K F (awayIn C' (g : E)) (piGens K X π N.piece) := by
  obtain ⟨hc, hK, hfg, hle, hKC, hPA⟩ := admissibleCover_properties hS N hadm
  haveI : Module.Finite K F := Module.Finite.iff_fg.2 hS.2.2.2.2.2.2.2.2.2.2.2.2.2
  set P := piGens K X π N.piece with hPdef
  have hPC : P ⊆ C' := hPA.trans hle
  obtain ⟨b, hbp, s0, hs0, hprinc⟩ := hPP hS V hpi N p hp
  obtain ⟨f, hfp, hfree, hrank⟩ := exists_tsharp_free_away hS N hadm ⟨hG.1, hG.2.1⟩ p hp
  have hb0 : (b : E) ≠ 0 := fun h => hbp (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
  have hf0 : (f : E) ≠ 0 := fun h => hfp (by rw [show f = 0 from Subtype.ext h]; exact p.zero_mem)
  have hg0 : ((b * f : N.etaleRing) : E) ≠ 0 := by
    rw [MulMemClass.coe_mul]; exact mul_ne_zero hb0 hf0
  have hgp : b * f ∉ p := fun h => (hp.mem_or_mem h).elim hbp hfp
  refine ⟨b * f, hgp, ?_, ?_⟩
  · rw [MulMemClass.coe_mul]
    exact piIdeal_principal hs0 hprinc (awayE_le_mul N.etaleRing f.2 hb0 hf0)
      (hPA.trans (KummerCharts.le_awayIn N.etaleRing _))
  · have hbC : (b : E) ∈ C' := hle b.2
    have hfC : (f : E) ∈ C' := hle f.2
    set R1 := awayIn C' (f : E) with hR1
    have hfg1 : R1.FG := awayIn_fg C' hfg _
    have hK1 : K ≤ fractionFieldIn R1 := le_fractionFieldIn_awayIn K hKC hfC
    have hP1 : P ⊆ R1 := hPC.trans (KummerCharts.le_awayIn C' _)
    have hb1 : (b : E) ∈ R1 := KummerCharts.le_awayIn C' _ hbC
    obtain ⟨hfr2, hrk2⟩ := tsharp_away_free K hK F R1 hfg1 hK1 hb1 hb0 hP1 hfree
    have heq : awayIn R1 (b : E) = awayIn C' ((b * f : N.etaleRing) : E) := by
      rw [MulMemClass.coe_mul, hR1]; exact awayE_awayE C' hfC hbC hf0 hb0
    have hgC : ((b * f : N.etaleRing) : E) ∈ C' := hle (b * f).2
    have hfin := tsharp_away_finite K hK F C' hfg hKC hgC hg0 hPC hG.2.1
    have hpg := latticesInValuationSpans_away K F C' hgC hg0 hPC hG.2.2
    have hrkC := finrank_tsharp K F hK C' hfg hKC hPC
    rw [← heq]
    rw [← heq] at hfin hpg
    exact ⟨⟨hfr2, hfin, by rw [hrk2, hrank, hrkC]⟩, hpg⟩

theorem goodStarLocal_of_piLocallyPrincipalNbhd (hPP : PiLocallyPrincipalNbhd K F X π) : GoodStarLocal K F X π := by
  intro hS V hpi N C' hadm
  refine ⟨fun hG P hP => ?_, fun H => goodStar_of_local hS N hadm H, fun hG g hg => goodStar_away hS N hadm hG g hg⟩
  exact exists_good_away hPP hS hpi N hadm hG P hP

end Foliation.AllRanks.Global.LocalGoodness
