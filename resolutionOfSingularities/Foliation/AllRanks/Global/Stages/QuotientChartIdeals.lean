import Foliation.AllRanks.Global.Stages.QuotientChartDecompositionRing
import Foliation.AllRanks.Global.FieldCriterion.ResolutionCoverFromBridge
import Foliation.AllRanks.Global.FieldCriterion.TowerClaimFromLocalFields

noncomputable section

namespace Foliation.AllRanks.Global.Stages.QuotientChart

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem le_point_of_liesOver [Desingularization.PerfectBaseField k] (K : IntermediateField k E) {Yl : Model k K} (hv : IsNormalVariety Yl)
    {A₀ : Subalgebra k K} (hA₀Y : spec A₀ ⊆ Yl) {B : Subalgebra k E} (hAB : Statement.mapToExtension K A₀ ≤ B)
    {Q : Ideal B} (hQ : Q.IsPrime) {x0 : Subalgebra k K} (hx0 : x0 ∈ Yl) (hlo : LiesOverPoint K B Q x0) :
    A₀ ≤ x0 := by
  have hLl : IsLocalSubalgebra (localizationAt B Q) := Localizations.isLocalSubalgebra_localizationAt hQ
  have hBL : B ≤ localizationAt B Q := LogCharts.UnitParts.le_localization B Q
  have hTl : IsLocalSubalgebra (FieldCriterion.restrictK K (localizationAt B Q)) := FieldCriterion.isFrameLocalization_restrictK K hLl
  have hA₀T : A₀ ≤ FieldCriterion.restrictK K (localizationAt B Q) := fun b hb => hBL (hAB ⟨b, hb, rfl⟩)
  obtain ⟨y, ⟨hyA, hdy⟩, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).centre hTl hA₀T
  have hxT : x0 ≤ FieldCriterion.restrictK K (localizationAt B Q) := fun a ha => hlo.1 ⟨a, ha, rfl⟩
  have hdx : Dominates (FieldCriterion.restrictK K (localizationAt B Q)) x0 := by
    refine ⟨hxT, fun a ha => ⟨hxT ha.1, fun hU => ?_⟩⟩
    have hnE : (a : E) ∈ nonUnits (Statement.mapToExtension K x0) :=
      ⟨⟨a, ha.1, rfl⟩, fun hU' => ha.2 ((FieldCriterion.isUnitIn_toE_iff K a).1 hU')⟩
    exact (hlo.2 hnE).2 ((FieldCriterion.isUnitIn_restrictK_iff K a).1 hU)
  have hyx : y = x0 := (ChartProperties.normalVarietyProperties k).dom_eq hv (hA₀Y hyA) hx0 hTl hdy hdx
  rw [hyx] at hyA
  exact ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hyA).2.1

def subalgebraImageEquiv (K : IntermediateField k E) (A₀ : Subalgebra k K) : A₀ ≃ₐ[k] Statement.mapToExtension K A₀ :=
  A₀.equivMapOfInjective K.val Subtype.val_injective

theorem subalgebraImageEquiv_apply_coe (K : IntermediateField k E) (A₀ : Subalgebra k K) (a : A₀) :
    ((subalgebraImageEquiv K A₀ a : Statement.mapToExtension K A₀) : E) = ((a : K) : E) := rfl

def imageIdeal (K : IntermediateField k E) (A₀ : Subalgebra k K) (p : Ideal A₀) : Ideal (Statement.mapToExtension K A₀) :=
  p.comap (subalgebraImageEquiv K A₀).symm.toAlgHom.toRingHom

theorem subalgebraImageEquiv_mem_imageIdeal_iff (K : IntermediateField k E) (A₀ : Subalgebra k K) (p : Ideal A₀) (a : A₀) :
    subalgebraImageEquiv K A₀ a ∈ imageIdeal K A₀ p ↔ a ∈ p := by
  unfold imageIdeal
  rw [Ideal.mem_comap]
  show (subalgebraImageEquiv K A₀).symm (subalgebraImageEquiv K A₀ a) ∈ p ↔ a ∈ p
  rw [AlgEquiv.symm_apply_apply]

theorem imageIdeal_isPrime (K : IntermediateField k E) (A₀ : Subalgebra k K) {p : Ideal A₀} (hp : p.IsPrime) :
    (imageIdeal K A₀ p).IsPrime := Ideal.IsPrime.comap _

theorem imageIdeal_mono (K : IntermediateField k E) (A₀ : Subalgebra k K) {p p' : Ideal A₀} (h : p ≤ p') :
    imageIdeal K A₀ p ≤ imageIdeal K A₀ p' := Ideal.comap_mono h

section Under

variable (K : IntermediateField k E) {A₀ : Subalgebra k K} {B : Subalgebra k E} (hAB : Statement.mapToExtension K A₀ ≤ B)

theorem under_eq_imageIdeal_of_liesOver {x : Subalgebra k K} (hA₀x : A₀ ≤ x) {p : Ideal A₀} (hpc : ∀ a : A₀, a ∈ p ↔ ¬ IsUnitIn x a)
    {Q : Ideal B} (hQ : Q.IsPrime) (hlo : LiesOverPoint K B Q x) :
    letI := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
    Q.under (Statement.mapToExtension K A₀) = imageIdeal K A₀ p := by
  letI := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  ext a'
  obtain ⟨a, rfl⟩ := (subalgebraImageEquiv K A₀).surjective a'
  rw [subalgebraImageEquiv_mem_imageIdeal_iff, hpc a, Ideal.under_def, Ideal.mem_comap]
  have hbB : (((a : A₀) : K) : E) ∈ B := hAB ⟨a, a.2, rfl⟩
  have htr := FieldCriterion.mem_idealSet_iff_mem_nonUnits_of_liesOver K hQ hlo (b := (a : K)) (hA₀x a.2) hbB
  have e1 : algebraMap (Statement.mapToExtension K A₀) B (subalgebraImageEquiv K A₀ a) = ⟨((a : K) : E), hbB⟩ := rfl
  rw [e1, ← coe_mem_idealSet_iff' Q, htr]
  exact ⟨fun h => h.2, fun h => ⟨hA₀x a.2, h⟩⟩

theorem liesOver_locAt_of_under_eq_imageIdeal {p : Ideal A₀} (hp : p.IsPrime) {Q : Ideal B} (hQ : Q.IsPrime)
    (hun : letI := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
      Q.under (Statement.mapToExtension K A₀) = imageIdeal K A₀ p) :
    LiesOverPoint K B Q (localizationAt A₀ p) := by
  letI := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  refine FieldCriterion.liesOver_of_trace K hp hQ hAB (fun b hb => ?_)
  have hbB : ((b : K) : E) ∈ B := hAB ⟨b, hb, rfl⟩
  have e1 : (⟨(b : E), hbB⟩ : B) = algebraMap (Statement.mapToExtension K A₀) B (subalgebraImageEquiv K A₀ ⟨b, hb⟩) := rfl
  have hiff : ((b : E) ∈ idealSet Q ↔ (⟨b, hb⟩ : A₀) ∈ p) := by
    rw [← subalgebraImageEquiv_mem_imageIdeal_iff K A₀ p, ← hun, Ideal.under_def, Ideal.mem_comap, ← e1]
    exact coe_mem_idealSet_iff' Q ⟨_, hbB⟩
  rw [hiff]
  constructor
  · intro h
    exact ⟨InvariantIdeals.self_le_localizationAt A₀ p hb, fun hU => (AwaySubalgebras.isUnitIn_localizationAt_iff hp ⟨b, hb⟩).1 hU h⟩
  · intro h
    by_contra hn
    exact h.2 ((AwaySubalgebras.isUnitIn_localizationAt_iff hp ⟨b, hb⟩).2 hn)

end Under

theorem quotientChart_awayE_of_invariant (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K) (Cs : ChartFamily k E) {B : Subalgebra k E}
    {S0 : Subgroup (E ≃ₐ[K] E)} (hEt : IsEtaleChart K Cs B) (hst : ∀ σ ∈ S0, autImage K σ B = B)
    (hadm : IsAdmissibleCoverE K X π (fixedSubalgebra K B S0) B) {g : E} (hgA : g ∈ fixedSubalgebra K B S0) (hg0 : g ≠ 0) :
    IsEtaleChart K Cs (awayE B g) ∧ (∀ σ ∈ S0, autImage K σ (awayE B g) = awayE B g) ∧
      fixedSubalgebra K (awayE B g) S0 = awayE (fixedSubalgebra K B S0) g ∧
      IsAdmissibleCoverE K X π (awayE (fixedSubalgebra K B S0) g) (awayE B g) := by
  obtain ⟨hgB, hfix⟩ := (mem_fixedSubalgebra_iff K B S0 g).1 hgA
  have hinvEq := fixedSubalgebra_awayE K B S0 hgB hg0 hfix
  obtain ⟨hAB, hNB, hint, hetA⟩ := hadm
  refine ⟨CentreLocus.isEtaleChart_awayE K hEt hgB hg0, fun σ hσ => by rw [autImage_awayE_eq K σ B g, hst σ hσ, hfix σ hσ],
    hinvEq, CentreLocus.awayE_mono hAB g, CentreLocus.isNormalDomE_awayE hNB hgB hg0, fun y hy => ?_, fun Q' hQ' hoff' => ?_⟩
  · obtain ⟨b, hb, n, rfl⟩ := exists_eq_div_pow_of_mem_awayE B g hgB hy
    rw [div_eq_mul_inv, ← inv_pow]
    refine IsIntegral.mul (isIntegral_mono_subalgebra (subalgebra_le_awayE _ g) (hint b hb)) ?_
    have hm : (g⁻¹) ^ n ∈ awayE (fixedSubalgebra K B S0) g := (awayE _ g).pow_mem (inv_mem_awayE_self _ g) n
    exact isIntegral_algebraMap (x := (⟨(g⁻¹) ^ n, hm⟩ : awayE (fixedSubalgebra K B S0) g))
  · have hQ : (Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE B g))).IsPrime := Ideal.IsPrime.comap _ (hK := hQ')
    have hoffQ : PrimeOffZ K X π B (Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE B g))) := by
      obtain ⟨R, hR, hl, h1⟩ := hoff'
      exact ⟨R, hR, (liesOver_awayE_iff K hgB hg0 Q' hQ' R).1 hl, h1⟩
    obtain ⟨-, g', hgB', hgQ, hetg⟩ := hetA _ hQ hoffQ
    have hgQ' : g' ∉ idealSet Q' := by
      rintro ⟨y, hy, hye⟩
      apply hgQ
      refine ⟨⟨g', hgB'⟩, ?_, rfl⟩
      show Subalgebra.inclusion (subalgebra_le_awayE B g) ⟨g', hgB'⟩ ∈ Q'
      have : Subalgebra.inclusion (subalgebra_le_awayE B g) ⟨g', hgB'⟩ = y := Subtype.ext hye.symm
      rw [this]; exact hy
    refine ⟨CentreLocus.awayE_mono hAB g, g', subalgebra_le_awayE B g hgB', hgQ', ?_⟩
    rw [CentreLocus.awayE_comm]
    exact isEtaleOver_awayE_awayE hetg hgA hg0

end Foliation.AllRanks.Global.Stages.QuotientChart
