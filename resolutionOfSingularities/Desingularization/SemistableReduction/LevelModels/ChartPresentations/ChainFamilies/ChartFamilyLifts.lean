import Desingularization.SemistableReduction.SeriesFamilies.PresentationFamilyLift
import Desingularization.SemistableReduction.SeriesFamilies.RadicalSpanMonotonicity
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainLiftsToEquivariantSpace
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallFamilies.ChainLiftsToEquivariant
open Desingularization.SemistableReduction.BallPresentations hiding PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallFamilies hiding PresentationChainWordProperties ChainLiftsToBlowupOpen IsEquivariant GaussPointGenerizationProperties IsStable IsInvariantPoint ChainLiftsToEquivariant ChainLiftsToEquivariant.isAlgebraicOn_of_le ChainLiftsToEquivariant.exists_chart_cover_of_fg ChainLiftsToEquivariant.exists_presentationFamily_lift_of_liesOver ChainLiftsToEquivariant.exists_presentationFamily_lift_of_eq_empty IsMember IsStrictlyStable SamePresentations StableIdealSheafProperties
open Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma exists_chart_cover_above (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {V' : Desingularization.LogRegularModels.Model k K} (hV' : Desingularization.LogRegularModels.IsNormalVariety V') {A : Subalgebra k K}
    (hA : A.FG) : ∃ (n : ℕ) (g : Fin n → Subalgebra k K), (∀ b, Desingularization.LogRegularModels.IsAffineChart (g b) ∧ Desingularization.LogRegularModels.spec (g b) ⊆ V' ∧ A ≤ g b) ∧
      ∀ R ∈ V', A ≤ R → ∃ b, R ∈ Desingularization.LogRegularModels.spec (g b) := by
  set U : Desingularization.LogRegularModels.Model k K := {R ∈ V' | A ≤ R} with hUdef
  have hU : Desingularization.LogRegularModels.IsOpenSubspace U V' := (hV.above hV' hA).1
  obtain ⟨s, hs, hcov⟩ := hV.subcover (W := V') (fun B : {B : Subalgebra k K // Desingularization.LogRegularModels.IsAffineChart B ∧ Desingularization.LogRegularModels.spec B ⊆ U} => Desingularization.LogRegularModels.spec B.1)
    hV' (fun B => ⟨B.2.2.trans hU.1, fun R hR => ⟨B.1, B.2.1, hR, subset_rfl⟩⟩)
  obtain ⟨n, f, hf⟩ := hs.fin_embedding
  refine ⟨n, fun b => (f b).1, fun b => ⟨(f b).2.1, (f b).2.2.trans hU.1, ?_⟩, ?_⟩
  · intro x hx
    show x ∈ (f b).1
    rw [hB.mem_local]
    intro R hR
    exact ((f b).2.2 hR).2 hx
  · intro R hR hAR
    obtain ⟨B, hB1, hRB, hBU⟩ := hU.2 R ⟨hR, hAR⟩
    have h1 : R ∈ ⋃ i : {B : Subalgebra k K // Desingularization.LogRegularModels.IsAffineChart B ∧ Desingularization.LogRegularModels.spec B ⊆ U}, Desingularization.LogRegularModels.spec i.1 :=
      Set.mem_iUnion.2 ⟨⟨B, hB1, hBU⟩, hRB⟩
    rw [hcov] at h1
    simp only [Set.mem_iUnion] at h1
    obtain ⟨i, his, hRi⟩ := h1
    rw [← hf] at his
    obtain ⟨b, rfl⟩ := his
    exact ⟨b, hRi⟩

lemma alg_of_le_of_preservesCoeffs (hAlg : CarrierBaseChange k) (hK : CoeffPreservationProperties k) {A A' : Subalgebra k K} (p : LocalPresentation k K) (hp : p.IsAlgebraicOn A)
    (hA : Desingularization.LogRegularModels.IsAffineChart A) (hA' : Desingularization.LogRegularModels.IsAffineChart A') (hAA : A ≤ A') (hkeep : PreservesCoeffs p.τ A') : p.IsAlgebraicOn A' := by
  have hkA := (hK.kalg hp).1
  refine hAlg A A' A.val p p (Empty.elim : Empty → K) hp hA' (fun a => hAA a.2) ?_ (fun a => a.elim) ?_ hkeep
  · refine ⟨rfl, fun a => rfl, ⟨(hK.kalg hp).2, rfl⟩, fun f d => ⟨?_, ?_⟩⟩
    · simpa using hkA f.1 f.2 d
    · simp
  · rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha, b, hb, _, rfl⟩ := hA.2.1 x
    have h1 : ∀ y ∈ A, y ∈ IntermediateField.adjoin k (Set.range A.val ∪ Set.range (Empty.elim : Empty → K)) :=
      fun y hy => IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨y, hy⟩, rfl⟩)
    exact div_mem (h1 a ha) (h1 b hb)

lemma exists_lift_chartFamily (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hAlg : CarrierBaseChange k) (hK : CoeffPreservationProperties k)
    {V V' : Desingularization.LogRegularModels.Model k K} (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hV' : Desingularization.LogRegularModels.IsNormalVariety V') (hover : LiesOver V' V) (m : ChartFamily V)
    (hkeep : ∀ R ∈ V', ∀ i, m.A i ≤ R → PreservesCoeffs (m.p i).τ R) :
    ∃ m' : ChartFamily V', (∀ R ∈ V', m'.presAt R = m.presAt R) ∧
      (∀ i, ∃ l, m'.p i = m.p l ∧ ∀ R ∈ Desingularization.LogRegularModels.spec (m'.A i), R ∈ V' ∧ m.A l ≤ R) ∧
      m'.vt = {R | ∀ R₁ ∈ V, Desingularization.LogRegularModels.Dominates R R₁ → R₁ ∈ m.vt} := by
  have hloc : ∀ R ∈ V', IsLocalSubalgebra R := fun R hR => by
    obtain ⟨A, hA, hRA, _⟩ := hV.pt hV' hR
    exact (hB.pt ⟨A, hA, hRA⟩).1
  have hc : ∀ i, ∃ (n : ℕ) (g : Fin n → Subalgebra k K), (∀ b, Desingularization.LogRegularModels.IsAffineChart (g b) ∧ Desingularization.LogRegularModels.spec (g b) ⊆ V' ∧ m.A i ≤ g b) ∧
      ∀ R ∈ V', m.A i ≤ R → ∃ b, R ∈ Desingularization.LogRegularModels.spec (g b) := fun i => exists_chart_cover_above hB hV hV' (m.chart i).1.1
  choose n g hg hcov using hc
  have := m.fin
  have halg : ∀ (x : Σ i, Fin (n i)), (m.p x.1).IsAlgebraicOn (g x.1 x.2) := fun x => by
    refine alg_of_le_of_preservesCoeffs hAlg hK (m.p x.1) (m.chart x.1).2.2.1 (m.chart x.1).1 (hg x.1 x.2).1 (hg x.1 x.2).2.2 ?_
    intro f hf d
    refine hB.mem_local.2 fun R hR => ?_
    have hR' : R ∈ V' := (hg x.1 x.2).2.1 hR
    have hle : g x.1 x.2 ≤ R := le_of_mem_spec hB hR
    exact hkeep R hR' x.1 ((hg x.1 x.2).2.2.trans hle) f (hle hf) d
  refine ⟨{ ι := (Σ i, Fin (n i)), fin := inferInstance, A := fun x => g x.1 x.2, p := fun x => m.p x.1,
             chart := fun x => ⟨(hg x.1 x.2).1, (hg x.1 x.2).2.1, halg x, (m.chart x.1).2.2.2⟩,
             cover := ?_, vt := {R | ∀ R₁ ∈ V, Desingularization.LogRegularModels.Dominates R R₁ → R₁ ∈ m.vt}, compat := ?_ }, ?_, ?_, rfl⟩
  · intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    obtain ⟨i, hi⟩ := m.cover R₀ hR₀
    obtain ⟨b, hb⟩ := hcov i R hR ((le_of_mem_spec hB hi).trans hd.1)
    exact ⟨⟨i, b⟩, hb⟩
  · rintro ⟨i, b⟩ ⟨l, b'⟩ R ⟨h1, h2⟩
    have hR : R ∈ V' := (hg i b).2.1 h1
    obtain ⟨R1, ⟨hR1, hd1⟩, _⟩ := hB.centre (hloc R hR) ((hg i b).2.2.trans (le_of_mem_spec hB h1))
    obtain ⟨R2, ⟨hR2, hd2⟩, _⟩ := hB.centre (hloc R hR) ((hg l b').2.2.trans (le_of_mem_spec hB h2))
    have he : R1 = R2 := hV.dom_eq hVv ((m.chart i).2.1 hR1) ((m.chart l).2.1 hR2) (hloc R hR) hd1 hd2
    subst he
    obtain ⟨hT, h3⟩ := m.compat i l R1 ⟨hR1, hR2⟩
    refine ⟨hT, fun hv => ?_⟩
    obtain ⟨c, hc, hf⟩ := h3 (hv R1 ((m.chart i).2.1 hR1) hd1)
    exact ⟨c, isReparametrization_of_le hd1.1 hc, hf⟩
  · intro R hR
    ext q
    simp only [ChartFamily.presAt, Set.mem_ofPred_eq, exists_dominates_iff_le hB (hloc R hR)]
    constructor
    · rintro ⟨⟨i, b⟩, rfl, h⟩
      exact ⟨i, rfl, (hg i b).2.2.trans h⟩
    · rintro ⟨i, rfl, h⟩
      obtain ⟨b, hb⟩ := hcov i R hR h
      exact ⟨⟨i, b⟩, rfl, le_of_mem_spec hB hb⟩
  · rintro ⟨i, b⟩
    exact ⟨i, rfl, fun R hR => ⟨(hg i b).2.1 hR, (hg i b).2.2.trans (le_of_mem_spec hB hR)⟩⟩

lemma exists_lift_chartFamily_of_eq_empty {V V' : Desingularization.LogRegularModels.Model k K} (hV' : V' = ∅) (m : ChartFamily V) :
    ∃ m' : ChartFamily V', (∀ R ∈ V', m'.presAt R = m.presAt R) ∧
      (∀ i, ∃ l, m'.p i = m.p l ∧ ∀ R ∈ Desingularization.LogRegularModels.spec (m'.A i), R ∈ V' ∧ m.A l ≤ R) ∧
      m'.vt = {R | ∀ R₁ ∈ V, Desingularization.LogRegularModels.Dominates R R₁ → R₁ ∈ m.vt} := by
  subst hV'
  exact ⟨{ ι := Empty, fin := inferInstance, A := fun x => x.elim, p := fun x => x.elim,
            chart := fun x => x.elim, cover := fun R hR => hR.elim,
            vt := {R | ∀ R₁ ∈ V, Desingularization.LogRegularModels.Dominates R R₁ → R₁ ∈ m.vt}, compat := fun x => x.elim },
    fun R hR => hR.elim, fun x => x.elim, rfl⟩

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainLiftsToEquivariantSpace
