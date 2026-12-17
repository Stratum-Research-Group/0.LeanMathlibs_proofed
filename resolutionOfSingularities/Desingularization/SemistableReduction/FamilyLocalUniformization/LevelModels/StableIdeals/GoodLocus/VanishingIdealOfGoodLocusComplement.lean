import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableRadicalClosure
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus.GoodLocusSpace
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelLocalizedChain
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseChangeLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrames
open scoped NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem not_one_mem_span_localizationAt_of_mem_prime {K : Type u} [Field K] [Algebra g.Eb K] {A₀ : Subalgebra g.vE.integer K} {𝔮 : Ideal A₀} (h𝔮 : 𝔮.IsPrime)
    {T : Set K} (hT : ∀ t ∈ T, ∃ ht : t ∈ A₀, (⟨t, ht⟩ : A₀) ∈ 𝔮) : (1 : K) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A₀ 𝔮) T := by
  have h1 : (1 : A₀) ∉ 𝔮 := (Ideal.ne_top_iff_one 𝔮).1 h𝔮.ne_top
  have key : ∀ y ∈ Submodule.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A₀ 𝔮) T, ∃ b c : A₀, b ∉ 𝔮 ∧ c ∈ 𝔮 ∧ y * b = c := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨h2, h3⟩ := hT t ht
      exact ⟨1, ⟨t, h2⟩, h1, h3, by simp⟩
    | zero => exact ⟨1, 0, h1, 𝔮.zero_mem, by simp⟩
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      obtain ⟨b₁, c₁, hb₁, hc₁, e₁⟩ := ih₁
      obtain ⟨b₂, c₂, hb₂, hc₂, e₂⟩ := ih₂
      refine ⟨b₁ * b₂, c₁ * b₂ + c₂ * b₁, fun h => (h𝔮.mem_or_mem h).elim hb₁ hb₂,
        𝔮.add_mem (𝔮.mul_mem_right _ hc₁) (𝔮.mul_mem_right _ hc₂), ?_⟩
      push_cast
      rw [← e₁, ← e₂]; ring
    | smul r y _ ih =>
      obtain ⟨a, b', hb', e'⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt_of_isPrime h𝔮 r.2
      obtain ⟨b, c, hb, hc, e⟩ := ih
      refine ⟨b' * b, a * c, fun h => (h𝔮.mem_or_mem h).elim hb' hb, 𝔮.mul_mem_left _ hc, ?_⟩
      push_cast
      rw [← e', ← e, Subalgebra.smul_def]; ring
  intro h
  obtain ⟨b, c, hb, hc, e⟩ := key 1 h
  rw [one_mul] at e
  exact hb (by rw [Subtype.ext e]; exact hc)

theorem mem_goodLocusOfFrame_of_comapSubalgebra_mem_goodLocusSpace {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety) {R : Subalgebra g.vE.integer A.K} (hR : R ∈ A.variety)
    (h : L.comapSubalgebra R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusSpace sp) : R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A := by
  by_cases hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R
  · rcases h.2 with hu | ⟨R₁, hR₁, he⟩
    · exact absurd hu (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_mem_nonUnits_of_isVertical L hv).2
    · have hv₁ : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R₁ := by
        by_contra hn
        have h2 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_isUnitIn_of_not_isVertical L hn
        rw [← he] at h2
        exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_mem_nonUnits_of_isVertical L hv).2 h2
      have e1 : R = L.baseChangeLocalization (L.comapSubalgebra R) := sp.lev R hR hv
      have e2 : R₁ = L.baseChangeLocalization (L.comapSubalgebra R₁) := sp.lev R₁ hR₁.1 hv₁
      rw [e1, he, ← e2]; exact hR₁
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_goodLocusOfFrame_of_not_isVertical A hR hv

theorem embedding_mem_radical_of_vanishes_off_goodLocusSpace (hVarS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hIdlS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE) {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety)
    {φ₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K} (hφ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf A.variety φ₁) (hgd : ∀ R ∈ A.variety, (1 : A.K) ∈ φ₁ R ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.F.π R)
    {R : Subalgebra g.vE.integer A.K} (hR : R ∈ A.variety) {f : L.formField} (hf : f ∈ L.comapSubalgebra R)
    (hz : ∀ S ∈ sp.𝒳, L.comapSubalgebra R ≤ S → S ∉ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusSpace sp → f ∈ Desingularization.LogRegularModels.nonUnits S) : L.incl f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (φ₁ R) := by
  have hop : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace A.variety A.variety := ⟨subset_rfl, fun R hR => hVarS.pt A.F.var hR⟩
  have hat := hIdlS.at_pt hop hφ hR
  let I : Ideal R := (Submodule.span R (φ₁ R)).comap (Algebra.linearMap R A.K)
  have hx : (⟨L.incl f, hf⟩ : R) ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro 𝔮 ⟨hI𝔮, h𝔮⟩
    by_contra hx
    have hmem : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt R 𝔮 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec R := ⟨𝔮, h𝔮, rfl⟩
    obtain ⟨hX'', hle⟩ := (hVarS.gen A.F.var hR).1 hmem
    have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt R 𝔮) (L.incl f) := by
      refine ⟨Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra 𝔮 hf, fun h0 => hx ?_, Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal hx⟩
      rw [show (⟨L.incl f, hf⟩ : R) = 0 from Subtype.ext h0]; exact 𝔮.zero_mem
    have hV : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt R 𝔮) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusSpace sp := by
      by_contra hn
      exact (hz _ (sp.sub _ hX'') (fun y hy => hle hy) hn).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_iff.2 hU)
    have h1 := (hgd _ hX'').2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_goodLocusOfFrame_of_comapSubalgebra_mem_goodLocusSpace sp hX'' hV).2
    rw [hIdlS.gen A.F.var hφ hR hX'' hle] at h1
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.not_one_mem_span_localizationAt_of_mem_prime h𝔮 (fun t ht => ⟨hat.1 ht, hI𝔮 (Submodule.subset_span ht : t ∈ Submodule.span R (φ₁ R))⟩) h1
  obtain ⟨n, hn⟩ := hx
  exact ⟨hf, n, hn⟩

end

def vanishingIdealComplGoodLocus {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety) : Desingularization.LogRegularModels.IdealSheaf kk L.formField :=
  fun R => {f | f ∈ R ∧ ∀ R' ∈ sp.𝒳, R ≤ R' → R' ∉ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusSpace sp → f ∈ Desingularization.LogRegularModels.nonUnits R'}

theorem isStrictlyStable_vanishingIdealComplGoodLocus (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk)
    (hVarS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hIdlS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE) (hStrictlyStableRadClosure : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStablePropertiesCoherentRadicalClosure g.vE)
    {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} {B₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L} {φ₁ 𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K} (hin : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelRefinementInput A L B₀ φ₁ 𝔨)
    (sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety) (hX : B₀.F.X = sp.𝒳) : Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable B₀.c (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.vanishingIdealComplGoodLocus sp) := by
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hVar := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hφ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf A.variety φ₁ := hin.st.1.1
  have hop : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace A.variety A.variety := ⟨subset_rfl, fun R hR => hVarS.pt A.F.var hR⟩
  have hone : Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable B₀.c Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal := ((Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.strictStabilityProperties kk p 0 hE) B₀.toTowerFrame).2.2.2.1
  have hrad : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.radicalIdeal φ₁) := ((hStrictlyStableRadClosure A).2.1 φ₁ hin.st).2.2
  intro S hS q hq f hf d
  refine ⟨hone S hS q hq f hf.1 d, fun S' hS' hle hbad => ?_⟩
  have hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S' := ⟨sp.pin S' hS', fun hu => hbad ⟨hS', Or.inl hu⟩⟩
  obtain ⟨R', hR', -, rfl⟩ := sp.vert S' hS' hv
  have hS'X : L.comapSubalgebra R' ∈ B₀.F.X := hX ▸ hS'
  have hpo : ∃ po : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE A.K, (po = A.c.tor ∨ ∃ m ∈ A.c.M, po ∈ m.presentationsAt R') ∧ Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L po q := by
    rcases hq with rfl | ⟨m, hm, hqm⟩
    · exact ⟨A.c.tor, Or.inl rfl, hin.m0.tor⟩
    · obtain ⟨mA, hmA, hl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_of_forall₂_of_mem_right hin.m0.lifts hm
      have hq' : q ∈ m.presAt (L.comapSubalgebra R') := by
        obtain ⟨i, rfl, R₁, hR₁, hd₁⟩ := hqm
        refine ⟨i, rfl, L.comapSubalgebra R', hVar.chart_mem B₀.F.var (m.chart i).2.1 hS'X ?_, ⟨le_rfl, subset_rfl⟩⟩
        obtain ⟨𝔮, -, rfl⟩ := hR₁
        exact fun a ha => hle (hd₁.1 (Algebra.subset_adjoin (Or.inl ha)))
      obtain ⟨po, hpo, hdp⟩ := (hl _ hS'X R' hR' ⟨le_rfl, subset_rfl⟩).1 q hq'
      exact ⟨po, Or.inr ⟨mA, hmA, hpo⟩, hdp⟩
  obtain ⟨po, hpo, hN, -, -, hco⟩ := hpo
  have hfr : L.incl f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R' (φ₁ R') :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_radical_of_vanishes_off_goodLocusSpace hVarS hIdlS sp hφ hin.gd hR' (hle hf.1) (fun S'' hS'' hle' hb => hf.2 S'' hS'' (le_trans hle hle') hb)
  have hc := hrad R' hR' po hpo (L.incl f) hfr (Finsupp.equivMapDomain (finCongr hN) d)
  rw [← hco] at hc
  obtain ⟨hcR, n, hn⟩ := hc
  refine ⟨hcR, fun hu => hbad ?_⟩
  have hu' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_iff.1 hu
  have hat := hIdlS.at_pt hop hφ hR'
  have h1 : (1 : A.K) ∈ φ₁ R' := by
    rw [← hat.2.1]
    have h2 : ((⟨(L.incl (coeff d (q.τ f)))⁻¹ ^ n, R'.pow_mem hu'.2.2 n⟩ : R') • L.incl (coeff d (q.τ f)) ^ n) ∈
        Submodule.span R' (φ₁ R') := Submodule.smul_mem _ _ hn
    have h3 : ((⟨(L.incl (coeff d (q.τ f)))⁻¹ ^ n, R'.pow_mem hu'.2.2 n⟩ : R') • L.incl (coeff d (q.τ f)) ^ n) = (1 : A.K) := by
      show (L.incl (coeff d (q.τ f)))⁻¹ ^ n * L.incl (coeff d (q.τ f)) ^ n = 1
      rw [← mul_pow, inv_mul_cancel₀ hu'.2.1, one_pow]
    rw [h3] at h2; exact h2
  exact ⟨hS', Or.inr ⟨R', ⟨hR', (hin.gd R' hR').1 h1⟩, rfl⟩⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
