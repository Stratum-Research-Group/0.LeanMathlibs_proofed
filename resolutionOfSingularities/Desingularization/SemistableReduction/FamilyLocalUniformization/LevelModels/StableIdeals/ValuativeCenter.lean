import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.StrictSemistableHypotheses
import Desingularization.SemistableReduction.LevelModels.StableIdeals.SncBoundaryStrata
import Desingularization.SemistableReduction.LevelModels.StableIdeals.StrataInductionConditions
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk]

def ExistsCenterOnNormalizedBlowup (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), A.IsStableIdeal s → ∀ z ∈ A.F.normalizedTube, ∃ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s, z.HasCenter R

def IdealNormContinuous (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), A.IsStableIdeal J → @Continuous _ ℝ A.F.normTopology _ (A.idealNorm J)

theorem idealNormContinuous (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealNormContinuous g := by
  intro A J hJ
  have hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn A.F.X J A.F.π := fun R hR f hf =>
    hJ.1.2.2 R hR (Submodule.subset_span ⟨R, hR, ⟨le_rfl, fun _ h => h⟩, hf⟩)
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary.normTopology
  exact continuous_iInf_dom (i := ⟨J, hJ.1.1, hc⟩) continuous_induced_dom

def IdealNormPos (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), A.IsStableIdeal J → ∀ z ∈ A.F.normalizedTube, 0 < A.idealNorm J z

def EquivalentUnitIdealOfSemistableCenterOnLogBlowup (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), A.IsStableIdeal s → ∀ z ∈ A.F.normalizedTube,
    (∃ R₀ ∈ A.variety, z.HasCenter R₀ ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.F.π R₀) →
    ∀ V', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsLogBlowup A.boundaryIdeal {R ∈ A.variety | Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.F.π R} V' →
    ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s, z.HasCenter R → R ∈ V' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSemistableAt A.boundaryIdeal R → A.EquivalentAt s A.unitIdeal z

def BoundsUnitIdealOfHasLogCoordinates (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), A.IsStableIdeal s → ∀ z ∈ A.F.normalizedTube, ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s, z.HasCenter R →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.boundaryIdeal R → A.BoundsIdealAt s A.unitIdeal z

def CenterOnLevelUnique (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L), ∀ z ∈ A.F.normalizedTube, ∀ S ∈ B.F.X, ∀ S' ∈ B.F.X,
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuationCenter L z S → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuationCenter L z S' → S = S'

def CenterOnLevelIsVertical (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L), ∀ z ∈ A.F.normalizedTube, ∀ S ∈ B.F.X, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuationCenter L z S → L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S

def ExistsMaxNormOnStableIdealAtCenter (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (J : Desingularization.LogRegularModels.IdealSheaf kk L.formField), B.toTowerFrame.IsStableIdeal J → ∀ z ∈ A.F.normalizedTube, ∀ S ∈ B.F.X, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuationCenter L z S →
    ∃ t : ℝ, (∀ f ∈ J S, z.v (L.incl f) ≤ t) ∧ ∃ f ∈ J S, z.v (L.incl f) = t

def ExistsSncLogCoordOfSemistable (kk : Type u) [Field kk] : Prop :=
  ∀ B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk, ∀ R ∈ B.space, B.ϖ ∈ Desingularization.LogRegularModels.nonUnits R → Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt B.ϖ R →
    ∃ C : Desingularization.LogRegularModels.LogCoordinates R (B.F.π R), Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C ∧ 0 < C.r

theorem semistableChartCoordinates : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsSncLogCoordOfSemistable kk := by
  intro B R hR hv hss
  obtain ⟨C, hQ, hu⟩ := hss
  have he : B.F.π R = Desingularization.LogRegularModels.spanIn R {B.ϖ} := by rw [B.hπ]; rfl
  rw [he]
  refine ⟨C, hQ, Nat.pos_of_ne_zero fun hr0 => hv.2 ?_⟩
  have : IsEmpty (Fin C.r) := by rw [hr0]; infer_instance
  simpa using hu

def BlowupOpenInvariant (kk : Type u) [Field kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K), B.IsStableIdeal I →
    Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.LogRegularModels.normalizedBlowup B.space I) ∧ B.F.G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup B.space I)

structure ValuativeCenterHypotheses (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop where
  ce : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCenterOnNormalizedBlowup g
  lb : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EquivalentUnitIdealOfSemistableCenterOnLogBlowup g
  sg : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BoundsUnitIdealOfHasLogCoordinates g
  uq : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CenterOnLevelUnique g
  vt : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CenterOnLevelIsVertical g
  mx : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsMaxNormOnStableIdealAtCenter g
  oi : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BlowupOpenInvariant kk

theorem mem_of_mem_of_isCoherentIdealSheaf (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K)
    (hJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf A.F.X J) : ∀ R ∈ A.F.X, ∀ f ∈ J R, f ∈ R := by
  intro R hR f hf
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := A.F.var
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨chart, hA0, hRA⟩ := hR'
  have hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec chart ⊆ A.F.X := by
    rw [hX]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA0
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ chart (hch chart hA0) hsub
  obtain ⟨p, hp, rfl⟩ := hRA
  have hSR : S ⊆ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt chart p : Set A.K) := fun x hx =>
    Algebra.subset_adjoin (Or.inl (hSA hx))
  rw [hJS _ ⟨p, hp, rfl⟩] at hf
  have hf' : f ∈ Submodule.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt chart p) S := hf
  clear hf hJS
  induction hf' using Submodule.span_induction with
  | mem x hx => exact hSR hx
  | zero => exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact Subalgebra.mul_mem _ a.2 hx

theorem idealNormPos (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealNormPos g := by
  intro A J hJ z hz
  obtain ⟨⟨-, -, R, hR, hcR⟩, -⟩ := hz
  set M := A.idealNorm J z with hMdef
  have hsub := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_of_mem_of_isCoherentIdealSheaf g A J hJ.1.1
  have hbdd : BddAbove {t | ∃ R' ∈ A.F.X, z.HasCenter R' ∧ ∃ f ∈ J R', t = z.v f} := by
    refine ⟨1, ?_⟩
    rintro t ⟨R', hR', hc', f, hf, rfl⟩
    exact (hc'.2 f (hsub R' hR' f hf)).1
  have hM0 : 0 ≤ M := Real.sSup_nonneg fun t ⟨_, _, _, f, _, ht⟩ => ht ▸ z.nonneg f
  have hle : ∀ f ∈ J R, z.v f ≤ M := fun f hf => le_csSup hbdd ⟨R, hR, hcR, f, hf, rfl⟩
  have hspan : ∀ x ∈ Submodule.span R (J R), x ∈ R ∧ z.v x ≤ M := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨hsub R hR x hx, hle x hx⟩
    | zero => exact ⟨Subalgebra.zero_mem _, by
        rw [(z.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)]; exact hM0⟩
    | add x y _ _ hx hy =>
      refine ⟨Subalgebra.add_mem _ hx.1 hy.1, le_trans (z.add x (hcR.1 hx.1) y (hcR.1 hy.1)) (max_le hx.2 hy.2)⟩
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨Subalgebra.mul_mem _ a.2 hx.1, ?_⟩
      rw [z.mul _ (hcR.1 a.2) _ (hcR.1 hx.1)]
      calc z.v a * z.v x ≤ 1 * M := mul_le_mul (hcR.2 a a.2).1 hx.2 (z.nonneg x) zero_le_one
        _ = M := one_mul M
  set ϖ' : A.K := algebraMap g.Eb A.K A.F.ϖ
  have hϖ : ϖ' ∈ A.F.π R := by
    rw [A.F.const] <;> first | exact Submodule.subset_span rfl | exact hR
  obtain ⟨hϖR, n, hn⟩ := hJ.1.2.2 R hR (Submodule.subset_span ⟨R, hR, ⟨le_rfl, fun _ h => h⟩, hϖ⟩)
  have hpos : 0 < z.v ϖ' := by
    have hne : A.F.ϖ ≠ 0 := by
      intro h0; have := A.F.nrm; rw [h0, map_zero] at this; simp at this; exact (Real.exp_pos _).ne this
    rcases z.triv with h | h
    · rw [h, A.F.nrm]; exact Real.exp_pos _
    · rw [h _ hne]; exact one_pos
  have hpow : ∀ m : ℕ, z.v (ϖ' ^ m) = z.v ϖ' ^ m := by
    intro m; induction m with
    | zero => simp [z.one]
    | succ m ih =>
      rw [pow_succ, pow_succ, z.mul _ (hcR.1 (Subalgebra.pow_mem _ hϖR m)) _ (hcR.1 hϖR), ih]
  have := (hspan _ hn).2
  rw [hpow] at this
  exact lt_of_lt_of_le (pow_pos hpos n) this

theorem stableGoodIdealOfSncModelOfLinks_of_valuativeCenterHypotheses [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ValuativeCenterHypotheses g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StableGoodIdealOfSncModelOfLinks g := by
  intro hpts hg2 hnorm hloc hfr hstr hcut hm1 A L B s φ N E I hM hG hU hI hiso hsnc
  classical
  have hS1 : ∀ z ∈ A.F.normalizedTube, (∃ R ∈ A.variety, z.HasCenter R ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.F.π R) →
      ∃ S1 ∈ B.F.X, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuationCenter L z S1 ∧ (1 : L.formField) ∈ φ S1 ∧ S1 ∈ Desingularization.LogRegularModels.normalizedBlowup B.F.X I := by
    intro z hz hgd
    obtain ⟨R0, hR0, hc0⟩ := h.ce A s hM.st z hz
    obtain ⟨S1, hS1, hcS1, -⟩ := (hpts A L B s hM).2.2.2 z hz R0 hR0 hc0
    have h1 := hU.inG z hz hgd S1 hS1 hcS1
    exact ⟨S1, hS1, hcS1, h1, hiso S1 hS1 h1⟩
  by_cases hex : ∃ z ∈ A.F.normalizedTube, ∃ R ∈ A.variety, z.HasCenter R ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.F.π R
  swap
  · exact ⟨s, hM.st, fun z hz hgd => absurd ⟨z, hz, hgd⟩ hex⟩
  obtain ⟨z0, hz0, hgd0⟩ := hex
  obtain ⟨S0, -, -, -, hS0I⟩ := hS1 z0 hz0 hgd0
  obtain ⟨hop, hinv⟩ := h.oi B.toTowerFrame I hI
  obtain ⟨F', c', pp, hπ, fx, uv, hX, hLoc, hG', hstr', hst'⟩ :=
    hfr B.toTowerFrame φ N E I (Desingularization.LogRegularModels.normalizedBlowup B.toTowerFrame.space I) hG hI hiso hop hinv ⟨S0, hS0I⟩
  obtain ⟨s', hM'⟩ := hloc A L B s hM I F' c' pp hπ fx uv hLoc hX
  let B' : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L := ⟨B.j, F', c', pp, hπ, fx, uv⟩
  have hM'' : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B' s' := hM'
  refine ⟨s', hM'.st, fun z hz hgd => ?_⟩
  obtain ⟨S1, hS1, hcS1, h1, hS1I⟩ := hS1 z hz hgd
  have hS1' : S1 ∈ F'.X := by rw [hX]; exact hS1I
  obtain ⟨R, hR, hcR⟩ := h.ce A s' hM'.st z hz
  obtain ⟨S, hS, hcS, hdom⟩ := (hpts A L B' s' hM'').2.2.2 z hz R hR hcR
  have hSS1 : S = S1 := h.uq A L B' z hz S hS S1 hS1' hcS hcS1
  subst hSS1
  have hv1 : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S := h.vt A L B z hz S hS1 hcS1
  have hss : Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt L.formUniformizer S := hG.ss S hS1 h1
  obtain ⟨-, hsnc', huniq⟩ := (hg2 A L B' s' hM'' S hS hv1).2 hss
  have hRS : R = L.baseChangeLocalization S := huniq R hR hdom
  obtain ⟨V', hV', hV'in⟩ := hU.lb
  have hRV : R ∈ V' := by rw [hRS]; exact hV'in S hS1 hv1 h1
  have hRsnc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSemistableAt A.boundaryIdeal R := by rw [hRS]; exact hsnc'
  refine ⟨h.lb A s' hM'.st z hz hgd V' hV' R hR hcR hRV hRsnc, ?_⟩
  obtain ⟨C, hC, hr⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.semistableChartCoordinates B.toTowerFrame S hS1 hv1 hss
  obtain ⟨ξ, hξ, hSξ⟩ := (hstr B.toTowerFrame φ N E hG).2.2 S hS1 h1 C hC
  have hξ' : Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint (_root_.Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B.toTowerFrame F' c' pp hπ fx uv) (Desingularization.LogRegularModels.pullback B.toTowerFrame.space φ) ξ C.r :=
    (hstr' ξ C.r).2 ⟨hiso ξ hξ.1 hξ.2.1, hξ⟩
  obtain ⟨-, -, hclst, -⟩ := hcut (_root_.Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B.toTowerFrame F' c' pp hπ fx uv) _ N _ ξ C.r hG' hξ' hr
  obtain ⟨s'', d, -, -, hst'', -, -, -, -, -, hnm⟩ := hnorm A L B' s' hM'' (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ) hclst
  let _ : TopologicalSpace (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE A.K) := A.F.normTopology
  refine ⟨{w | A.idealNorm s'' w < A.idealNorm s' w ^ d}, isOpen_lt (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.idealNormContinuous g A s'' hst'') ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.idealNormContinuous g A s' hM'.st).pow d), ?_, ?_⟩
  · obtain ⟨t, htle, f, hf, hft⟩ := h.mx A L B' (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ) hclst z hz S hS hcS
    have hf' : f ∈ S ∧ (S ≤ ξ → f ∈ Desingularization.LogRegularModels.nonUnits ξ) := hf
    have hnu : ¬ Desingularization.LogRegularModels.IsUnitIn S f := fun hu => (hf'.2 hSξ).2 ⟨hSξ hu.1, hu.2.1, hSξ hu.2.2⟩
    have ht1 : t < 1 := by rw [← hft]; exact ((hcS.2 f hf'.1).2).2 hnu
    have heq := hnm z hz S hS hcS t htle ⟨f, hf, hft⟩
    have hp := pow_pos (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.idealNormPos g A s' hM'.st z hz) d
    show A.idealNorm s'' z < A.idealNorm s' z ^ d
    rw [heq]; nlinarith
  · rintro w ⟨hwN, hwL⟩
    obtain ⟨R', hR', hcR'⟩ := h.ce A s' hM'.st w hwL
    obtain ⟨S', hS', hcS', hdom'⟩ := (hpts A L B' s' hM'').2.2.2 w hwL R' hR' hcR'
    obtain ⟨t, htle, f, hf, hft⟩ := h.mx A L B' (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ) hclst w hwL S' hS' hcS'
    have heq := hnm w hwL S' hS' hcS' t htle ⟨f, hf, hft⟩
    have hwN' : A.idealNorm s'' w < A.idealNorm s' w ^ d := hwN
    have hp := pow_pos (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.idealNormPos g A s' hM'.st w hwL) d
    have ht1 : t < 1 := by rw [heq] at hwN'; nlinarith
    have hS'ξ : S' ≤ ξ := by
      by_contra hn
      have h1m : (1 : L.formField) ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ S' := ⟨S'.one_mem, fun hle => absurd hle hn⟩
      have h1t := htle 1 h1m
      rw [map_one, w.one] at h1t
      linarith
    have hS'I : S' ∈ Desingularization.LogRegularModels.normalizedBlowup B.toTowerFrame.space I := by
      have h0 : S' ∈ F'.X := hS'
      rw [hX] at h0; exact h0
    have hsn := hsnc ξ C.r hr hξ S' hS'I hS'ξ
    have hm := hm1 B.toTowerFrame φ N E I ξ C.r hG hI hiso hξ hr S' hS'I hS'ξ hsn
    have hv' := h.vt A L B' w hwL S' hS' hcS'
    exact h.sg A s' hM'.st w hwL R' hR' hcR' ((hg2 A L B' s' hM'' S' hS' hv').1 hm R' hR' hdom')

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
