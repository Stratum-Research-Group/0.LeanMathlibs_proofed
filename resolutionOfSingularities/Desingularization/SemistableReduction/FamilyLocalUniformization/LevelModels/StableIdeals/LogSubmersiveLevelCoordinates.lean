import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelFamilies
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.FunctionFieldFormExistence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelLogCoordinates
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.LevelFunctionField
import Desingularization.SemistableReduction.LocalDominatingModels.PrincipalIdealPullbacks
import Desingularization.SemistableReduction.FamilyLocalUniformization.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.ChainPresentations
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def IsLevelFormOfPowerSeries (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {σ σ' : Type} (Φ : σ' ≃ σ) (τ : K → MvPowerSeries σ K) (τ' : L.formField → MvPowerSeries σ' L.formField) : Prop :=
  ∀ (y : L.formField) (d : σ' →₀ ℕ), L.incl (coeff d (τ' y)) = coeff (Finsupp.equivMapDomain Φ d) (τ (L.incl y))

theorem IsLevelFormOfPowerSeries.compExpand {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {σ₁ σ₁' σ₂ σ₂' : Type} {Φ₁ : σ₁' ≃ σ₁} {Φ₂ : σ₂' ≃ σ₂}
    {τ₁ : K → MvPowerSeries σ₁ K} {τ₁' : L.formField → MvPowerSeries σ₁' L.formField} {τ₂ : K → MvPowerSeries σ₂ K}
    {τ₂' : L.formField → MvPowerSeries σ₂' L.formField} (h₁ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelFormOfPowerSeries L Φ₁ τ₁ τ₁') (h₂ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelFormOfPowerSeries L Φ₂ τ₂ τ₂') :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelFormOfPowerSeries L (Φ₁.sumCongr Φ₂) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.composeExpansions τ₁ τ₂) (Desingularization.SemistableReduction.BallPresentations.compExpand τ₁' τ₂') := by
  intro y d
  have e1 : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Φ₁.sumCongr Φ₂) d)).1 =
      Finsupp.equivMapDomain Φ₁ (Finsupp.sumFinsuppEquivProdFinsupp d).1 := by
    ext i; simp [Finsupp.equivMapDomain_apply]
  have e2 : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Φ₁.sumCongr Φ₂) d)).2 =
      Finsupp.equivMapDomain Φ₂ (Finsupp.sumFinsuppEquivProdFinsupp d).2 := by
    ext i; simp [Finsupp.equivMapDomain_apply]
  show L.incl (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 (τ₁' (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂' y)))) =
    coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Φ₁.sumCongr Φ₂) d)).1
      (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Φ₁.sumCongr Φ₂) d)).2 (τ₂ (L.incl y))))
  rw [e1, e2, h₁, h₂]

theorem IsLevelFormOfPowerSeries.of_isLevelFormPresentation {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K} {p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField} (h : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p') :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelFormOfPowerSeries L (finCongr h.choose) (fun f => p.τ f) (fun f => p'.τ f) := h.choose_spec.2.2

theorem IsLevelFormOfPowerSeries.const (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelFormOfPowerSeries L (Equiv.refl Empty) (fun f : K => (C f : MvPowerSeries Empty K)) (fun f : L.formField => (C f : MvPowerSeries Empty L.formField)) := by
  intro y d
  have hd : d = 0 := by ext i; exact i.elim
  subst hd
  simp

def wordVariablesEquiv {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {p q : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K} {p' q' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField} (hp : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p')
    (hq : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L q q') : (Desingularization.SemistableReduction.BallPresentations.composeList [p', q']).σ ≃ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [p, q]).σ :=
  (finCongr hp.choose).sumCongr ((finCongr hq.choose).sumCongr (Equiv.refl Empty))

theorem isLevelFormOfPowerSeries_composeList {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {p q : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K} {p' q' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField} (hp : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p')
    (hq : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L q q') : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelFormOfPowerSeries L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.wordVariablesEquiv hp hq) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [p, q]).τ (Desingularization.SemistableReduction.BallPresentations.composeList [p', q']).τ :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelFormOfPowerSeries.compExpand (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelFormOfPowerSeries.of_isLevelFormPresentation hp) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelFormOfPowerSeries.compExpand (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelFormOfPowerSeries.of_isLevelFormPresentation hq) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelFormOfPowerSeries.const L))

def IsLogSubmersiveInLevelCoords (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PowerSeriesExpansion K) : Prop :=
  ∃ (c : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R)) (a : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) → s.σ),
    (∀ i, (c.e i : K) ∈ Set.range L.incl) ∧ (∀ i, c.y i ∈ Set.range L.incl) ∧ (∀ i, c.W i ∈ Set.range L.incl) ∧
    (∀ v i, (c.t v i : g.Eb) ∈ L.E) ∧
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
      (Sum.elim (fun i => C ((c.e i : K)⁻¹) * s.τ (c.e i))
        (Sum.elim (fun i => s.τ (c.y i)) (fun i => s.τ (c.W i))) i)))
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def rowsExceptLastEquiv (r c d : ℕ) : ({i : Fin (r + 1) // i ≠ Fin.last r} ⊕ Fin c ⊕ Fin d) ≃ (Fin r ⊕ Fin c ⊕ Fin d) :=
  Equiv.sumCongr (finSuccAboveEquiv (Fin.last r)).symm (Equiv.refl _)

theorem rowsExceptLastEquiv_inl (r c d : ℕ) (i : {i : Fin (r + 1) // i ≠ Fin.last r}) :
    ∃ i' : Fin r, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rowsExceptLastEquiv r c d (Sum.inl i) = Sum.inl i' ∧ i.1 = Fin.castSucc i' := by
  refine ⟨(finSuccAboveEquiv (Fin.last r)).symm i, rfl, ?_⟩
  have h := (finSuccAboveEquiv (Fin.last r)).apply_symm_apply i
  have h2 := congrArg Subtype.val h
  rw [finSuccAboveEquiv_apply] at h2
  have h3 : (Fin.last r).succAbove ((finSuccAboveEquiv (Fin.last r)).symm i) = i.1 := h2
  rw [Fin.succAbove_last] at h3
  exact h3.symm

theorem embedding_det_logJacobianMinor_eq (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} {πR : Set K} (c : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR)
    (he : ∀ i, (c.e i : K) ∈ Set.range L.incl) (ys : Fin c.c → L.formField) (hys : ∀ i, L.incl (ys i) = c.y i)
    (Ws : Fin c.d → L.formField) (hWs : ∀ i, L.incl (Ws i) = c.W i) {t q : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K} {t' q' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField}
    (ht : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L t t') (hq : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L q q') (a : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) → (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [t, q]).σ) :
    L.incl (Matrix.det (Matrix.of
      fun (i l : {i : Fin (c.r + 1) // i ≠ Fin.last c.r} ⊕ Fin c.c ⊕ Fin c.d) =>
        coeff (Finsupp.single ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.wordVariablesEquiv ht hq).symm (a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rowsExceptLastEquiv c.r c.c c.d l))) 1)
          (Sum.elim (fun i : {i : Fin (c.r + 1) // i ≠ Fin.last c.r} =>
              C ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L c.e he i.1 : L.formField)⁻¹) * (Desingularization.SemistableReduction.BallPresentations.composeList [t', q']).τ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L c.e he i.1))
            (Sum.elim (fun i => (Desingularization.SemistableReduction.BallPresentations.composeList [t', q']).τ (ys i)) (fun i => (Desingularization.SemistableReduction.BallPresentations.composeList [t', q']).τ (Ws i))) i))) =
    Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
      (Sum.elim (fun i => C ((c.e i : K)⁻¹) * (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [t, q]).τ (c.e i))
        (Sum.elim (fun i => (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [t, q]).τ (c.y i)) (fun i => (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [t, q]).τ (c.W i))) i)) := by
  set Φ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.wordVariablesEquiv ht hq with hΦ
  have hw := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLevelFormOfPowerSeries_composeList ht hq
  rw [RingHom.map_det, ← Matrix.det_submatrix_equiv_self (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rowsExceptLastEquiv c.r c.c c.d)]
  congr 1
  ext i l
  have hs : ∀ x : (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [t, q]).σ, Finsupp.equivMapDomain Φ (Finsupp.single (Φ.symm x) 1) = Finsupp.single x 1 := by
    intro x; rw [Finsupp.equivMapDomain_single, Equiv.apply_symm_apply]
  rcases i with i | i | i
  · obtain ⟨i', hi1, hi2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rowsExceptLastEquiv_inl c.r c.c c.d i
    show L.incl (coeff _ (C ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L c.e he i.1 : L.formField)⁻¹) * (Desingularization.SemistableReduction.BallPresentations.composeList [t', q']).τ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L c.e he i.1))) = _
    rw [Matrix.submatrix_apply, Matrix.of_apply, hi1]
    simp only [Sum.elim_inl]
    rw [coeff_C_mul, coeff_C_mul, map_mul, hw, hs, hi2, map_inv₀, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_levelCoordinates_castSucc]
  · show L.incl (coeff _ ((Desingularization.SemistableReduction.BallPresentations.composeList [t', q']).τ (ys i))) = _
    rw [hw, hs, hys]; rfl
  · show L.incl (coeff _ ((Desingularization.SemistableReduction.BallPresentations.composeList [t', q']).τ (Ws i))) = _
    rw [hw, hs, hWs]; rfl

theorem isRelativelyLogSubmersive_of_isLogSubmersiveInLevelCoords (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K)
    (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) {t q : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K} {t' q' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField}
    (ht : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L t t') (hq : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L q q') (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLogSubmersiveInLevelCoords L R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [t, q])) :
    Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.IsRelativelyLogSubmersive L.uniformizerIdeal (L.comapSubalgebra R) L.formUniformizer (Desingularization.SemistableReduction.BallPresentations.composeList [t', q']) := by
  obtain ⟨c, a, he, hy, hW, hE, hdet⟩ := h
  obtain ⟨τ, hτ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_eq_uniformizer_zpow L.toDiscretelyValuedSubfield c.t hE
  choose ys hys using hy
  choose Ws hWs using hW
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLogCoord p L R hF hV hP c he ys hys Ws hWs τ hτ, Fin.last c.r,
    fun l => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.wordVariablesEquiv ht hq).symm (a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rowsExceptLastEquiv c.r c.c c.d l)), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_last L c.e he, ?_⟩
  apply Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_isUnitIn_embedding
  exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_det_logJacobianMinor_eq L c he ys hys Ws hWs ht hq a).symm ▸ hdet
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

def EventuallyLogSubmersiveOfUnitRadius (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) →
    Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K => ∀ m ∈ A.c.M, ∀ R ∈ A.variety, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R → ∀ q ∈ m.presentationsAt R, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R q.T →
      Desingularization.SemistableReduction.LevelSubrings.PresentationIsOfLevel L A.c.tor → Desingularization.SemistableReduction.LevelSubrings.PresentationIsOfLevel L q → A.c.tor.PreservesSubalgebra R → q.PreservesSubalgebra R → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLogSubmersiveInLevelCoords L R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [A.c.tor, q])

theorem presentationIsOfLevel_of_isLevelFormPresentation {K : Type u} [Field K] [Algebra g.Eb K] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K}
    {p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField} (h : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p') : Desingularization.SemistableReduction.LevelSubrings.PresentationIsOfLevel L p := by
  obtain ⟨hN, hT, -, hτ⟩ := h
  refine ⟨fun y d => ⟨coeff (Finsupp.equivMapDomain (finCongr hN).symm d) (p'.τ y), ?_⟩, ⟨_, hT⟩⟩
  have hd : Finsupp.equivMapDomain (finCongr hN) (Finsupp.equivMapDomain (finCongr hN).symm d) = d := by
    ext i; simp [Finsupp.equivMapDomain_apply]
  rw [hτ, hd]

private theorem exists_mem_of_forall₂_of_mem_right {α β : Type*} {r : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ r l l') :
    ∀ b ∈ l', ∃ a ∈ l, r a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih b hb; exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem relativeUnitAtVerticalPoints_of_eventuallyLogSubmersive (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (hU : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyLogSubmersiveOfUnitRadius g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RelativeUnitAtVerticalPoints g := by
  intro A hne
  obtain ⟨L₀, h⟩ := hU A hne
  refine ⟨L₀, fun L hL D M hV hlift m hm S hS hpis q hq hT => ?_⟩
  obtain ⟨R, hR, hv, hP, rfl⟩ := hV S hS (Or.inl hpis)
  obtain ⟨m₀, hm₀, hl⟩ := exists_mem_of_forall₂_of_mem_right hlift m hm
  obtain ⟨q₀, hq₀, hd⟩ := (hl _ hS R hR ⟨le_rfl, subset_rfl⟩).1 q hq
  have hT₀ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R q₀.T := by rw [← hd.choose_spec.1]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_embedding_of_isUnitIn_comapSubalgebra L R hT
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hkt : D.t.IsDefinedOver (L.comapSubalgebra R) := (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations kk p 0 hE).keeps_sp D.isTor D.F.inv _ hS
  have hkq : q.IsDefinedOver (L.comapSubalgebra R) := (Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainFamilyProperties.preservesCoeffs_of_mem_presAt (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties kk p 0 hE) D.F.var subset_rfl m hS hq).1
  have hkt₀ := (Desingularization.SemistableReduction.LevelSubrings.presentationEquivIffLevelForm kk g A.K L A.c.tor D.t R D.tor (Or.inr ⟨hv, hP⟩)).2 hkt
  have hkq₀ := (Desingularization.SemistableReduction.LevelSubrings.presentationEquivIffLevelForm kk g A.K L q₀ q R hd (Or.inr ⟨hv, hP⟩)).2 hkq
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isRelativelyLogSubmersive_of_isLogSubmersiveInLevelCoords p L R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isFunctionField_of_isSeparatedVariety g A.F.var) hv hP D.tor hd
    (h L hL m₀ hm₀ R hR hv hP q₀ hq₀ hT₀ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.presentationIsOfLevel_of_isLevelFormPresentation D.tor) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.presentationIsOfLevel_of_isLevelFormPresentation hd) hkt₀ hkq₀)
  have h2 : Desingularization.LogRegularModels.pullback D.F.X D.F.π (L.comapSubalgebra R) = L.uniformizerIdeal (L.comapSubalgebra R) := by
    rw [D.hπ]; exact Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices.pullback_principalIdeal hS ⟨le_rfl, subset_rfl⟩ L.formUniformizer
  unfold Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.IsRelativelyLogSubmersive
  rw [h2]
  exact h1
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
