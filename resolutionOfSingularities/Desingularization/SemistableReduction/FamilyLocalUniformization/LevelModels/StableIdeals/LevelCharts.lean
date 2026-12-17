import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelFormReparametrization
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralReparametrization
import Desingularization.SemistableReduction.SeriesFamilies.PointsOfLocalization
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LevelTaylorExpansion
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormEqBaseChange
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FiniteSubfieldCorrespondence
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExistsForm
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk Ks : Type u} [Field kk] [Field Ks] [Algebra kk Ks]

theorem mem_closure_of_mem {R : Subalgebra kk Ks} {I : Set Ks} {f : Ks} (hf : f ∈ I) : f ∈ Desingularization.LogRegularModels.integralClosureIdeal R I := by
  refine ⟨1, fun i => if i = 1 then -f else 0, one_pos, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · subst h; rw [pow_one]; exact Submodule.neg_mem _ (Submodule.subset_span hf)
    · exact Submodule.zero_mem _
  · simp

theorem isDefinedOver_localizationAt_of_isAlgebraicOn {p : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk Ks} {A : Subalgebra kk Ks} (h : p.IsAlgebraicOn A) {q : Ideal A} (hq : q.IsPrime) :
    p.IsDefinedOver (Desingularization.LogRegularModels.localizationAt A q) := by
  obtain ⟨-, B, s, t, hB, -, -, -, ht, -⟩ := h
  have hA : ∀ a : A, Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (A : Set Ks) (p.τ a) := fun a => by rw [← ht a]; exact hB _ (t _).2
  have hle := Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.le_localizationAt A q
  intro f hf
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hq).1 hf
  have hb0 : (b : Ks) ≠ 0 := by
    intro h0; apply hb; have : b = 0 := Subtype.ext h0
    rw [this]; exact q.zero_mem
  rw [div_eq_mul_inv, map_mul]
  refine Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.hasCoeffsIn_mul _ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.hasCoeffsIn_mono hle (hA a)) ?_
  refine Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.hasCoeffsIn_of_mul_eq_one _ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.hasCoeffsIn_mono hle (hA b)) ?_ ?_
  · rw [p.id0]; exact Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.inv_mem_localization b hb
  · rw [← map_mul, mul_inv_cancel₀ hb0, map_one]

theorem stable_pullback_of_isDefinedOver {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair kk Ks j} {ϖ : Ks} (hπ : F.π = Desingularization.SemistableReduction.Cubes.principalIdeal ϖ) {M : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.ChartFamily F.X}
    (hfix : ∀ i, (M.p i).τ ϖ = C ϖ) (heq : ∀ S ∈ F.X, ∀ p ∈ M.presAt S, p.IsDefinedOver S) :
    M.IsStable F.X (Desingularization.LogRegularModels.pullback F.X F.π) := by
  intro S hS p hp f hf
  have hfix' : p.τ ϖ = C ϖ := by obtain ⟨i, rfl, -⟩ := hp; exact hfix i
  have key : ∃ s ∈ S, f = ϖ * s := by
    refine Submodule.span_induction (p := fun f _ => ∃ s ∈ S, f = ϖ * s) ?_ ?_ ?_ ?_ hf
    · rintro x ⟨R', -, hdom, hx⟩
      rw [hπ] at hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      exact ⟨a, hdom.1 a.2, by simp [Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
    · exact ⟨0, S.zero_mem, by simp⟩
    · rintro x y - - ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩; exact ⟨s + t, S.add_mem hs ht, by ring⟩
    · rintro r x - ⟨s, hs, rfl⟩
      exact ⟨r * s, S.mul_mem r.2 hs, by simp [Subalgebra.smul_def, smul_eq_mul]; ring⟩
  obtain ⟨s, hs, rfl⟩ := key
  intro d
  rw [map_mul, hfix', coeff_C_mul]
  apply Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_closure_of_mem
  apply Submodule.subset_span
  refine ⟨S, hS, ⟨le_rfl, subset_rfl⟩, ?_⟩
  rw [hπ]
  exact Submodule.mem_span_singleton.2 ⟨⟨_, heq S hS p hp s hs d⟩, by simp [Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

def LevelFrame.verticalPoints {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) : Set (Subalgebra kk L.formField) :=
  {S | (1 : L.formField) ∉ Desingularization.LogRegularModels.pullback D.F.X D.F.π S}

structure LevelCharts {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) (m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.variety) where
  B : m.ι → Subalgebra kk L.formField
  chart : ∀ i, Desingularization.LogRegularModels.IsAffineChart (B i) ∧ Desingularization.LogRegularModels.spec (B i) ⊆ D.F.X
  alg : ∀ i (p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField), Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L (m.p i) p' → p'.IsAlgebraicOn (B i)
  rad : ∀ i (p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField), Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L (m.p i) p' → ∀ S ∈ Desingularization.LogRegularModels.spec (B i),
    p'.T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback D.F.X D.F.π) S
  cover : ∀ S ∈ D.F.X, ∃ i, S ∈ Desingularization.LogRegularModels.spec (B i)
  at_iff : ∀ S ∈ D.F.X, ∀ R₀ ∈ A.variety, Desingularization.LogRegularModels.Dominates S (L.comapSubalgebra R₀) → ∀ i,
    ((∃ S₀ ∈ Desingularization.LogRegularModels.spec (B i), Desingularization.LogRegularModels.Dominates S S₀) ↔ ∃ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (m.A i), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R₀ R')
  vert : ∀ i l, ∀ S ∈ Desingularization.LogRegularModels.spec (B i) ∩ Desingularization.LogRegularModels.spec (B l), S ∈ D.verticalPoints →
    ∃ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (m.A i) ∩ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (m.A l), S = L.comapSubalgebra R
  meet : ∀ i l, (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (m.A i) ∩ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (m.A l)).Nonempty
  sep : ∀ S ∈ D.F.X, ∀ i, ∀ S₀ ∈ Desingularization.LogRegularModels.spec (B i), Desingularization.LogRegularModels.Dominates S S₀ → S = S₀

def ExistsLevelCharts (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) →
    Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K => Nonempty (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) →
      ∃ D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L, D.VerticalPointsAreLevelForms ∧ ∀ m ∈ A.c.M, Nonempty (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelCharts D m)

noncomputable def levelFamily {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) {m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.variety}
    (C : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelCharts D m) (p' : m.ι → Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField) (hp' : ∀ i, Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L (m.p i) (p' i))
    (hc : ∀ i l, ∀ S ∈ Desingularization.LogRegularModels.spec (C.B i) ∩ Desingularization.LogRegularModels.spec (C.B l), ((p' i).T = (p' l).T ∧ (p' i).N = (p' l).N) ∧
      (S ∈ D.verticalPoints → ∃ c, Desingularization.SemistableReduction.BallPresentations.IsReparametrization S c ∧ ∀ f, (p' l).τ f = subst c ((p' i).τ f))) : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.ChartFamily D.F.X where
  ι := m.ι
  fin := m.fin
  A := C.B
  p := p'
  chart i := ⟨(C.chart i).1, (C.chart i).2, C.alg i _ (hp' i), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.grp_of_isLevelFormPresentation (hp' i) (m.chart i).2.2.2⟩
  cover := C.cover
  vt := D.verticalPoints
  compat := hc

theorem levelCharts_compatible_on_overlap {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) {m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.variety}
    (C : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelCharts D m) {K₀ : Subfield A.K} (hK : (K₀ : Set A.K) ⊆ Set.range L.incl) (p' : m.ι → Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField)
    (hp' : ∀ i, Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L (m.p i) (p' i))
    (hRep : ∀ i l, ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (m.A i) ∩ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (m.A l), ∃ c, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsChangeOfParameters R c ∧
      (∀ a d, coeff d (c a) ∈ K₀) ∧ ∀ f, (m.p l).τ f = subst c ((m.p i).τ f)) :
    ∀ i l, ∀ S ∈ Desingularization.LogRegularModels.spec (C.B i) ∩ Desingularization.LogRegularModels.spec (C.B l), ((p' i).T = (p' l).T ∧ (p' i).N = (p' l).N) ∧
      (S ∈ D.verticalPoints → ∃ c, Desingularization.SemistableReduction.BallPresentations.IsReparametrization S c ∧ ∀ f, (p' l).τ f = subst c ((p' i).τ f)) := by
  intro i l S hS
  obtain ⟨R, hR⟩ := C.meet i l
  obtain ⟨hT, c, ⟨-, hN, -⟩, -⟩ := m.compat i l R hR
  refine ⟨⟨L.incl.injective ?_, ?_⟩, fun hv => ?_⟩
  · rw [(hp' i).2.1, (hp' l).2.1, hT]
  · rw [(hp' i).1, (hp' l).1]; exact hN.symm
  · obtain ⟨R', hR', rfl⟩ := C.vert i l S hS hv
    obtain ⟨c, hc, hc0, hid⟩ := hRep i l R' hR'
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isReparam_of_isLevelFormPresentation hK (hp' i) (hp' l) hc hc0 hid

theorem levelFamily_lifts {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) {m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.variety}
    (C : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelCharts D m) (p' : m.ι → Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField) (hp' : ∀ i, Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L (m.p i) (p' i)) hc :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LiftsFamily D m (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFamily D C p' hp' hc) := by
  intro S hS R₀ hR₀ hdom
  constructor
  · rintro p ⟨i, rfl, S₀, hS₀, hd⟩
    exact ⟨m.p i, ⟨i, rfl, (C.at_iff S hS R₀ hR₀ hdom i).1 ⟨S₀, hS₀, hd⟩⟩, hp' i⟩
  · rintro p ⟨i, rfl, h⟩
    exact ⟨p' i, ⟨i, rfl, (C.at_iff S hS R₀ hR₀ hdom i).2 h⟩, hp' i⟩

theorem forall₂_attach_map {α β : Type*} {r : α → β → Prop} (l : List α) (f : {x // x ∈ l} → β)
    (h : ∀ x : {x // x ∈ l}, r x.1 (f x)) : List.Forall₂ r l (l.attach.map f) := by
  conv => lhs; rw [← List.attach_map_subtype_val l]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun x _ => h x

theorem existsLevelFamilies_of_existsLevelCharts (hCh : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelCharts g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelFamilies g := by
  intro A hne
  obtain ⟨K₀, hK₀, -, hMlev, hRep, -, -⟩ := A.c.lev
  obtain ⟨L₀, hL₀⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rangeEmbeddingIsFiniteSubfieldCorrespondence_of_existsForm Desingularization.SemistableReduction.LevelSubrings.existsForm.{u} kk g A.K).2 K₀ hK₀
  have hin : ∀ x ∈ K₀, x ∈ Set.range L₀.incl := fun x hx => by
    rw [← hL₀] at hx; exact RingHom.mem_fieldRange.1 hx
  have hpl : ∀ m ∈ A.c.M, ∀ i, Desingularization.SemistableReduction.LevelSubrings.PresentationIsOfLevel L₀ (m.p i) := fun m hm i =>
    ⟨fun y d => hin _ ((hMlev m hm i).2 _ (by rw [← hL₀]; exact RingHom.mem_fieldRange.2 ⟨y, rfl⟩) d),
      hin _ (hMlev m hm i).1⟩
  have hdir := (Desingularization.SemistableReduction.LevelSubrings.formsDirected.{u} kk g A.K).1
  have hlev : Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K => (K₀ : Set A.K) ⊆ Set.range L.incl ∧ L₀ ≤ L := by
    refine ⟨L₀, fun L hL => ⟨fun x hx => ?_, hL⟩⟩
    have h2 : L₀.incl.fieldRange ≤ L.incl.fieldRange := hL.2
    rw [hL₀] at h2
    exact RingHom.mem_fieldRange.1 (h2 hx)
  obtain ⟨L₁, h⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.and hdir (hCh A hne) hlev
  refine ⟨L₁, fun L hL hD => ?_⟩
  obtain ⟨hCL, hK, hLL⟩ := h L hL
  obtain ⟨D, hV, hC⟩ := hCL hD
  have hp' : ∀ m ∈ A.c.M, ∀ i, ∃ p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField, Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L (m.p i) p' := fun m hm i =>
    (Desingularization.SemistableReduction.LevelSubrings.presentationLevelMonotoneAndHasLevelForm_of_formEqBaseChangeOfLE Desingularization.SemistableReduction.LevelSubrings.form_eq_baseChange_of_le.{u} kk g A.K L (m.p i) ((Desingularization.SemistableReduction.LevelSubrings.presentationLevelMonotoneAndHasLevelForm_of_formEqBaseChangeOfLE Desingularization.SemistableReduction.LevelSubrings.form_eq_baseChange_of_le.{u} kk g A.K L₀ (m.p i) (hpl m hm i)).1 L hLL)).2
  let fam : {m // m ∈ A.c.M} → Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.ChartFamily D.F.X := fun x =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFamily D (Classical.choice (hC x.1 x.2)) (fun i => (hp' x.1 x.2 i).choose) (fun i => (hp' x.1 x.2 i).choose_spec)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCharts_compatible_on_overlap D _ hK _ (fun i => (hp' x.1 x.2 i).choose_spec) (hRep x.1 x.2))
  refine ⟨D, A.c.M.attach.map fam, hV, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.forall₂_attach_map _ _ fun x => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFamily_lifts D _ _ _ _, ?_⟩
  intro m' hm'
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm'
  have hfix : ∀ i, ((fam x).p i).τ L.formUniformizer = C L.formUniformizer := fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.expand_formUniformizer_eq_C (hp' x.1 x.2 i).choose_spec
  refine ⟨hfix, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stable_pullback_of_isDefinedOver D.hπ hfix ?_, fun i => Or.inr ((Classical.choice (hC x.1 x.2)).rad i _
    (hp' x.1 x.2 i).choose_spec), fun R _ h1 => h1⟩
  rintro S hS p ⟨i, rfl, S₀, hS₀, hd⟩
  rw [(Classical.choice (hC x.1 x.2)).sep S hS i S₀ hS₀ hd]
  obtain ⟨q, hq, rfl⟩ := hS₀
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isDefinedOver_localizationAt_of_isAlgebraicOn ((Classical.choice (hC x.1 x.2)).alg i _ (hp' x.1 x.2 i).choose_spec) hq

theorem existsLevelChain_of_existsLevelCharts (hCh : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelCharts g) (hU : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RelativeUnitAtVerticalPoints g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelChain g :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsLevelChain_of_existsLevelFamilies (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsLevelFamilies_of_existsLevelCharts hCh) hU Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFormCommutes (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rangeEmbeddingIsFiniteSubfieldCorrespondence_of_existsForm Desingularization.SemistableReduction.LevelSubrings.existsForm)
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
