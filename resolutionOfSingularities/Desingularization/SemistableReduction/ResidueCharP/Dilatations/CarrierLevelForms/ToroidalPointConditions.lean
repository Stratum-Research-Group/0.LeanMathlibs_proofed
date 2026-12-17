import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogMonomialIndependence
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ChartLocalRingLift
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelMonoidAlgebra
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.SaturatedPolytopeMonoid
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem exists_isLogChartWith_of_maximalIdeal_span {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K) (hB : SpecLocalizationProperties L.valuation) {r s m d : ℕ}
    (t : Fin m → Fin r → g.Ebˣ) (hm : 0 < m) (ε : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField) (W : Fin d → L.FormField) (hW : ∀ i, W i ∈ logChartAlgebra L t ε z)
    {Bl C : Subalgebra L.valuation.integer L.FormField} (hC : C.FG) (hCf : IsFractionSubalgebra C) (hBl : Bl ∈ spec C) (hP : logChartAlgebra L t ε z ≤ Bl) (hPfg : (logChartAlgebra L t ε z).FG)
    {G0 : Set L.FormField} (hG0P : G0 ⊆ logChartAlgebra L t ε z) (hG0 : G0 ⊆ nonunitsIn Bl) (hmax : nonunitsIn Bl ⊆ span Bl G0)
    (hsep : ∀ f ∈ Bl, ∃ q : MvPolynomial (Option (Fin d)) L.E, (∀ n, L.valuation (q.coeff n) ≤ 1) ∧
      MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ nonunitsIn Bl ∧
      IsUnitIn Bl (MvPolynomial.aeval (fun o => Option.elim o f W) (MvPolynomial.pderiv none q)))
    (hdim : ((r + s : ℕ) : Cardinal.{u}) ≤ Algebra.trdeg L.E L.FormField) :
    ∃ As, IsLogChartWith L As t ε z ∧ Bl ∈ spec As ∧ C ≤ As := by
  have hloc := (hB.spec_iff.1 hBl).1
  have hCB : C ≤ Bl := (hB.spec_iff.1 hBl).2.1
  have hEssFiniteType := essFiniteType_of_mem_spec hB hC hBl
  have hun := formallyUnramified_of_span_nonunits_of_separable hB hP hloc hEssFiniteType hG0P hG0 hmax hW hsep
  have hfr : IsFractionSubalgebra Bl := fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hCf x
    exact ⟨a, hCB ha, b, hCB hb, hb0, rfl⟩
  have hind := logMonomialsLinearIndependent_of_le_trdeg hfr hEssFiniteType ε (polytopeMonoid L.toDiscreteSubfieldOver t) z (Fin.elim0 : Fin 0 → L.FormField) hP hun (by simpa using hdim)
  have hn := logChartAlgebraIntegrallyClosed kk g B K L r s m t ε z (fun h => by omega) hind
  obtain ⟨A₁, hch, hCA, hmem, h, het⟩ := exists_isAffineChart_isEtaleInclusion_of_unramified hB (etaleOfFormallyUnramifiedInjective L.valuation) hPfg hn hC hCf hBl hP hun
  exact ⟨A₁, ⟨hch, fun h => by omega, ⟨h, het⟩, hind⟩, hmem, hCA⟩

section
variable {X : DilatationContext g} {P : LocalData X}

structure LocalBlowupConditions (D : MonomialData X.L) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField) (M' : ℕ) (ν : Fin D.l → Fin co.C.r → ℤ) : Prop where
  ok : D.IsAdmissible X.ξ
  hyp : X.Hypotheses D.monomialList
  loc : P.IsAdapted D.monomialLevelList
  s1 : ∃ M₁, MarginLiftData M₁ co
  s2 : ∃ Hf M, PrincipalGeneratorData D.monomialList Hf M co h
  s3 : MonomialUnitData D co h M' ν
  spannedByNormalizedMonomials : IsSpannedByNormalizedMonomials D co h

def toricCoords (D : MonomialData X.L) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField) : Fin (D.r + co.C.r) → X.L.FormField := Fin.append (latticeGenerator D h) co.e

def maximalIdealGenerators (D : MonomialData X.L) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField) : Set X.L.FormField :=
  Set.range (fun k => normalizedMonomial D co h (D.q k)) ∪ Set.range co.e ∪ Set.range co.y

def PolytopeCarriesMonoid (D : MonomialData X.L) (co : LogCoordChoice P) {m : ℕ} (t : Fin m → Fin (D.r + co.C.r) → g.Ebˣ) : Prop :=
  ∀ (u : X.L.E) (n : ℤ) (a : Fin (D.r + co.C.r) → ℤ), X.L.valuation u = 1 → ((u * X.L.subfieldUniformizer ^ n, a) ∈ polytopeMonoid X.L.toDiscreteSubfieldOver t ↔ (n, a) ∈ sharpMonoid D co)
end

def ExistsCarryingPolytope (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L) (P : LocalData X) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField) (M' : ℕ) (ν : Fin D.l → Fin co.C.r → ℤ), LocalBlowupConditions D co h M' ν → 1 ≤ P.e →
    ∃ (m : ℕ) (t : Fin m → Fin (D.r + co.C.r) → g.Ebˣ), 0 < m ∧ PolytopeCarriesMonoid D co t

def PolytopeAlgebraLe (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L) (P : LocalData X) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField) (M' : ℕ) (ν : Fin D.l → Fin co.C.r → ℤ), LocalBlowupConditions D co h M' ν →
    ∀ (m : ℕ) (t : Fin m → Fin (D.r + co.C.r) → g.Ebˣ) (ε : Fin (D.r + co.C.r) → X.L.FormFieldˣ), PolytopeCarriesMonoid D co t → (∀ i, (ε i : X.L.FormField) = toricCoords D co h i) →
      logChartAlgebra X.L t ε (Fin.append co.y co.W) ≤ sharpCenterAlgebra D co h ∧ (logChartAlgebra X.L t ε (Fin.append co.y co.W)).FG ∧ maximalIdealGenerators D co h ⊆ logChartAlgebra X.L t ε (Fin.append co.y co.W)

def MaximalIdealGenerated (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L) (P : LocalData X) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField) (M' : ℕ) (ν : Fin D.l → Fin co.C.r → ℤ), LocalBlowupConditions D co h M' ν →
    maximalIdealGenerators D co h ⊆ nonunitsIn (sharpCenterAlgebra D co h) ∧ nonunitsIn (sharpCenterAlgebra D co h) ⊆ span (sharpCenterAlgebra D co h) (maximalIdealGenerators D co h)

def ResidueSeparable (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L) (P : LocalData X) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField) (M' : ℕ) (ν : Fin D.l → Fin co.C.r → ℤ), LocalBlowupConditions D co h M' ν →
    ∀ f ∈ sharpCenterAlgebra D co h, ∃ q : MvPolynomial (Option (Fin co.C.d)) X.L.E, (∀ n, X.L.valuation (q.coeff n) ≤ 1) ∧
      MvPolynomial.aeval (fun o => Option.elim o f co.W) q ∈ nonunitsIn (sharpCenterAlgebra D co h) ∧
      IsUnitIn (sharpCenterAlgebra D co h) (MvPolynomial.aeval (fun o => Option.elim o f co.W) (MvPolynomial.pderiv none q))

def ExistsFiniteTypeChart (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L) (P : LocalData X) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField) (M' : ℕ) (ν : Fin D.l → Fin co.C.r → ℤ), LocalBlowupConditions D co h M' ν →
    ∃ C : Subalgebra X.L.valuation.integer X.L.FormField, C.FG ∧ IsFractionSubalgebra C ∧ sharpCenterAlgebra D co h ∈ spec C

def RankAddTrdegLe (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → (D.r : Cardinal.{u}) + Algebra.trdeg kk X.K' ≤ Algebra.trdeg X.L.E X.L.FormField

section
variable {X : DilatationContext g} {P : LocalData X}

theorem LocalBlowupConditions.apply_generatorMonomial_ne_zero {D : MonomialData X.L} {co : LogCoordChoice P} {h : X.L.FormField → X.L.FormField} {M' : ℕ} {ν : Fin D.l → Fin co.C.r → ℤ} (hS : LocalBlowupConditions D co h M' ν) (k : Fin D.l) : h (D.generatorMonomial k) ≠ 0 := by
  obtain ⟨Hf, M, s2⟩ := hS.s2
  have hu := s2.unit (D.generatorMonomial k) (List.mem_append_left _ ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩))
  intro h0
  rw [h0, zero_div] at hu
  exact hu.2.1 rfl

theorem LocalBlowupConditions.uniformizerForm_ne_zero (X : DilatationContext g) : X.L.uniformizerForm ≠ 0 := (map_ne_zero _).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := X.L.valuation))

theorem LocalBlowupConditions.boundaryCoords_ne_zero {D : MonomialData X.L} {co : LogCoordChoice P} {h : X.L.FormField → X.L.FormField} {M' : ℕ} {ν : Fin D.l → Fin co.C.r → ℤ} (hS : LocalBlowupConditions D co h M' ν) (i : Fin co.C.r) : co.e i ≠ 0 := by
  obtain ⟨M₁, s1⟩ := hS.s1
  obtain ⟨hm, hl⟩ := (s1.e_lift i).2
  intro h0
  have : X.ρ ⟨co.e i, hm⟩ = 0 := by
    have : (⟨co.e i, hm⟩ : X.ξ) = 0 := Subtype.ext h0
    rw [this, map_zero]
  rw [hl] at this
  exact (co.C.e i).ne_zero this

theorem LocalBlowupConditions.latticeGenerator_ne_zero {D : MonomialData X.L} {co : LogCoordChoice P} {h : X.L.FormField → X.L.FormField} {M' : ℕ} {ν : Fin D.l → Fin co.C.r → ℤ} (hS : LocalBlowupConditions D co h M' ν) (i : Fin D.r) : latticeGenerator D h i ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (LocalBlowupConditions.uniformizerForm_ne_zero X)) (Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hS.apply_generatorMonomial_ne_zero k))

theorem LocalBlowupConditions.toricCoords_ne_zero {D : MonomialData X.L} {co : LogCoordChoice P} {h : X.L.FormField → X.L.FormField} {M' : ℕ} {ν : Fin D.l → Fin co.C.r → ℤ} (hS : LocalBlowupConditions D co h M' ν) (i : Fin (D.r + co.C.r)) : toricCoords D co h i ≠ 0 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [toricCoords, Fin.append_left]; exact hS.latticeGenerator_ne_zero i
  · rw [toricCoords, Fin.append_right]; exact hS.boundaryCoords_ne_zero i
end

theorem sharpAlgebraIsToroidalPoint_of_localConditions [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hB : ∀ L : DiscreteSubfield g, SpecLocalizationProperties L.valuation) (hM : ExistsCarryingPolytope g) (hP : PolytopeAlgebraLe g) (hX : MaximalIdealGenerated g) (hSp : ResidueSeparable g) (hF : ExistsFiniteTypeChart g) (hQ : RankAddTrdegLe g) : SharpAlgebraIsToroidalPoint g := by
  intro X D hD hXh Hf hHf s d hs M'
  refine ⟨1, fun P _ _ he hAt M₁ M co h ν c1 c2 c3 c4 => ?_⟩
  have hS : LocalBlowupConditions D co h M' ν := ⟨hD, hXh, hAt, ⟨M₁, c1⟩, ⟨Hf, M, c2⟩, c3, c4⟩
  obtain ⟨m, t, hm, ht⟩ := hM X D P co h M' ν hS he
  let ε : Fin (D.r + co.C.r) → X.L.FormFieldˣ := fun i => Units.mk0 (toricCoords D co h i) (hS.toricCoords_ne_zero i)
  obtain ⟨hle, hfg, hG⟩ := hP X D P co h M' ν hS m t ε ht (fun _ => rfl)
  obtain ⟨hG0, hmax⟩ := hX X D P co h M' ν hS
  obtain ⟨C, hC, hCf, hBl⟩ := hF X D P co h M' ν hS
  have hdim : ((D.r + co.C.r + (co.C.c + co.C.d) : ℕ) : Cardinal.{u}) ≤ Algebra.trdeg X.L.E X.L.FormField := by
    refine le_trans (le_of_eq ?_) (hQ X D hD hXh)
    rw [co.C.dim]
    push_cast
    ring
  have hW : ∀ i, co.W i ∈ logChartAlgebra X.L t ε (Fin.append co.y co.W) := fun i =>
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨Fin.natAdd _ i, Fin.append_right _ _ i⟩))
  obtain ⟨As, hch, hmem, -⟩ := exists_isLogChartWith_of_maximalIdeal_span X.L (hB X.L.toDiscreteSubfieldOver) t hm ε (Fin.append co.y co.W) co.W hW hC hCf hBl hle hfg hG hG0 hmax
    (hSp X D P co h M' ν hS) hdim
  exact ⟨m, t, ε, As, fun i => by show toricCoords D co h _ = _; rw [toricCoords, Fin.append_left], fun i => by show toricCoords D co h _ = _; rw [toricCoords, Fin.append_right],
    hch, hmem, ht⟩

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
