import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.VerticalBaseChangePoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ToricStrata
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.MonomialPullback
import Desingularization.SemistableReduction.LevelModels.RationalCones.LatticeForms
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.OpennessOfLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelStratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ModelsOfFormCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.BoundaryComponents
import Desingularization.SemistableReduction.LevelModels.RationalCones.ConeComplexIndexing
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.ConeComplexStrataOfVertical
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.ConcaveFunctionIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.StratumDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.GoodLocus
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.KnudsenMumfordWaterman Desingularization.SemistableReduction.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem exists_coneComplex_strata {K : Type u} [Field K] [Algebra g.Eb K] (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p]
    (hLevelPropertiesOfDiscrete : LevelPropertiesOfDiscrete g) (hDn : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (hSp : ExistsModelOfCoveredByFormCharts.{u}) (hVerticalPointsBijective : FormModelVerticalPointsBijective.{u}) (hSD : StratumDescendsOfVertical.{u}) (L₂ : FunctionFieldForm g K) (hT : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.PullbackMonomialsLocallyToric L₂.valuation) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V)
    (s : FormModel L₂ V) (hF : IsFunctionField g K)
    (hGL : ∀ R ∈ V, IsVertical g R → HasLogCoordOfLevel L₂ R) :
    ∃ (n : ℕ) (st : Fin n → Subalgebra g.vE.integer K) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)) (ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ)),
      IsConicalPolyhedralComplex n r Vc ℓ le gm ∧ Function.Injective st ∧
      (∀ j, st j ∈ V ∧ IsVertical g (st j) ∧ stratum g (st j) = st j) ∧
      (∀ R ∈ V, IsVertical g R → ∃ j, st j = stratum g R) ∧
      (∀ j, (∀ m ∈ levelMonomials L₂ (st j), ∀ m' ∈ levelMonomials L₂ (st j),
          ev j (m * m') = ev j m + ev j m' ∧ (ev j m = ev j m' ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (st j) (m / m'))) ∧
        (∀ φ, ∃ m ∈ levelMonomials L₂ (st j), ∃ m' ∈ levelMonomials L₂ (st j), φ = ev j m - ev j m') ∧
        (∀ φ, (∀ w ∈ Vc j, 0 ≤ φ w) ↔ ∃ m ∈ levelMonomials L₂ (st j), ev j m = φ) ∧
        ℓ j = ev j (L₂.incl L₂.uniformizerForm)) ∧
      (∀ j j', le j' j ↔ st j ≤ st j') ∧
      (∀ j j', le j' j → ∀ m ∈ levelMonomials L₂ (st j), ∀ w, ev j m (gm j' j w) = ev j' m w) := by
  by_cases hne : ∃ R ∈ V, IsVertical g R
  · exact exists_coneComplex_strata_of_exists_vertical p hLevelPropertiesOfDiscrete hDn hSp hVerticalPointsBijective hSD L₂ hT V hV s hF hGL hne
  · exact ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j _ => j.elim0, fun j _ => j.elim0,
      fun j => j.elim0,
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
        fun j => j.elim0, fun j => j.elim0⟩,
      fun j => j.elim0, fun j => j.elim0, fun R hR hv => absurd ⟨R, hR, hv⟩ hne, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0⟩

def sigmaCellClasses {h : ℕ} {K : Fin h → Type u} {n : Fin h → ℕ} {r : (i : Fin h) → Fin (n i) → ℕ}
    (ev : (i : Fin h) → (j : Fin (n i)) → K i → ((Fin (r i j) → ℤ) →+ ℤ)) (i : Fin h) :
    (b : Σ i, Fin (n i)) → K i → ((Fin (sigmaHeight r b) → ℤ) →+ ℤ)
  | ⟨i', j⟩ => if hh : i' = i then (by subst hh; exact ev i' j) else fun _ => 0

theorem sigmaCellClasses_mk {h : ℕ} {K : Fin h → Type u} {n : Fin h → ℕ} {r : (i : Fin h) → Fin (n i) → ℕ}
    (ev : (i : Fin h) → (j : Fin (n i)) → K i → ((Fin (r i j) → ℤ) →+ ℤ)) (i : Fin h) (j : Fin (n i)) :
    sigmaCellClasses ev i ⟨i, j⟩ = ev i j := by
  unfold sigmaCellClasses; exact dif_pos rfl
end

theorem strataComplexExistsAt_of_levelProperties (hLA : ExistsCommonLevelWithLogCoord.{u}) (hDn : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (hSp : ExistsModelOfCoveredByFormCharts.{u}) (hVerticalPointsBijective : FormModelVerticalPointsBijective.{u}) (hSD : StratumDescendsOfVertical.{u})
    (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk)
    (hLevelPropertiesOfDiscrete : LevelPropertiesOfDiscrete g) (hT : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.PullbackMonomialsLocallyToric L.valuation) : StrataComplexExistsAt g := by
  intro h K _ _ V hF hV hG hv L₁
  classical
  obtain ⟨L₂₀, L₂, hL12, hL2, hLev⟩ := hLA p kk g h K V hF hV hG L₁
  have hs : ∀ i, Nonempty (FormModel (L₂ i) (V i)) := fun i => hSp kk g (K i) (L₂ i) (V i) (hV i) (hLev i).1
  choose n st r Vc ℓ le gm evm hCC hinj hst hall hcell hle hcomp using fun i =>
    exists_coneComplex_strata p hLevelPropertiesOfDiscrete hDn hSp hVerticalPointsBijective hSD (L₂ i) (hT (L₂ i).toDiscreteSubfieldOver) (V i) (hV i) (hs i).some (hF i) (hLev i).2
  let E : (Σ i, Fin (n i)) ≃ Fin (∑ i, n i) := finSigmaFinEquiv
  obtain ⟨i₀, R₀, hR₀, hv₀⟩ := hv
  obtain ⟨j₀, -⟩ := hall i₀ R₀ hR₀ hv₀
  let cS : (i : Fin h) → Subalgebra g.vE.integer (K i) → (Σ i, Fin (n i)) := fun i R =>
    if hh : R ∈ V i ∧ IsVertical g R then ⟨i, (hall i R hh.1 hh.2).choose⟩ else ⟨i₀, j₀⟩
  have hcS : ∀ i, ∀ R ∈ V i, IsVertical g R → ∀ j, (cS i R = ⟨i, j⟩ ↔ st i j = stratum g R) := by
    intro i R hR hvR j
    have hh : R ∈ V i ∧ IsVertical g R := ⟨hR, hvR⟩
    have h1 : cS i R = ⟨i, (hall i R hh.1 hh.2).choose⟩ := dif_pos hh
    have h2 := (hall i R hh.1 hh.2).choose_spec
    rw [h1]
    constructor
    · intro h3
      have : (hall i R hh.1 hh.2).choose = j := eq_of_heq (Sigma.mk.inj_iff.1 h3).2
      rw [← this]; exact h2
    · intro h3
      rw [hinj i (h2.trans h3.symm)]
  have hcS' : ∀ i, ∀ R ∈ V i, IsVertical g R → ∃ j, cS i R = ⟨i, j⟩ ∧ st i j = stratum g R := by
    intro i R hR hvR
    obtain ⟨j, hj⟩ := hall i R hR hvR
    exact ⟨j, (hcS i R hR hvR j).2 hj, hj⟩
  have hcSst : ∀ i j, cS i (st i j) = ⟨i, j⟩ := fun i j =>
    (hcS i _ (hst i j).1 (hst i j).2.1 j).2 (hst i j).2.2.symm
  refine ⟨L₂₀, L₂, _, fun x => sigmaHeight r (E.symm x), fun x => Vc (E.symm x).1 (E.symm x).2, fun x => ℓ (E.symm x).1 (E.symm x).2,
    fun y x => sigmaFaceLE le (E.symm y) (E.symm x), fun y x => sigmaFaceMap gm (E.symm y) (E.symm x), fun i R => E (cS i R),
    fun x => (E.symm x).1, fun i x => sigmaCellClasses evm i (E.symm x), hL12, hL2,
    (IsConeComplexIndexed.sigma (r := r) (V := Vc) (ℓ := ℓ) (le := le) (g := gm) hCC).comap E.symm, hLev, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i R hR hvR
    obtain ⟨j, hj, hjs⟩ := hcS' i R hR hvR
    refine ⟨by simp only [Equiv.symm_apply_apply, hj], hjs ▸ (hst i j).1, hjs ▸ (hst i j).2.1, ?_⟩
    show E (cS i (stratum g R)) = E (cS i R)
    rw [hj, ← hjs, hcSst]
  · intro i R hR R' hR' hvR hvR'
    obtain ⟨j, hj, hjs⟩ := hcS' i R hR hvR
    obtain ⟨j', hj', hjs'⟩ := hcS' i R' hR' hvR'
    rw [E.apply_eq_iff_eq, hj, hj', ← hjs, ← hjs']
    constructor
    · intro h3
      rw [eq_of_heq (Sigma.mk.inj_iff.1 h3).2]
    · intro h3
      rw [hinj i h3]
  · intro x
    exact ⟨st (E.symm x).1 (E.symm x).2, (hst _ _).1, (hst _ _).2.1, by
      show E (cS (E.symm x).1 (st (E.symm x).1 (E.symm x).2)) = x
      rw [hcSst]; exact E.apply_symm_apply x⟩
  · intro i R hR hvR
    obtain ⟨j, hj, hjs⟩ := hcS' i R hR hvR
    have hb : E.symm (E (cS i R)) = ⟨i, j⟩ := by rw [Equiv.symm_apply_apply, hj]
    let Q6 : (Σ i, Fin (n i)) → Prop := fun b =>
      (∀ m ∈ levelMonomials (L₂ i) (stratum g R), ∀ m' ∈ levelMonomials (L₂ i) (stratum g R),
        sigmaCellClasses evm i b (m * m') = sigmaCellClasses evm i b m + sigmaCellClasses evm i b m' ∧
        (sigmaCellClasses evm i b m = sigmaCellClasses evm i b m' ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (stratum g R) (m / m'))) ∧
      (∀ φ : (Fin (sigmaHeight r b) → ℤ) →+ ℤ, ∃ m ∈ levelMonomials (L₂ i) (stratum g R), ∃ m' ∈ levelMonomials (L₂ i) (stratum g R),
        φ = sigmaCellClasses evm i b m - sigmaCellClasses evm i b m') ∧
      (∀ φ : (Fin (sigmaHeight r b) → ℤ) →+ ℤ, (∀ w ∈ Vc b.1 b.2, 0 ≤ φ w) ↔
        ∃ m ∈ levelMonomials (L₂ i) (stratum g R), sigmaCellClasses evm i b m = φ) ∧
      ℓ b.1 b.2 = sigmaCellClasses evm i b ((L₂ i).incl (L₂ i).uniformizerForm)
    have hQ : Q6 ⟨i, j⟩ := by
      show _ ∧ _ ∧ _ ∧ _
      rw [sigmaCellClasses_mk, ← hjs]
      exact hcell i j
    show Q6 (E.symm (E (cS i R)))
    rw [hb]; exact hQ
  · intro i x x' hx hx'
    have hsig : ∀ b : (Σ i, Fin (n i)), b.1 = i → ∃ j, b = ⟨i, j⟩ := by
      rintro ⟨i1, j⟩ rfl; exact ⟨j, rfl⟩
    obtain ⟨j, hjx⟩ := hsig _ hx
    obtain ⟨j', hjx'⟩ := hsig _ hx'
    have hx2 : x = E ⟨i, j⟩ := by rw [← hjx, E.apply_symm_apply]
    have hx2' : x' = E ⟨i, j'⟩ := by rw [← hjx', E.apply_symm_apply]
    show sigmaFaceLE le (E.symm x') (E.symm x) ↔ ∃ R ∈ V i, ∃ R' ∈ V i, IsVertical g R ∧ IsVertical g R' ∧
        E (cS i R) = x ∧ E (cS i R') = x' ∧ stratum g R ≤ stratum g R'
    rw [hjx, hjx', hx2, hx2', sigmaFaceLE_mk, hle i j j']
    constructor
    · intro h3
      exact ⟨st i j, (hst _ _).1, st i j', (hst _ _).1, (hst _ _).2.1, (hst _ _).2.1, by rw [hcSst], by rw [hcSst],
        by rw [(hst _ _).2.2, (hst _ _).2.2]; exact h3⟩
    · rintro ⟨R, hR, R', hR', hvR, hvR', h3, h4, h5⟩
      rw [(hcS i R hR hvR j).1 (E.injective h3), (hcS i R' hR' hvR' j').1 (E.injective h4)]
      exact h5
  · intro i R hR R' hR' hvR hvR'
    obtain ⟨j, hj, hjs⟩ := hcS' i R hR hvR
    obtain ⟨j', hj', hjs'⟩ := hcS' i R' hR' hvR'
    have hb : E.symm (E (cS i R)) = ⟨i, j⟩ := by rw [Equiv.symm_apply_apply, hj]
    have hb' : E.symm (E (cS i R')) = ⟨i, j'⟩ := by rw [Equiv.symm_apply_apply, hj']
    let Q8 : (Σ i, Fin (n i)) → (Σ i, Fin (n i)) → Prop := fun b' b =>
      sigmaFaceLE le b' b → ∀ m ∈ levelMonomials (L₂ i) (stratum g R), ∀ w : Fin (sigmaHeight r b') → ℤ,
        sigmaCellClasses evm i b m (sigmaFaceMap gm b' b w) = sigmaCellClasses evm i b' m w
    have hQ : Q8 ⟨i, j'⟩ ⟨i, j⟩ := by
      intro hl m hm w
      rw [sigmaFaceLE_mk] at hl
      rw [sigmaCellClasses_mk, sigmaCellClasses_mk, sigmaFaceMap_mk]
      exact hcomp i j j' hl m (hjs ▸ hm) w
    show Q8 (E.symm (E (cS i R'))) (E.symm (E (cS i R)))
    rw [hb, hb']; exact hQ

theorem strataComplexExists_of_pullbackMonomialsLocallyToric (hLA : ExistsCommonLevelWithLogCoord.{u}) (hDn : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (hSp : ExistsModelOfCoveredByFormCharts.{u}) (hVerticalPointsBijective : FormModelVerticalPointsBijective.{u}) (hSD : StratumDescendsOfVertical.{u})
    (hL : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), LevelPropertiesOfDiscrete g)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk) (L : DiscreteSubfield g), Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.PullbackMonomialsLocallyToric L.valuation) :
    _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.StrataComplexExists.{u} :=
  fun p _ kk _ _ _ g => strataComplexExistsAt_of_levelProperties hLA hDn hSp hVerticalPointsBijective hSD p kk g (hL p kk g) (hT p kk g)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
