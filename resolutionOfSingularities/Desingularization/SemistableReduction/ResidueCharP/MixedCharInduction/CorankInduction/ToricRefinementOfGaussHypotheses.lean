import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StableToricRefinementOfMonomialNorms
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StabilityHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding BallDynamics.ExistsStableToricRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallForm
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding BallDynamics.ExistsStableToricRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability hiding PreservesMonomialNormsOfFamilyAutomorphisms PreservesMonomialNormsOfTorusAutomorphisms StabilityHypotheses existsStableToricRefinement_of_preservesMonomialNorms
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem existsToricRefinementStable_of_gaussHypotheses (hToricRefinementEventuallyStable : ExistsToricRefinementEventuallyStable k Ω (normValuation Ω)) (hStabilityProperties : StabilityProperties k Ω) (hP1 : ExistsProductChart k Ω)
    (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hJ : FamilyAutomorphismGaussHypothesis (X := X) (Y := Y)) (hT : TorusAutomorphismGaussHypothesis (X := X) (Y := Y)) :
    BackwardStability.ExistsToricRefinementStable (X := X) (Y := Y) := by
  classical
  intro Z D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hC hA hk hGa hpr hch J hJ1 hT1 R₀ A₀ hBI hDen hA₀ hMo hC2
  have hH : StabilityHypotheses Z D J R₀ A₀ :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, hsm, hti, hB, hC, hA, hk, hGa, hpr, hch, hJ1, hT1, hBI, hDen, hA₀, hMo, hC2⟩
  obtain ⟨S, hS⟩ := exists_subalgebra_eq_localHenselization_sup_adjoin hP1 hLF _ R₀ a hGa
  let PJ : Fin n → Prop := fun t => t ∈ J ∧ ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
    (∀ f ∈ adjoinParams K a, g f = (FF t).g f) ∧ g Y.u = Y.u ∧ ∀ i, g (Z.b i) = Z.b i
  let val : (Fin (Z.m + 1) → Option (Fin N)) → Fin (Z.m + 1) → Ω := fun q i =>
    match q i with
    | none => BallDynamics.allVars Z i
    | some l => BallDynamics.allVars Z i * (1 + a l)
  let PT : (Fin (Z.m + 1) → Option (Fin N)) → Prop := fun q => ∃ g : Ω ≃ₐ[k] Ω,
    IsNormPreservingTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g ∧ ∀ i, g (BallDynamics.allVars Z i) = val q i
  let rep : {t // PJ t} ⊕ {q // PT q} → Ω ≃ₐ[k] Ω :=
    Sum.elim (fun t => Classical.choose t.2.2) (fun q => Classical.choose q.2)
  have repJ : ∀ t : {t // PJ t}, (∀ y, ‖rep (Sum.inl t) y‖ = ‖y‖) ∧
      (∀ f ∈ adjoinParams K a, rep (Sum.inl t) f = (FF t.1).g f) ∧ rep (Sum.inl t) Y.u = Y.u ∧
      ∀ i, rep (Sum.inl t) (Z.b i) = Z.b i := fun t => Classical.choose_spec t.2.2
  have repT : ∀ q : {q // PT q}, IsNormPreservingTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a (rep (Sum.inr q)) ∧
      ∀ i, rep (Sum.inr q) (BallDynamics.allVars Z i) = val q.1 i := fun q => Classical.choose_spec q.2
  have repIso : ∀ i, (∀ z, ‖rep i z‖ = ‖z‖) ∧ ∀ j, rep i (a j) = a j := by
    rintro (t | q)
    · obtain ⟨hi, hg, -, -⟩ := repJ t
      refine ⟨hi, fun j => ?_⟩
      rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinParams K a) (subset_adjoin k _ ⟨j, rfl⟩)),
        (FF t.1).map_param]
    · exact ⟨(repT q).1.1, (repT q).1.2.1⟩
  have hRepPreservesMonomialNorms : ∀ i, PreservesMonomialNorms R₀ A₀ S (rep i) ∧ PreservesMonomialNorms R₀ A₀ S (rep i).symm := by
    rintro (t | q)
    · obtain ⟨hi, hg, hu, hb⟩ := repJ t
      exact hJ Z D J R₀ A₀ hH S hS t.1 t.2.1 _ hi hg hu hb
    · exact hT Z D J R₀ A₀ hH S hS _ (repT q).1
  let e := Fintype.equivFin ({t // PJ t} ⊕ {q // PT q})
  obtain ⟨R₀', hTR, hall⟩ := hToricRefinementEventuallyStable _ R₀ A₀ N a S _ (fun j => rep (e.symm j)) hGa hDen hS
    (fun j => ⟨fun z => by
      change ‖rep (e.symm j) z‖₊ = ‖z‖₊; exact NNReal.eq ((repIso (e.symm j)).1 z), (repIso (e.symm j)).2⟩)
    (fun j h hh => by
      rcases hh with rfl | rfl
      · exact (hRepPreservesMonomialNorms (e.symm j)).1
      · exact (hRepPreservesMonomialNorms (e.symm j)).2)
  have stabRep : ∀ R₀'' : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b), (R₀'' = R₀' ∨ IsToricRefinement R₀' R₀'') →
      ∀ i, IsStable R₀'' a (rep i) := by
    intro R₀'' hR i
    have hst := hall R₀'' hR (e i)
    simp only [Equiv.symm_apply_apply] at hst
    exact (hStabilityProperties _ R₀'' N a (rep i) hGa (repIso i).1 (repIso i).2).1.mpr hst
  refine ⟨R₀', hTR, fun R₀'' hR => ⟨?_, ?_⟩⟩
  · intro t ht g hi hg hu hb
    have hPJ : PJ t := ⟨ht, g, hi, hg, hu, hb⟩
    obtain ⟨hi', hg', hu', hb'⟩ := repJ ⟨t, hPJ⟩
    exact isStable_congr R₀'' a _ g (eq_and_symm_eq_on_adjoinParams_of_parameterFamily (FF t) _ g hi' hi hg' hg Y.u Z.b hu' hu hb' hb)
      (stabRep R₀'' hR (Sum.inl ⟨t, hPJ⟩))
  · intro g hg
    have hpat : ∀ i, ∃ o : Option (Fin N), g (BallDynamics.allVars Z i) =
        (match o with
         | none => BallDynamics.allVars Z i
         | some l => BallDynamics.allVars Z i * (1 + a l)) := by
      intro i
      have hmem : BallDynamics.allVars Z i ∈ insert Y.u (Set.range Z.b) := by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Set.mem_insert _ _
        · simp only [BallDynamics.allVars, Fin.cons_succ]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩
      rcases hg.2.2.2 _ hmem with h0 | ⟨l, hl⟩
      · exact ⟨none, h0⟩
      · exact ⟨some l, hl⟩
    choose q hq using hpat
    have hPT : PT q := ⟨g, hg, hq⟩
    obtain ⟨hg', hv'⟩ := repT ⟨q, hPT⟩
    have hsame : ∀ i, rep (Sum.inr ⟨q, hPT⟩) (BallDynamics.allVars Z i) = g (BallDynamics.allVars Z i) :=
      fun i => (hv' i).trans (hq i).symm
    refine isStable_congr R₀'' a _ g (eq_and_symm_eq_on_adjoinParams_of_torusAction Y.u Z.b _ g hg' hg ?_ ?_) (stabRep R₀'' hR (Sum.inr ⟨q, hPT⟩))
    · simpa [BallDynamics.allVars] using hsame 0
    · intro j; simpa [BallDynamics.allVars] using hsame j.succ

end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
