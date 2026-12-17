import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StratumDescentLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelStratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.CellChart
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.StratumDescentOfPrimeSpan
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.ConcaveFunctionIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.StratumDescent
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
open Desingularization.SemistableReduction.LevelSubrings Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_range_inclusion_of_le {L L' : FunctionFieldForm g K} (hLL' : L ≤ L') {z : K} (hz : z ∈ Set.range L.incl) :
    z ∈ Set.range L'.incl := by
  obtain ⟨w, rfl⟩ := hz
  have h1 : L.incl w ∈ L.incl.fieldRange := RingHom.mem_fieldRange.2 ⟨w, rfl⟩
  obtain ⟨w', hw'⟩ := RingHom.mem_fieldRange.1 (hLL'.2 h1)
  exact ⟨w', hw'⟩

theorem nonUnitMonomialMemSpan_of_isPoint (hDir : FieldFormsDirected.{u}) (hL0 : HasFormMonotone.{u}) (hCD : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p]
    (h : LevelPropertiesOfDiscrete g) (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K) (hF : IsFunctionField g K) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R) (hGL : HasLogCoordOfLevel L R)
    (hpt : ∀ L' : FunctionFieldForm g K, L ≤ L' → IsPoint (L'.restrictSubalgebra R)) : NonUnitMonomialMemSpan L R := by
  classical
  obtain ⟨C, he, hy, hW, ht⟩ := hGL
  obtain ⟨τ, hτ⟩ := exists_valuation_vertex_eq_uniformizer_zpow L.toDiscreteSubfieldOver C.t ht
  intro x hxM hxU
  show (x : K) ∈ stratumDescentSubmodule L R
  obtain ⟨L', hLL', y, hyx⟩ := (hDir kk g K).2.1 L x
  have hP' : IsPointDefinedOverForm L' R := (hL0 kk g K L L' hLL').2.1 R hV hP
  have he' : ∀ i, (C.e i : K) ∈ Set.range L'.incl := fun i => mem_range_inclusion_of_le hLL' (he i)
  have hy' : ∀ i, C.y i ∈ Set.range L'.incl := fun i => mem_range_inclusion_of_le hLL' (hy i)
  have hW' : ∀ i, C.W i ∈ Set.range L'.incl := fun i => mem_range_inclusion_of_le hLL' (hW i)
  have ht' : ∀ s i, (C.t s i : g.Eb) ∈ L'.E := fun s i => hLL'.1 (ht s i)
  obtain ⟨τ', hτ'⟩ := exists_valuation_vertex_eq_uniformizer_zpow L'.toDiscreteSubfieldOver C.t ht'
  choose ys hys using hy'
  choose Ws hWs using hW'
  obtain ⟨C', hC'⟩ := hCD p kk g K L' R hF hV hP' C he' (fun i => ⟨ys i, hys i⟩) (fun i => ⟨Ws i, hWs i⟩) ht'
  have hyM : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L'.uniformizerIdeal (L'.restrictSubalgebra R) := (inclusion_mem_monomials_iff L' R y).1 (by rw [hyx]; exact hxM)
  obtain ⟨a, haQ, hU⟩ := exists_isUnitIn_div_levelTerm_of_mem_monomials L' C he' ht' hτ' ys hys Ws hWs C' hC'
    (ValuedFieldAxioms.monomialEqUnitMulTerm L'.valuation (h.valuedFieldFoundations L'.toDiscreteSubfieldOver) (h.inf L'.toDiscreteSubfieldOver)) (hpt L' hLL') y hyM
  have hU' := isUnitIn_inclusion_of_isUnitIn_restrict L' R hU
  set u : K := L'.incl (y / levelTermOfMemRange L' C.e he' a) with hu
  have hmono : L'.incl (levelTermOfMemRange L' C.e he' a) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (L'.ϖ ^ a (Fin.last C.r), fun i => a (Fin.castSucc i)) :=
    inclusion_prod_coordsOfMemRange_zpow_eq_monomialTerm L' C.e he' a
  have hq : ((L'.ϖ ^ a (Fin.last C.r), fun i => a (Fin.castSucc i)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE C.t) :=
    (uniformizer_pow_mem_polytopeMonoid_iff_mem_levelMonoid L'.toDiscreteSubfieldOver C.t τ' hτ' a).2 haQ
  have hc0 : L'.ϖ ^ a (Fin.last C.r) ≠ 0 := zpow_ne_zero _ L'.ne
  have s0 : Fin C.m := ⟨0, Nat.pos_of_ne_zero (numVertices_ne_zero_of_isVertical R C hV)⟩
  obtain ⟨n, hn1, hbQ⟩ := exists_uniformizer_zpow_factor_of_mem_polytopeMonoid L.toDiscreteSubfieldOver C.t τ hτ s0 _ hc0 _ hq
  set b : Fin (C.r + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) (fun i => a (Fin.castSucc i)) n with hb
  set d : g.Eb := L'.ϖ ^ a (Fin.last C.r) / L.ϖ ^ n with hd
  have hlev : L.incl ((∏ i, levelCoordsOfMemRange L C.e he i ^ b i : L.FormFieldˣ) : L.FormField) =
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (L.ϖ ^ n, fun i => a (Fin.castSucc i)) := by
    rw [inclusion_prod_coordsOfMemRange_zpow_eq_monomialTerm L C.e he b]; simp only [hb, Fin.snoc_last, Fin.snoc_castSucc]
  have hm0 : levelTermOfMemRange L' C.e he' a ≠ 0 := Units.ne_zero _
  have hx : (x : K) = u * (algebraMap g.Eb K d * L.incl ((∏ i, levelCoordsOfMemRange L C.e he i ^ b i : L.FormFieldˣ) : L.FormField)) := by
    rw [hlev, hu, map_div₀, hmono, ← hyx]
    simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm, hd, map_div₀, map_zpow₀]
    have hϖ : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
    have hϖ' : algebraMap g.Eb K L'.ϖ ≠ 0 := (map_ne_zero _).2 L'.ne
    have hE : ((∏ i, C.e i ^ a (Fin.castSucc i) : Kˣ) : K) ≠ 0 := Units.ne_zero _
    field_simp
  have hbR := prod_coordsOfMemRange_zpow_mem_restrictSubalgebra L R hV C he τ hτ b hbQ
  have hlR : L.incl ((∏ i, levelCoordsOfMemRange L C.e he i ^ b i : L.FormFieldˣ) : L.FormField) ∈ R := hbR
  rcases lt_or_eq_of_le hn1 with hd1 | hd1
  · rw [hx, mul_left_comm, mul_comm]
    exact mul_mem_stratumDescentSubmodule L (R.mul_mem hU'.1 hlR) (algebraMap_mem_stratumDescentSubmodule_of_valuation_lt_one L hd1)
  · by_cases hb0 : b = 0
    · exfalso
      have h1 : L.incl ((∏ i, levelCoordsOfMemRange L C.e he i ^ b i : L.FormFieldˣ) : L.FormField) = 1 := by
        rw [hb0]; simp
      have hd0 : d ≠ 0 := by intro h0; rw [h0, map_zero] at hd1; exact zero_ne_one hd1
      have hdi : g.vE d⁻¹ ≤ 1 := by rw [map_inv₀, hd1, inv_one]
      refine hxU ⟨x.2, ?_, ?_⟩
      · rw [hx, h1, mul_one]; exact mul_ne_zero hU'.2.1 ((map_ne_zero _).2 hd0)
      · rw [hx, h1, mul_one, mul_inv]
        exact R.mul_mem hU'.2.2 (by rw [← map_inv₀]; exact algebraMap_mem_subalgebra_of_valuation_le_one g R _ hdi)
    · have hgen : (⟨_, hbR⟩ : L.restrictSubalgebra R) ∈ levelStratumIdeal L R :=
        Ideal.subset_span ⟨(inclusion_mem_monomials_iff L R _).1 (inclusion_prod_coordsOfMemRange_zpow_mem_formMonomials L R hV C he τ hτ b hbQ).1,
          (prod_coordsOfMemRange_zpow_mem_nonunitsIn_of_ne_zero L R hV C he τ hτ b hbQ hb0).2⟩
      rw [hx, ← mul_assoc]
      exact mul_mem_stratumDescentSubmodule L (R.mul_mem hU'.1 (algebraMap_mem_subalgebra_of_valuation_le_one g R _ hn1)) (inclusion_mem_stratumDescentSubmodule L hgen)

end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
