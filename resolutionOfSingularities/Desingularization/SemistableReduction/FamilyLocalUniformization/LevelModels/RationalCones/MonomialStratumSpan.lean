import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.StratumDescentOfPrime
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_range_embedding_mono {L L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} (hLL' : L ≤ L') {z : K} (hz : z ∈ Set.range L.incl) :
    z ∈ Set.range L'.incl := by
  obtain ⟨w, rfl⟩ := hz
  have h1 : L.incl w ∈ L.incl.fieldRange := RingHom.mem_fieldRange.2 ⟨w, rfl⟩
  obtain ⟨w', hw'⟩ := RingHom.mem_fieldRange.1 (hLL'.2 h1)
  exact ⟨w', hw'⟩

theorem monomialMemStratumSpan_of_isPoint (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K) (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) (hGL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R)
    (hpt : ∀ L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L ≤ L' → Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L'.comapSubalgebra R)) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialMemStratumSpan L R := by
  classical
  obtain ⟨C, he, hy, hW, ht⟩ := hGL
  obtain ⟨τ, hτ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_eq_uniformizer_zpow L.toDiscretelyValuedSubfield C.t ht
  intro x hxM hxU
  show (x : K) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R
  obtain ⟨L', hLL', y, hyx⟩ := (Desingularization.SemistableReduction.LevelSubrings.formsDirected kk g K).2.1 L x
  have hP' : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L' R := (Desingularization.SemistableReduction.LevelSubrings.definedOver_mono kk g K L L' hLL').2.1 R hV hP
  have he' : ∀ i, (C.e i : K) ∈ Set.range L'.incl := fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_mono hLL' (he i)
  have hy' : ∀ i, C.y i ∈ Set.range L'.incl := fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_mono hLL' (hy i)
  have hW' : ∀ i, C.W i ∈ Set.range L'.incl := fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_mono hLL' (hW i)
  have ht' : ∀ s i, (C.t s i : g.Eb) ∈ L'.E := fun s i => hLL'.1 (ht s i)
  obtain ⟨τ', hτ'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_eq_uniformizer_zpow L'.toDiscretelyValuedSubfield C.t ht'
  choose ys hys using hy'
  choose Ws hWs using hW'
  let C' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLogCoord p L' R hF hV hP' C he' ys hys Ws hWs τ' hτ'
  have hyM : y ∈ Desingularization.LogRegularModels.monomials L'.uniformizerIdeal (L'.comapSubalgebra R) := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_monomials_iff L' R y).1 (by rw [hyx]; exact hxM)
  obtain ⟨a, haQ, hU⟩ := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.monomialDivisorUnitTimesMonomial kk p L'.formField L'.uniformizerIdeal (L'.comapSubalgebra R) (hpt L' hLL') C' y hyM
  have hU' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_embedding_of_isUnitIn_comapSubalgebra L' R hU
  set u : K := L'.incl (y / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a) with hu
  have hmono : L'.incl (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (L'.ϖ ^ a (Fin.last C.r), fun i => a (Fin.castSucc i)) :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_levelCoordinates_zpow L' C.e he' a
  have hq : ((L'.ϖ ^ a (Fin.last C.r), fun i => a (Fin.castSucc i)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE C.t) :=
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_polytopeMonoid_iff_mem_levelMonoid L'.toDiscretelyValuedSubfield C.t τ' hτ' a).2 haQ
  have hc0 : L'.ϖ ^ a (Fin.last C.r) ≠ 0 := zpow_ne_zero _ L'.ne
  have s0 : Fin C.m := ⟨0, Nat.pos_of_ne_zero (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.numVertices_ne_zero_of_isVertical R C hV)⟩
  obtain ⟨n, hn1, hbQ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_le_one_snoc_mem_levelMonoid L.toDiscretelyValuedSubfield C.t τ hτ s0 _ hc0 _ hq
  set b : Fin (C.r + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) (fun i => a (Fin.castSucc i)) n with hb
  set d : g.Eb := L'.ϖ ^ a (Fin.last C.r) / L.ϖ ^ n with hd
  have hlev : L.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ b i : L.formFieldˣ) : L.formField) =
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (L.ϖ ^ n, fun i => a (Fin.castSucc i)) := by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_levelCoordinates_zpow L C.e he b]; simp only [hb, Fin.snoc_last, Fin.snoc_castSucc]
  have hm0 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a ≠ 0 := Units.ne_zero _
  have hx : (x : K) = u * (algebraMap g.Eb K d * L.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ b i : L.formFieldˣ) : L.formField)) := by
    rw [hlev, hu, map_div₀, hmono, ← hyx]
    simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm, hd, map_div₀, map_zpow₀]
    have hϖ : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
    have hϖ' : algebraMap g.Eb K L'.ϖ ≠ 0 := (map_ne_zero _).2 L'.ne
    have hE : ((∏ i, C.e i ^ a (Fin.castSucc i) : Kˣ) : K) ≠ 0 := Units.ne_zero _
    field_simp
  have hbR := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_prod_zpow_mem_comapSubalgebra L R hV C he τ hτ b hbQ
  have hlR : L.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ b i : L.formFieldˣ) : L.formField) ∈ R := hbR
  rcases lt_or_eq_of_le hn1 with hd1 | hd1
  · rw [hx, mul_left_comm, mul_comm]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_stratumSpan L (R.mul_mem hU'.1 hlR) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_stratumSpan_of_valuation_lt_one L hd1)
  · by_cases hb0 : b = 0
    · exfalso
      have h1 : L.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ b i : L.formFieldˣ) : L.formField) = 1 := by
        rw [hb0]; simp
      have hd0 : d ≠ 0 := by intro h0; rw [h0, map_zero] at hd1; exact zero_ne_one hd1
      have hdi : g.vE d⁻¹ ≤ 1 := by rw [map_inv₀, hd1, inv_one]
      refine hxU ⟨x.2, ?_, ?_⟩
      · rw [hx, h1, mul_one]; exact mul_ne_zero hU'.2.1 ((map_ne_zero _).2 hd0)
      · rw [hx, h1, mul_one, mul_inv]
        exact R.mul_mem hU'.2.2 (by rw [← map_inv₀]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R _ hdi)
    · have hgen : (⟨_, hbR⟩ : L.comapSubalgebra R) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R :=
        Ideal.subset_span ⟨(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_monomials_iff L R _).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_zpow_mem_monomials L R hV C he τ hτ b hbQ).1,
          (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_levelCoordinates_zpow_mem_nonUnits L R hV C he τ hτ b hbQ hb0).2⟩
      rw [hx, ← mul_assoc]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_stratumSpan L (R.mul_mem hU'.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R _ hn1)) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_stratumSpan_of_mem_levelStratumIdeal L hgen)

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
