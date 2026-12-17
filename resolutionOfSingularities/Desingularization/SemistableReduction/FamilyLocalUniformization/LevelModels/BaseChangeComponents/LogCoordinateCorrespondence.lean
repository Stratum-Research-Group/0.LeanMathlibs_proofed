import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.PrimitivePolynomialUnits
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem logCoordinateCorrespondence : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalLogCoordinatesTransfer.{u} := by
  intro k _ g K _ _ R R' h hgood
  obtain ⟨C⟩ := hgood
  have hQ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.forall_mem_monoid_eq_zero_of_unit_ideal C
  have hr := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.latticeRank_eq_zero_of_self C
  have hempty1 : {f : K | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} = ∅ :=
    Set.eq_empty_of_forall_notMem (by rintro f ⟨a, ha, h0, -⟩; exact h0 (hQ a ha))
  refine ⟨{ r := 0, c := C.c, d := C.d, m := 0, e := Fin.elim0, t := Fin.elim0, y := C.y, W := C.W,
            hor := fun _ => ⟨rfl, fun a => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.mem_iff_of_coe_eq h _).2 (R'.algebraMap_mem a)⟩,
            sharp := fun q _ _ _ => Subsingleton.elim _ _,
            maxl := ?_, res := ⟨?_, ?_⟩, sep := ?_, dim := ?_, bdry := ⟨g.π, g.π_ne, g.π_lt, ?_⟩ }⟩
  · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.nonunitsIn_eq_nonUnits_of_coe_eq h, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.span_eq_spanIn_of_coe_eq h, C.maxl, hempty1]
    refine congrArg (fun S => Desingularization.LogRegularModels.spanIn R' (S ∪ Set.range C.y)) ?_
    exact (Set.eq_empty_of_forall_notMem (by rintro f ⟨q, -, -, hn, -⟩; exact hn (fun s => s.elim0))).symm
  · intro p hp
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.isUnitIn_iff_of_coe_eq h _).2 (C.res.1 p (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.ne_zero_of_isPrimitive hp))
  · intro f hf
    obtain ⟨q, hq, hN⟩ := C.res.2 f ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.mem_iff_of_coe_eq h f).1 hf)
    obtain ⟨c, hc, hP⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.exists_ne_zero_isPrimitive_C_mul (vk := g.vE) q hq
    refine ⟨_, hP, ?_⟩
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.nonunitsIn_eq_nonUnits_of_coe_eq h, map_mul, MvPolynomial.aeval_C]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.mul_mem_nonUnits hN (R'.algebraMap_mem c)
  · intro f hf
    obtain ⟨q, hN, hU⟩ := C.sep f ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.mem_iff_of_coe_eq h f).1 hf)
    have hq : q ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at hU
      exact hU.2.1 rfl
    obtain ⟨c, hc, hP⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.exists_ne_zero_isPrimitive_C_mul (vk := g.vE) q hq
    refine ⟨_, hP.1, ?_, ?_⟩
    · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.nonunitsIn_eq_nonUnits_of_coe_eq h, map_mul, MvPolynomial.aeval_C]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.mul_mem_nonUnits hN (R'.algebraMap_mem c)
    · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.isUnitIn_iff_of_coe_eq h, MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.aeval_C]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.isUnitIn_algebraMap_mul hU hc
  · rw [C.dim, hr]
  · show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R _) = _
    simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, Submodule.span_eq]

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
