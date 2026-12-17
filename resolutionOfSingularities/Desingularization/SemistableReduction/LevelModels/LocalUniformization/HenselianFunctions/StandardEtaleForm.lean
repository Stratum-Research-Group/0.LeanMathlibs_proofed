import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LinearLaws
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldToricCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace StandardEtaleLaw
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem normValuation_lt_one_iff {x : Ω} : normValuation Ω x < 1 ↔ ‖x‖ < 1 := by
  rw [show normValuation Ω x = ‖x‖₊ from rfl, ← NNReal.coe_lt_coe]; simp

section
variable (σ : Desingularization.SemistableReduction.LevelSubrings.FramedRing K)

theorem mem_field_of_mem_ring {x : Ω} (hx : x ∈ σ.R) : x ∈ K := by
  obtain ⟨B, hB, hS⟩ := σ.aff
  have hx' : x ∈ localizationAtCenter (normValuation Ω) B := by rw [← hS]; exact hx
  obtain ⟨g, hg, h, hh, _, rfl⟩ := hx'
  have hBK : ∀ y ∈ B, y ∈ K := fun y hy => (hB.2.2 y).2 ⟨y, hy, 1, one_mem _, by simp⟩
  exact div_mem (hBK g hg) (hBK h hh)

def allCoords : (Fin σ.r ⊕ Fin σ.c) ⊕ Fin σ.s → Ω := Sum.elim (Sum.elim σ.x σ.y) σ.W

theorem allCoords_eq (j : (Fin σ.r ⊕ Fin σ.c) ⊕ Fin σ.s) : allCoords σ j = σ.coord (Equiv.sumAssoc _ _ _ j) := by
  rcases j with (a | b) | c <;> rfl

theorem allCoords_mem_ring (j : (Fin σ.r ⊕ Fin σ.c) ⊕ Fin σ.s) : allCoords σ j ∈ σ.R := by
  rcases j with (a | b) | c
  · exact (σ.x_mem a).1
  · exact (σ.y_mem b).1
  · exact σ.W_mem c

theorem axisScale_mem_ring (i : σ.Index) : σ.axisScale i ∈ σ.R := by
  rcases i with a | b
  · exact (σ.x_mem a).1
  · exact one_mem _

theorem exists_standard_etale_form [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hk : IsLargeExtension k Ω) :
    ∃ (θ : Ω) (G : Polynomial (MvPolynomial (Option ((Fin σ.r ⊕ Fin σ.c) ⊕ Fin σ.s)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))), G.Monic ∧
      (G.map (MvPolynomial.aeval fun o => o.elim σ.x0 (allCoords σ)).toRingHom).eval θ = 0 ∧
      ‖(Polynomial.derivative (G.map (MvPolynomial.aeval fun o => o.elim σ.x0 (allCoords σ)).toRingHom)).eval θ‖ = 1 ∧
      σ.R = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert θ (insert σ.x0 (Set.range (allCoords σ))))) := by
  obtain ⟨B, hB, hS⟩ := σ.aff
  have hRB : σ.R = localizationAtCenterSubalgebra (normValuation Ω) B := SetLike.coe_injective hS
  let z : Option (Fin σ.r ⊕ Fin σ.c) → Ω := fun o => o.elim σ.x0 (Sum.elim σ.x σ.y)
  have hz : ∀ i, z i ∈ localizationAtCenterSubalgebra (normValuation Ω) B ∧ normValuation Ω (z i) < 1 := by
    rw [← hRB]
    rintro (_ | a | b)
    · exact σ.x0_mem
    · exact σ.x_mem a
    · exact σ.y_mem b
  have hW : ∀ l, σ.W l ∈ localizationAtCenterSubalgebra (normValuation Ω) B := by rw [← hRB]; exact σ.W_mem
  have hmax : ∀ f ∈ localizationAtCenterSubalgebra (normValuation Ω) B, normValuation Ω f < 1 → MemIdealSpanSupMaximalIdealOfBase (localizationAtCenterSubalgebra (normValuation Ω) B) z f := by
    rw [← hRB]
    intro f hf h
    obtain ⟨ϖ, a₀, a', a, b, hϖ, ha₀, ha', ha, hb, rfl⟩ := σ.max_eq f hf h
    refine ⟨ϖ, a₀, fun o => o.elim a' (Sum.elim a b), hϖ, ha₀, ?_, ?_⟩
    · rintro (_ | i | j)
      · exact ha'
      · exact ha i
      · exact hb j
    · simp only [Fintype.sum_option, Fintype.sum_sum_type, Option.elim, Sum.elim_inl, Sum.elim_inr, z]
      ring
  have hsep : ResidueSeparableOver (normValuation Ω) (localizationAtCenterSubalgebra (normValuation Ω) B) σ.W := by rw [← hRB]; exact σ.res_sep
  obtain ⟨θ, G, hmon, hroot, hder, hctr⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.existsMonogenicPresentation hk.ground B hB.1 hB.2.1 (Option (Fin σ.r ⊕ Fin σ.c))
    z σ.s σ.W hz hW σ.resIndep hmax hsep
  let ρ : Option (Fin σ.r ⊕ Fin σ.c) ⊕ Fin σ.s → Option ((Fin σ.r ⊕ Fin σ.c) ⊕ Fin σ.s) :=
    Sum.elim (fun o => o.map Sum.inl) (fun l => some (Sum.inr l))
  have hρ : (fun o : Option ((Fin σ.r ⊕ Fin σ.c) ⊕ Fin σ.s) => o.elim σ.x0 (allCoords σ)) ∘ ρ = Sum.elim z σ.W := by
    funext j; rcases j with (_ | a) | l <;> rfl
  have hmap : ∀ P : Polynomial (MvPolynomial (Option (Fin σ.r ⊕ Fin σ.c) ⊕ Fin σ.s) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))),
      (P.map (MvPolynomial.rename ρ).toRingHom).map
          (MvPolynomial.aeval fun o : Option ((Fin σ.r ⊕ Fin σ.c) ⊕ Fin σ.s) => o.elim σ.x0 (allCoords σ)).toRingHom =
        P.map (MvPolynomial.aeval (Sum.elim z σ.W)).toRingHom := by
    intro P; rw [Polynomial.map_map]; congr 1
    refine RingHom.ext fun q => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_rename]
    rw [hρ]
  have hset : Set.range (Sum.elim z σ.W) = insert σ.x0 (Set.range (allCoords σ)) := by
    ext y; constructor
    · rintro ⟨(_ | a) | l, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨Sum.inl a, rfl⟩
      · exact Set.mem_insert_of_mem _ ⟨Sum.inr l, rfl⟩
    · rintro (rfl | ⟨a | l, rfl⟩)
      · exact ⟨Sum.inl none, rfl⟩
      · exact ⟨Sum.inl (some a), rfl⟩
      · exact ⟨Sum.inr l, rfl⟩
  refine ⟨θ, G.map (MvPolynomial.rename ρ).toRingHom, hmon.map _, by rw [hmap]; exact hroot, ?_, ?_⟩
  · rw [hmap]; exact normValuation_eq_one_iff.1 hder
  · rw [hRB, hctr, hset]

end

section
variable {J : Type} [Fintype J] (u : J → Ω)

noncomputable def coordsFin : Fin (Fintype.card J) → Ω := u ∘ (Fintype.equivFin J).symm

theorem range_coordsFin : Set.range (coordsFin u) = Set.range u :=
  (Fintype.equivFin J).symm.surjective.range_comp u

end

end StandardEtaleLaw
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
