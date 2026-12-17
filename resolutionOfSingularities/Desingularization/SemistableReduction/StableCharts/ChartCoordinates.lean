import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.AffineCompositionLaw
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace CompositionLaw
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LawPowerSeries
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem normValuation_lt_one_iff {x : Ω} : normValuation Ω x < 1 ↔ ‖x‖ < 1 := by
  rw [show normValuation Ω x = ‖x‖₊ from rfl, ← NNReal.coe_lt_coe]; simp

section
variable (σ : Desingularization.SemistableReduction.CubeTranslations.RegularLocalChart K)

theorem mem_of_mem_localRing {x : Ω} (hx : x ∈ σ.R) : x ∈ K := by
  obtain ⟨B, hB, hS⟩ := σ.aff
  have hx' : x ∈ localizationSetAtCenter (normValuation Ω) B := by rw [← hS]; exact hx
  obtain ⟨g, hg, h, hh, _, rfl⟩ := hx'
  have hBK : ∀ y ∈ B, y ∈ K := fun y hy => (hB.2.2 y).2 ⟨y, hy, 1, one_mem _, by simp⟩
  exact div_mem (hBK g hg) (hBK h hh)

def chartCoordinates : (Fin σ.r ⊕ Fin σ.c) ⊕ Fin σ.s → Ω := Sum.elim (Sum.elim σ.x σ.y) σ.W

theorem chartCoordinates_eq_coordinates (j : (Fin σ.r ⊕ Fin σ.c) ⊕ Fin σ.s) : chartCoordinates σ j = σ.coordinates (Equiv.sumAssoc _ _ _ j) := by
  rcases j with (a | b) | c <;> rfl

theorem chartCoordinates_mem_localRing (j : (Fin σ.r ⊕ Fin σ.c) ⊕ Fin σ.s) : chartCoordinates σ j ∈ σ.R := by
  rcases j with (a | b) | c
  · exact (σ.x_mem a).1
  · exact (σ.y_mem b).1
  · exact σ.W_mem c

theorem logParametersOrOne_mem_localRing (i : σ.CoordinateIndex) : σ.logParametersOrOne i ∈ σ.R := by
  rcases i with a | b
  · exact (σ.x_mem a).1
  · exact one_mem _

theorem exists_monic_root_localRing_eq_centerSubalgebra [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hk : LargeField k Ω) :
    ∃ (θ : Ω) (G : Polynomial (MvPolynomial ((Fin σ.r ⊕ Fin σ.c) ⊕ Fin σ.s) k)), G.Monic ∧
      (G.map (MvPolynomial.aeval (chartCoordinates σ)).toRingHom).eval θ = 0 ∧
      ‖(Polynomial.derivative (G.map (MvPolynomial.aeval (chartCoordinates σ)).toRingHom)).eval θ‖ = 1 ∧
      σ.R = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k (insert θ (Set.range (chartCoordinates σ)))) := by
  obtain ⟨B, hB, hS⟩ := σ.aff
  have hRB : σ.R = localizationAtCenterSubalgebra (normValuation Ω) B := SetLike.coe_injective hS
  have htriv : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := fun c hc => normValuation_eq_one_iff.2 (hk.triv c hc)
  have hz : ∀ i, Sum.elim σ.x σ.y i ∈ localizationAtCenterSubalgebra (normValuation Ω) B ∧ normValuation Ω (Sum.elim σ.x σ.y i) < 1 := by
    rw [← hRB]
    rintro (a | b)
    · exact ⟨(σ.x_mem a).1, normValuation_lt_one_iff.2 (σ.x_mem a).2.2⟩
    · exact ⟨(σ.y_mem b).1, normValuation_lt_one_iff.2 (σ.y_mem b).2⟩
  have hW : ∀ l, σ.W l ∈ localizationAtCenterSubalgebra (normValuation Ω) B := by rw [← hRB]; exact σ.W_mem
  have hmax : ∀ f ∈ localizationAtCenterSubalgebra (normValuation Ω) B, normValuation Ω f < 1 → MemIdealSpan (localizationAtCenterSubalgebra (normValuation Ω) B) (Sum.elim σ.x σ.y) f := by
    rw [← hRB]; exact fun f hf h => σ.max_eq f hf (normValuation_lt_one_iff.1 h)
  have hsep : ResidueSeparableOver (normValuation Ω) (localizationAtCenterSubalgebra (normValuation Ω) B) σ.W := by rw [← hRB]; exact σ.res_sep
  obtain ⟨θ, G, hmon, hroot, hder, hctr⟩ := Desingularization.SemistableReduction.Charts.TrivialOnBase.existsMonogenicPresentation_of_isTrivialOnBase htriv B hB.1 hB.2.1
    (Fin σ.r ⊕ Fin σ.c) (Sum.elim σ.x σ.y) σ.s σ.W hz hW σ.resIndep hmax hsep
  exact ⟨θ, G, hmon, hroot, normValuation_eq_one_iff.1 hder, hRB.trans hctr⟩

end

section
variable {J : Type} [Fintype J] (u : J → Ω)

noncomputable def coordinatesRenumbered : Fin (Fintype.card J) → Ω := u ∘ (Fintype.equivFin J).symm

theorem range_coordinatesRenumbered : Set.range (coordinatesRenumbered u) = Set.range u :=
  (Fintype.equivFin J).symm.surjective.range_comp u

noncomputable def polynomialRenameFin (G : Polynomial (MvPolynomial J k)) :
    Polynomial (MvPolynomial (Fin (Fintype.card J)) k) :=
  G.map (MvPolynomial.rename (Fintype.equivFin J)).toRingHom

theorem map_polynomialRenameFin_aeval (G : Polynomial (MvPolynomial J k)) :
    (polynomialRenameFin G).map (MvPolynomial.aeval (coordinatesRenumbered u)).toRingHom = G.map (MvPolynomial.aeval u).toRingHom := by
  rw [polynomialRenameFin, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun p => ?_
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_rename]
  have h : coordinatesRenumbered u ∘ (Fintype.equivFin J) = u := by funext j; simp [coordinatesRenumbered]
  rw [h]

end

end CompositionLaw
end Desingularization.SemistableReduction.FormalFlows
