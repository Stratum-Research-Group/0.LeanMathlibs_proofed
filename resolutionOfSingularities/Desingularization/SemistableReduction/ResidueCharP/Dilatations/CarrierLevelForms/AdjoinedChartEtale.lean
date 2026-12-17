import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PolytopeAlgebra
open scoped NNReal BigOperators TensorProduct
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

theorem exists_tensorProduct_algHom_tmul_eq {P0 ChartRing P1 A2 : Type u} [CommRing P0] [CommRing ChartRing] [CommRing P1] [CommRing A2] [Algebra P0 ChartRing] [Algebra P0 P1]
    [Algebra P1 A2] (j : ChartRing →+* A2) (hj : ∀ z : P0, j (algebraMap P0 ChartRing z) = algebraMap P1 A2 (algebraMap P0 P1 z)) :
    ∃ χ : P1 ⊗[P0] ChartRing →ₐ[P1] A2, ∀ p a, χ (p ⊗ₜ a) = algebraMap P1 A2 p * j a := by
  letI : Algebra P0 A2 := ((algebraMap P1 A2).comp (algebraMap P0 P1)).toAlgebra
  haveI : IsScalarTower P0 P1 A2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let gj : ChartRing →ₐ[P0] A2 := { j with commutes' := fun z => hj z }
  exact ⟨Algebra.TensorProduct.lift (Algebra.ofId P1 A2) gj (fun _ _ => Commute.all _ _), fun p a => by
    rw [Algebra.TensorProduct.lift_tmul]; rfl⟩

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

set_option maxHeartbeats 1600000 in
theorem adjoinTermsChart_isEtaleInclusion_and_integrallyClosed (L : FunctionFieldFormOver g B K) {A' : Subalgebra L.valuation.integer L.FormField} {r s m : ℕ} {t : Fin m → Fin r → g.Ebˣ} {e : Fin r → L.FormFieldˣ}
    {z : Fin s → L.FormField} (h : IsLogChartWith L A' t e z) (hPA : logChartAlgebra L t e z ≤ A') :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion (monoidPolynomialAlgebra L t e z) (adjoinTermsChart L A' t e) (polytopeAlgebra_le_adjoinMonomials L t e z hPA) ∧
      ∀ x : K, IsIntegral (adjoinTermsChart L A' t e) x → x ∈ adjoinTermsChart L A' t e := by
  obtain ⟨hCh, hm, ⟨_, hE⟩, hLI⟩ := h
  haveI := g.ground.1
  have hfrac := exists_eq_div_of_inclusion_mem L hCh.2.1 (adjoinTermsChart L A' t e) (fun w hw => Algebra.subset_adjoin (Or.inl ⟨w, hw, rfl⟩))
  set P0 := logChartAlgebra L t e z with hP0
  set P' := monoidPolynomialAlgebra L t e z with hP'
  set A'' := adjoinTermsChart L A' t e with hA''
  letI i1 : Algebra P0 A' := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  letI i2 : Algebra P0 P' := ((L.restrictSubalgebraHom P').comp (Subalgebra.inclusion (monoidTermAlgebra_le_restrictSubalgebra_polytopeAlgebra L t e z)).toRingHom).toAlgebra
  letI i3 : Algebra P' A'' := (Subalgebra.inclusion (polytopeAlgebra_le_adjoinMonomials L t e z hPA)).toRingHom.toAlgebra
  haveI hE' : Algebra.Etale P0 A' := hE
  let j : A' →+* A'' :=
    { toFun := fun w => ⟨L.incl w, Algebra.subset_adjoin (Or.inl ⟨w, w.2, rfl⟩)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp) }
  obtain ⟨χ, hχ⟩ := exists_tensorProduct_algHom_tmul_eq (P0 := P0) (ChartRing := A') (P1 := P') (A2 := A'') j (fun z => Subtype.ext rfl)
  have hs' : ∀ z ∈ A'', ∃ b, (χ b : K) = z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨w, hw, rfl⟩ | ⟨q, hq, rfl⟩
      · exact ⟨1 ⊗ₜ ⟨w, hw⟩, by rw [hχ, map_one, one_mul]; rfl⟩
      · exact ⟨(⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))⟩ : P') ⊗ₜ 1, by rw [hχ, map_one, mul_one]; rfl⟩
    | algebraMap r => exact ⟨algebraMap g.vE.integer P' r ⊗ₜ 1, by rw [hχ, map_one, mul_one]; rfl⟩
    | add z w _ _ hz hw =>
      obtain ⟨b1, rfl⟩ := hz
      obtain ⟨b2, rfl⟩ := hw
      exact ⟨b1 + b2, by rw [map_add]; rfl⟩
    | mul z w _ _ hz hw =>
      obtain ⟨b1, rfl⟩ := hz
      obtain ⟨b2, rfl⟩ := hw
      exact ⟨b1 * b2, by rw [map_mul]; rfl⟩
  have hs : Function.Surjective χ := fun z => by
    obtain ⟨b, hb⟩ := hs' z z.2
    exact ⟨b, Subtype.ext hb⟩
  haveI hIC : IsIntegrallyClosed P' :=
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebraIsIntegrallyClosed_of_perfectBaseField g.Eb (vk := g.vE) K _ _ _ _ _ _ _ (isPolytopeMonoid_polytopeMonoid t hm) (logMonomialsLinearIndependent_inclusion L e z _ hLI _)
  haveI hFT : Algebra.FiniteType g.vE.integer P' := (Subalgebra.fg_iff_finiteType _).1 (polytopeAlgebra_fg L t hm e z)
  haveI hEB : Algebra.Etale P' (P' ⊗[P0] A') := inferInstance
  haveI hU : Algebra.FormallyUnramified P' A'' := Algebra.FormallyUnramified.of_surjective χ hs
  haveI hF2 : Algebra.FiniteType P' A'' := Algebra.FiniteType.of_surjective χ hs
  have hinj : Function.Injective (algebraMap P' A'') := fun z w hzw =>
    Subtype.ext (congrArg (fun t : A'' => (t : K)) hzw)
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.etaleOfFormallyUnramifiedInjective g.vE P' A'' hinj hU, ?_⟩
  intro z hz
  let vK : A'' →ₐ[P'] K := { toRingHom := A''.val.toRingHom, commutes' := fun _ => rfl }
  let χK : P' ⊗[P0] A' →ₐ[P'] K := vK.comp χ
  have hχK : ∀ b, χK b = (χ b : K) := fun _ => rfl
  have hrange : ∀ t : K, t ∈ χK.range ↔ t ∈ A'' := fun t =>
    ⟨by rintro ⟨b, rfl⟩; exact (χ b).2, fun ht => by obtain ⟨b, hb⟩ := hs' t ht; exact ⟨b, hb⟩⟩
  let ψ : A'' →+* χK.range :=
    { toFun := fun t => ⟨t, (hrange _).2 t.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hz' : IsIntegral χK.range z := by
    obtain ⟨p, hm, hp⟩ := hz
    refine ⟨p.map ψ, hm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hp
  refine (hrange z).1 (Desingularization.SemistableReduction.LevelSubrings.mem_algHom_range_of_isIntegral_of_etale χK (fun z w hzw => Subtype.ext hzw) ?_ z hz')
  intro t
  obtain ⟨u, hu, w, hw, hw0, rfl⟩ := hfrac t
  obtain ⟨b1, hb1⟩ := hs' u hu
  obtain ⟨b2, hb2⟩ := hs' w hw
  exact ⟨b1, b2, by rw [hχK, hb2]; exact hw0, by rw [hχK, hχK, hb1, hb2]⟩
end

theorem adjoinedChartIsEtaleLogChart {kk : Type u} [Field kk] (g : RankOneBase kk) : AdjoinedChartIsEtaleLogChart g := by
  intro B K _ _ L A' r s m t e z h ϖ hne hlt
  obtain ⟨hPA, -⟩ := h.2.2.1
  obtain ⟨hEt, hN⟩ := adjoinTermsChart_isEtaleInclusion_and_integrallyClosed L h hPA
  refine ⟨⟨adjoinMonomials_fg L h.1.1 t h.2.1 e, exists_eq_div_of_inclusion_mem L h.1.2.1 _ (fun w hw => Algebra.subset_adjoin (Or.inl ⟨w, hw, rfl⟩)), hN⟩,
    isPolytopeMonoid_polytopeMonoid t h.2.1, ⟨polytopeAlgebra_le_adjoinMonomials L t e z hPA, hEt⟩, logMonomialsLinearIndependent_inclusion L e z _ h.2.2.2 _,
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents.const_mem_polytopeMonoid hlt.le, hne, fun q _ _ => exists_pow_div_mem_polytopeMonoid _ hlt q, ?_⟩
  intro R _
  have ht : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (inclUnits L e) (ϖ, 0) = algebraMap g.Eb K ϖ := by
    show algebraMap g.Eb K ϖ * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (inclUnits L e) 0 = _
    rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents.laurentMonomial_zero, mul_one]
  rw [ht]
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical principalBoundary Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  rw [Submodule.span_eq]

end Desingularization.SemistableReduction.LevelIdeals
