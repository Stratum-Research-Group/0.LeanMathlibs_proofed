import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.ConstantCoeffQuotientMap
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']

theorem quotient_hom_ext_of_eq_toQuotient (Vp : PerfectCompleteValuation p O) {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : ZariskiChart p π U) {ξ : WittVector p O}
    (hξ : IsDistinguished Vp ξ) (F G : (c.S ⧸ Ideal.span {c.C.definingEquation p}) →+* WittVector p O ⧸ Ideal.span {ξ})
    (hA : ∀ y, F (c.fch.ι y) = G (c.fch.ι y)) {d : O} (hd0 : d ≠ 0) (hd1 : Vp.v d < 1) {w : WittVector p O}
    (hw : F (Ideal.Quotient.mk _ c.C.monomial) = Ideal.Quotient.mk _ (WittVector.teichmuller p d * w)) (s : c.S) :
    F (Ideal.Quotient.mk _ s) = G (Ideal.Quotient.mk _ s) := by
  have hO := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartLiftOfUntiltPoint.isAdicComplete_span_teichmuller Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hξ _ hd0 hd1).toIsHausdorff
  rw [← sub_eq_zero]
  refine hO.haus _ fun k => ?_
  obtain ⟨y, z, hz⟩ := (c.fch.modπ k).1 s
  have e1 : Ideal.Quotient.mk _ s =
      c.fch.ι y + c.fch.ι (∏ i, c.xA i ^ c.C.α i) ^ k * Ideal.Quotient.mk _ z := by
    rw [toQuotient_prod_pow_eq_mk_monomial, ← map_pow, ← map_mul, ← hz]
    ring
  have e2 : F (Ideal.Quotient.mk _ s) - G (Ideal.Quotient.mk _ s) =
      F (c.fch.ι (∏ i, c.xA i ^ c.C.α i)) ^ k *
        (F (Ideal.Quotient.mk _ z) - G (Ideal.Quotient.mk _ z)) := by
    rw [e1, map_add, map_add, map_mul, map_mul, map_pow F, map_pow G, ← hA, ← hA]
    ring
  rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top, e2, toQuotient_prod_pow_eq_mk_monomial, hw, map_mul, mul_pow, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k)

theorem exists_evalToField_eq_and_toQuotient_eq {m : ℕ} {t : Fin m → Λ} {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'}
    {V : PointSpace Λ K'} {R : Subalgebra Λ K'} (D : GradedChartAtPoint p F₀ X' V R)
    {ιB : D.cB.S →+* MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)} {π₀ : O}
    {h : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)} (hFF : ιB (D.cB.C.definingEquation p) = distinguishedPowerSeries π₀ h)
    (g : Fin l → WittVector p O) {T : Type u} [CommRing T] (jb : (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p}) →+* T)
    (χ : (MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h}) →+* T)
    (h1 : ∀ sB, jb (Ideal.Quotient.mk _ (D.B.L.Φ sB)) = χ (Ideal.Quotient.mk _ (ιB sB)))
    (h2 : ∀ a, jb (Ideal.Quotient.mk _ (D.B.v a)) =
      χ (Ideal.Quotient.mk _ (MvPowerSeries.C (g a) * (1 + MvPowerSeries.X (Fin.natAdd D.cB.n a)))))
    (x : MvPolynomial (Fin l) D.cB.A) :
    ∃ a' : D.c.A, (a' : K') = evalToField D x ∧ jb (D.c.fch.ι a') = χ (evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι ιB π₀ h hFF g x) := by
  induction x using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨sB, hsB⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι a)
    obtain ⟨a', e1, e2⟩ := D.hΦ a sB hsB
    refine ⟨a', by rw [e1]; simp [evalToField], ?_⟩
    rw [e2, h1, evalToPowerSeriesQuotient, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, ← hsB, Ideal.Quotient.lift_mk,
      RingHom.comp_apply]
  | add x y hx hy =>
    obtain ⟨a, e1, e2⟩ := hx
    obtain ⟨b, e3, e4⟩ := hy
    exact ⟨a + b, by rw [map_add, ← e1, ← e3]; rfl, by rw [map_add, map_add, map_add, map_add, e2, e4]⟩
  | mul_X x i hx =>
    obtain ⟨a, e1, e2⟩ := hx
    obtain ⟨b, e3, e4⟩ := D.hv i
    refine ⟨a * b, by rw [map_mul, ← e1, Subalgebra.coe_mul, e3]; simp [evalToField], ?_⟩
    rw [map_mul, map_mul, map_mul, map_mul, e2, e4, h2, evalToPowerSeriesQuotient, MvPolynomial.eval₂Hom_X']

theorem exists_evalToField_eq_algebraMap {m : ℕ} {t : Fin m → Λ} {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'}
    {V : PointSpace Λ K'} {R : Subalgebra Λ K'} (D : GradedChartAtPoint p F₀ X' V R) (c : Λ) :
    ∃ x, evalToField D x = algebraMap Λ K' c := by
  refine ⟨MvPolynomial.C (algebraMap Λ D.cB.A c), ?_⟩
  simp only [evalToField, MvPolynomial.eval₂Hom_C]
  rw [IsScalarTower.algebraMap_apply Λ K K']
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient
