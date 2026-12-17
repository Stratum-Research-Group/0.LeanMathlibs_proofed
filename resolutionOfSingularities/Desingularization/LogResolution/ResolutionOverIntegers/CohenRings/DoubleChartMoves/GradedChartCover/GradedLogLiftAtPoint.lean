import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.DegreeZeroChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChange
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousAwayCharts

universe u

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {mt : ℕ} {t : Fin mt → k}

theorem nonempty_gradedLogLiftAtPoint {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace k K'}
    {R : Subalgebra k K'} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAt p X'.F V R) (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X)
    (hcB : ∀ a ∈ cB.A, algebraMap K K' a ∈ D.c.A)
    (a : Fin cB.n → Fin D.c.n → ℕ) (ha0 : ∀ i i', i' ∉ D.c.C.xs → a i i' = 0) (w : Fin cB.n → D.c.A)
    (hw : ∀ i, IsUnit (w i)) (hwd : ∀ i, (w i : K') ∈ X'.F.G.pc (0 + -(∑ i', a i i' • D.𝒢.wt i')))
    (hx : ∀ i ∈ cB.C.xs, algebraMap K K' ((cB.xA i : cB.A) : K) = (∏ i', ((D.c.xA i' : D.c.A) : K') ^ a i i') * w i)
    (hαe : ∀ i', ∑ i ∈ cB.C.xs, cB.C.α i * a i i' = D.c.C.α i')
    (av : Fin l → Fin D.c.n → ℕ) (hav0 : ∀ b, ∀ i ∉ D.c.C.xs, av b i = 0) (wv : Fin l → D.c.A) (hwv : ∀ b, IsUnit (wv b))
    (hv : ∀ b, X'.v b = (∏ i', ((D.c.xA i' : D.c.A) : K') ^ av b i') * wv b) :
    Nonempty (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLiftAtPoint p F₀ X' V R) := by
  classical
  let jA : cB.A →+* D.c.A := RingHom.codRestrict ((algebraMap K K').comp cB.A.val.toRingHom) D.c.A (fun s => hcB _ s.2)
  have hjA : ∀ s, ((jA s : D.c.A) : K') = algebraMap K K' (s : K) := fun _ => rfl
  have hmono : ∀ (e : Fin D.c.n → ℕ) (z : D.c.A) (s : D.c.S), Ideal.Quotient.mk _ s = D.c.fch.ι z →
      Ideal.Quotient.mk _ ((∏ i, D.c.C.coord i ^ e i) * s) = D.c.fch.ι ((∏ i, D.c.xA i ^ e i) * z) := fun e z s h => by
    rw [map_mul, map_mul, h, map_prod, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [map_pow, map_pow, D.c.hx]
  have hxA : ∀ i ∈ cB.C.xs, jA (cB.xA i) = (∏ i', D.c.xA i' ^ a i i') * w i := fun i hi => Subtype.ext (by
    rw [hjA, hx i hi]; simp)
  choose u hud hu using fun i => D.hσ.1 _ (w i) (hwd i)
  have huU : ∀ i, IsUnit (u i) := fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.isUnit_of_isUnit_mk_definingEquation _ (hu i ▸ (hw i).map _)
  choose uv huv using fun b => Ideal.Quotient.mk_surjective (D.c.fch.ι (wv b))
  have huvU : ∀ b, IsUnit (uv b) := fun b => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.isUnit_of_isUnit_mk_definingEquation _ (huv b ▸ (hwv b).map _)
  have h0 : ∀ s, ∃ y ∈ D.𝒢.𝒜 0, Ideal.Quotient.mk _ y = D.c.fch.ι (jA s) := fun s => D.hσ.1 0 _ (X'.deg0 _)
  choose z0 hz0 hz using fun i => h0 (cB.xA i)
  have hπA : jA (∏ i, cB.xA i ^ cB.C.α i) = (∏ i', D.c.xA i' ^ D.c.C.α i') * ∏ i ∈ cB.C.xs, w i ^ cB.C.α i := by
    rw [map_prod]; simp_rw [map_pow]
    rw [prod_pow_eq_monomial_mul_prod cB.C.xs cB.C.α cB.C.α_zero a D.c.xA w (fun i => jA (cB.xA i)) hxA]
    simp_rw [hαe]
  obtain ⟨Φ, hΦt, hΦ0, hΦF, hΦ⟩ := exists_chartHom_degree_zero_lift D.𝒢 D.c.fch
    (by simpa [StrictLogChart.monomial] using (hmono D.c.C.α 1 1 (by simp)).symm) cB.fch cB.hx jA ⟨_, hπA⟩ h0
    (fun i => if i ∈ cB.C.xs then (∏ i', D.c.C.coord i' ^ a i i') * u i else z0 i)
    (fun i => by
      split_ifs
      · simpa using prod_coord_pow_mul_mem_homogeneous D.𝒢 (a i) (hud i)
      · exact hz0 i)
    (fun i => by
      split_ifs with hi
      · rw [hxA i hi]; exact hmono _ _ _ (hu i)
      · exact hz i)
  have hΦx : ∀ i ∈ cB.C.xs, Φ (cB.C.coord i) = (∏ i', D.c.C.coord i' ^ a i i') * u i := fun i hi => by rw [hΦt, if_pos hi]
  have hΦπ : Φ (∏ i, cB.C.coord i ^ cB.C.α i) = (∏ i', D.c.C.coord i' ^ D.c.C.α i') * ∏ i ∈ cB.C.xs, u i ^ cB.C.α i := by
    rw [map_prod]; simp_rw [map_pow]
    rw [prod_pow_eq_monomial_mul_prod cB.C.xs cB.C.α cB.C.α_zero a D.c.C.coord u (fun i => Φ (cB.C.coord i)) hΦx]
    simp_rw [hαe]
  obtain ⟨v, hv0⟩ := Ideal.mem_span_singleton'.mp hΦF
  have hvU : IsUnit v := isUnit_of_natCast_mul_one_sub_eq_monomial_mul D.c.C (y := (∏ i ∈ cB.C.xs, u i ^ cB.C.α i) * Φ cB.C.g - v * D.c.C.g) (by
    have e : Φ (cB.C.definingEquation p) = (p : D.c.S) - D.c.C.monomial * (∏ i ∈ cB.C.xs, u i ^ cB.C.α i) * Φ cB.C.g := by
      rw [StrictLogChart.definingEquation, map_sub, map_mul, map_natCast, StrictLogChart.monomial, hΦπ]; rfl
    rw [e, StrictLogChart.definingEquation] at hv0
    linear_combination -hv0)
  exact ⟨{
    c := D.c
    cB := cB
    B := {
      L := { Φ := Φ, a := a, a_zero := ha0, u := u, u_unit := huU, hx := hΦx, v := v, v_unit := hvU, map_equation_eq_unit_mul := hv0.symm,
             wπ := ∏ i ∈ cB.C.xs, u i ^ cB.C.α i, wπ_unit := IsUnit.prod_iff.2 fun i _ => (huU i).pow _, hπ := hΦπ }
      v := fun b => (∏ i, D.c.C.coord i ^ av b i) * uv b
      av := av
      uv := uv
      uv_unit := huvU
      hv := fun _ => rfl }
    mem := D.mem
    hΦ := fun s sB hs => ⟨jA s, rfl, (hΦ s sB hs).symm⟩
    hv := fun b => ⟨(∏ i, D.c.xA i ^ av b i) * wv b, by rw [hv b]; simp, (hmono _ _ _ (huv b)).symm⟩
    inv := D.inv
    𝒢 := D.𝒢
    hwt := D.hwt
    hσ := D.hσ
    hΦ0 := hΦ0
    mono := hav0
    xsR := D.xsR }⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLift
