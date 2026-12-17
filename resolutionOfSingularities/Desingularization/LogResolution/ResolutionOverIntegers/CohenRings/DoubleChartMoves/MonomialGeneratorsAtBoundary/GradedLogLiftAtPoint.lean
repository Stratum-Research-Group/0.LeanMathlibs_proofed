import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OrbitAdaptedCoordinates
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitAdaptedCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousAwayCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {mt : ℕ} {t : Fin mt → k}

theorem exists_gradedLogLiftAtPoint_of_monomial_exponents {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace k K'}
    {R : Subalgebra k K'} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAt p X'.F V R) (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X)
    (hcB : ∀ a ∈ cB.A, algebraMap K K' a ∈ D.c.A)
    (a : Fin cB.n → Fin D.c.n → ℕ) (ha0 : ∀ i i', i' ∉ D.c.C.xs → a i i' = 0) (w : Fin cB.n → D.c.A)
    (hw : ∀ i, IsUnit (w i)) (hwd : ∀ i, (w i : K') ∈ X'.F.G.pc (0 + -(∑ i', a i i' • D.𝒢.wt i')))
    (hx : ∀ i ∈ cB.C.xs, algebraMap K K' ((cB.xA i : cB.A) : K) = (∏ i', ((D.c.xA i' : D.c.A) : K') ^ a i i') * w i)
    (hαe : ∀ i', ∑ i ∈ cB.C.xs, cB.C.α i * a i i' = D.c.C.α i')
    (av : Fin l → Fin D.c.n → ℕ) (hav0 : ∀ b, ∀ i ∉ D.c.C.xs, av b i = 0) (wv : Fin l → D.c.A) (hwv : ∀ b, IsUnit (wv b))
    (hv : ∀ b, X'.v b = (∏ i', ((D.c.xA i' : D.c.A) : K') ^ av b i') * wv b) :
    ∀ (P : ∀ (n : ℕ) (A : Subalgebra k K'), (Fin n → A) → Finset (Fin n) → (Fin n → Fin l → ℤ) → Prop), P D.c.n D.c.A D.c.xA D.c.C.xs D.𝒢.wt →
    ∃ L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLiftAtPoint p F₀ X' V R, P L.c.n L.c.A L.c.xA L.c.C.xs L.𝒢.wt := by
  intro P hP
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
    xsR := D.xsR }, hP⟩

end

theorem exists_gradedLogLiftAtPoint_of_isStableUnderHomogeneousAway {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
    [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {m : ℕ} {t : Fin m → Λ} (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) {l : ℕ}
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') (R : Subalgebra Λ K') (D : GradedChartAt p X'.F V R)
    (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) (hcB : ∀ a ∈ cB.A, algebraMap K K' a ∈ D.c.A)
    (hπR : pullback X'.F.X X'.F.π R = spanIn R {algebraMap K K' (((∏ i, cB.xA i ^ cB.C.α i : cB.A)) : K)})
    (hxB : ∀ i ∈ cB.C.xs, ∃ (a : Fin D.c.n → ℕ) (w : K'), (∀ i' ∉ D.c.C.xs, a i' = 0) ∧ IsUnitIn R w ∧
      algebraMap K K' ((cB.xA i : cB.A) : K) = (∏ i', ((D.c.xA i' : D.c.A) : K') ^ a i') * w)
    (hvB : ∀ b, ∃ (a : Fin D.c.n → ℕ) (w : K'), (∀ i' ∉ D.c.C.xs, a i' = 0) ∧ IsUnitIn R w ∧
      X'.v b = (∏ i', ((D.c.xA i' : D.c.A) : K') ^ a i') * w)
    (huniq : ∀ (a b : Fin D.c.n → ℕ) (w w' : K'), (∀ i ∉ D.c.C.xs, a i = 0) → (∀ i ∉ D.c.C.xs, b i = 0) → IsUnitIn R w →
      IsUnitIn R w' → (∏ i, ((D.c.xA i : D.c.A) : K') ^ a i) * w = (∏ i, ((D.c.xA i : D.c.A) : K') ^ b i) * w' → a = b)
    (P : ∀ (n : ℕ) (A : Subalgebra Λ K'), (Fin n → A) → Finset (Fin n) → (Fin n → Fin l → ℤ) → Prop) (hS : IsStableUnderHomogeneousAway X'.F.G R P) (hP : P D.c.n D.c.A D.c.xA D.c.C.xs D.𝒢.wt) :
    ∃ L : GradedLogLiftAtPoint p F₀ X' V R, P L.c.n L.c.A L.c.xA L.c.C.xs L.𝒢.wt := by
  classical
  have hU : UniqueMonomialExponents R D.c.C.xs (fun i => ((D.c.xA i : D.c.A) : K')) := huniq
  have hxB' : ∀ i : Fin cB.n, ∃ (a : Fin D.c.n → ℕ) (w : K'), (∀ i' ∉ D.c.C.xs, a i' = 0) ∧ IsUnitIn R w ∧
      w ∈ X'.F.G.pc (0 + -(∑ i', a i' • D.𝒢.wt i')) ∧ (i ∈ cB.C.xs →
        algebraMap K K' ((cB.xA i : cB.A) : K) =
          (∏ i', ((D.c.xA i' : D.c.A) : K') ^ a i') * w) := by
    intro i
    by_cases hi : i ∈ cB.C.xs
    · obtain ⟨a, w, ha, hw, he⟩ := hxB i hi
      exact ⟨a, w, ha, hw, mem_piece_of_eq_mul X'.F.G (X'.deg0 _) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLift.prod_pow_mem_piece X'.F.G D.c.C.xs _ D.𝒢.wt D.hwt a ha) (prod_pow_ne_zero hU a ha) he,
        fun _ => he⟩
    · refine ⟨0, 1, fun _ _ => rfl, isUnitIn_one R, ?_, fun h => absurd h hi⟩
      simpa using X'.F.G.one
  choose aB wB haB0 hwBU hwBd hwB using hxB'
  have hvB' : ∀ b : Fin l, ∃ (a : Fin D.c.n → ℕ) (w : K'), (∀ i' ∉ D.c.C.xs, a i' = 0) ∧ IsUnitIn R w ∧
      w ∈ X'.F.G.pc (Pi.single b 1 + -(∑ i', a i' • D.𝒢.wt i')) ∧
      X'.v b = (∏ i', ((D.c.xA i' : D.c.A) : K') ^ a i') * w := by
    intro b
    obtain ⟨a, w, ha, hw, he⟩ := hvB b
    exact ⟨a, w, ha, hw, mem_piece_of_eq_mul X'.F.G (X'.degv b) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLift.prod_pow_mem_piece X'.F.G D.c.C.xs _ D.𝒢.wt D.hwt a ha) (prod_pow_ne_zero hU a ha) he, he⟩
  choose av wv hav0 hwvU hwvd hwv using hvB'
  have hαe : (fun i' => ∑ i ∈ cB.C.xs, cB.C.α i * aB i i') = D.c.C.α := by
    refine exponent_eq_of_spanIn_eq_monomial_mul_unit hU D.c.C.α D.c.C.α_zero (algebraMap K K' (((∏ i, cB.xA i ^ cB.C.α i : cB.A)) : K)) ?_ _
      (fun i' hi' => Finset.sum_eq_zero (fun i _ => by rw [haB0 i i' hi', mul_zero]))
      (∏ i ∈ cB.C.xs, wB i ^ cB.C.α i) (isUnitIn_prod _ _ (fun i _ => isUnitIn_pow (hwBU i) _)) ?_
    · rw [← hπR, D.c.pi R D.mem, SubmonoidClass.coe_finsetProd]
      simp_rw [SubmonoidClass.coe_pow]
    · rw [SubmonoidClass.coe_finsetProd, map_prod]
      simp_rw [SubmonoidClass.coe_pow, map_pow]
      exact prod_pow_eq_monomial_mul_prod cB.C.xs cB.C.α cB.C.α_zero aB _ wB _ (fun i hi => hwB i hi)
  obtain ⟨f, d, hf, hu, hw⟩ := exists_homogeneous_isUnit_adjoinInv X'.F.G D.inv D.mem (Sum.elim wB wv)
    (Sum.elim (fun i => 0 + -(∑ i', aB i i' • D.𝒢.wt i')) (fun b => Pi.single b 1 + -(∑ i', av b i' • D.𝒢.wt i')))
    (by rintro (i | b); exacts [hwBU i, hwvU b]) (by rintro (i | b); exacts [hwBd i, hwvd b])
  choose ŵ hŵU hŵ using hw
  have h0 : (f : K') ≠ 0 := hu.2.1
  obtain ⟨S', _, C', E', θ, 𝒢', h, hxs, hα, ht, -, -, -, hE, hwt, -, hσ', -⟩ :=
    GradedChartAway.exists_gradedChartAway_of_dvd_logCoords X'.F.G D.c D.𝒢 D.hσ f h0 hf ∅ (by simp) (by simpa using D.c.C.xs_ne)
  rw [Finset.sdiff_empty] at hxs
  let D1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAt p X'.F V R :=
    { c := GradedChartAway.adjoinInvZariskiChart D.c f h0 ∅ (by simp) C' E' hα (fun i => by rw [ht]; exact (hE _ _ (D.c.hx i).symm).symm)
      mem := by
        show R ∈ spec (adjoinInv D.c.A (f : K'))
        rw [(isNormalAffineChart_adjoinInv_and_spec_eq D.c.chart f.2 h0).2]; exact ⟨D.mem, hu⟩
      inv := isHomogeneous_adjoinInv X'.F.G D.inv f.2 hf h0
      𝒢 := 𝒢'
      hwt := fun i hi => by rw [hwt]; exact D.hwt i (hxs ▸ hi)
      hσ := hσ'
      xsR := fun i hi => D.xsR i (hxs ▸ hi) }
  refine exists_gradedLogLiftAtPoint_of_monomial_exponents D1 cB (fun a ha => le_adjoinInv D.c.A _ (hcB a ha)) aB (fun i i' hi' => haB0 i i' (hxs ▸ hi'))
    (fun i => ŵ (Sum.inl i)) (fun i => hŵU _) (fun i => by
      show (ŵ (Sum.inl i) : K') ∈ X'.F.G.pc (0 + -(∑ i', aB i i' • 𝒢'.wt i'))
      rw [hŵ, hwt]; exact hwBd i)
    (fun i hi => (hwB i hi).trans (congrArg _ (hŵ (Sum.inl i)).symm))
    (fun i' => (congrFun hαe i').trans ((hα i').trans (if_neg (Finset.notMem_empty _))).symm) av (fun b i hi => hav0 b i (hxs ▸ hi))
    (fun b => ŵ (Sum.inr b)) (fun b => hŵU _) (fun b => (hwv b).trans (congrArg _ (hŵ (Sum.inr b)).symm)) P ?_
  show P D.c.n (adjoinInv D.c.A (f : K')) (fun i => GradedChartAway.toAdjoinInv D.c.A f (D.c.xA i)) C'.xs 𝒢'.wt
  rw [hxs, hwt]; exact hS _ _ _ _ _ f d D.c.chart D.inv hf hu hP

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitAdaptedCoordinates
