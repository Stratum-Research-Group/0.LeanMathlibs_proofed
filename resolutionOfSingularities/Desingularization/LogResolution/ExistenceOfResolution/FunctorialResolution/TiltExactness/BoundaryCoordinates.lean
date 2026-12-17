import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.AdicLifts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.BoundaryCoordinates
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.exists_boundary_coordinate_hit {p : ℕ} {n n' : ℕ} {S S' : Type*} [CommRing S] [CommRing S'] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S')
    (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') {K : Type*} [Field K] (ρ : S' →+* K) (l0 : Fin n') (hl0 : l0 ∈ C'.xs)
    (hρ : ρ (C'.coord l0) = 0) : ∃ i ∈ C.xs, 1 ≤ Φ.a i l0 := by
  classical
  by_contra hcon
  push Not at hcon
  set M0 := ∑ i, (∑ l, Φ.a i l) * C.α i with hM0
  have hN : 1 ≤ M0 + 1 := by omega
  let c : Fin n' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K (M0 + 1) := fun l =>
    if l = l0 then 0 else algebraMap K _ (ρ (C'.coord l)) + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator
  have hc : ∀ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero hN (c l) = ρ (C'.coord l) := by
    intro l
    by_cases hl : l = l0
    · subst hl; simp only [c, if_pos rfl, map_zero, hρ]
    · simp only [c, if_neg hl, map_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_nilGenerator, add_zero]
  obtain ⟨σ, hσ, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.exists_chart_deformation C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero hN) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_surjective hN) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_ker_isNilpotent hN) ρ c hc
  have hgl : ∀ i ∈ C.xs, ∀ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost (σ (C'.coord l) ^ Φ.a i l) (Φ.a i l) := by
    intro i hi l
    by_cases hl : l = l0
    · subst hl
      have : Φ.a i l = 0 := by have := hcon i hi; omega
      rw [this, pow_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_unit isUnit_one
    · have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost (σ (C'.coord l)) 1 := by
        rw [hσ l]; simp only [c, if_neg hl]
        by_cases h0 : ρ (C'.coord l) = 0
        · rw [h0, map_zero, zero_add]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_nilGenerator
        · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_mono (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_unit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.isUnit_of_evalZero_ne_zero hN (by rw [map_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_nilGenerator, add_zero]; exact h0)))
            (Nat.zero_le _)
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_pow h1 (Φ.a i l); rwa [one_mul] at this
  have hgi : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost (σ (Φ.Φ (C.coord i)) ^ C.α i) ((∑ l, Φ.a i l) * C.α i) := by
    intro i
    by_cases hi : i ∈ C.xs
    · rw [Φ.hx i hi, map_mul, map_prod]
      have hp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost (∏ l, σ (C'.coord l ^ Φ.a i l)) (∑ l, Φ.a i l) :=
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_prod _ _ _ (fun l _ => by rw [map_pow]; exact hgl i hi l)
      have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost (σ (Φ.u i)) 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_unit ((Φ.u_unit i).map σ)
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_pow (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_mul hp hu) (C.α i); rwa [add_zero] at this
    · rw [C.α_zero i hi, pow_zero, mul_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_unit isUnit_one
  have hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.HasOrderAtMost (σ (Φ.Φ (∏ i, C.coord i ^ C.α i))) M0 := by
    rw [map_prod, map_prod]; simp only [map_pow]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.hasOrderAtMost_prod _ _ _ (fun i _ => hgi i)
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.ne_zero_of_hasOrderAtMost hL (by omega)
  rw [Φ.hπ, map_mul, map_prod]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ l0) ?_) _
  rw [map_pow, hσ l0]; simp only [c, if_pos rfl]
  exact zero_pow (by have := C'.α_pos l0 hl0; omega)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.not_split_boundary {n : ℕ} {S B : Type*} [CommRing S] [CommRing B] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (p : ℕ)
    (φ : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* B) (hφ : φ.FormallySmooth) {K : Type*} [Field K] (ρ : B →+* K)
    (i : Fin n) (x y : B) (hx : ρ x = 0) (hy : ρ y = 0) (hxy : φ (Ideal.Quotient.mk _ (C.coord i)) = x * y) : False := by
  classical
  have hN : 1 ≤ 2 := by omega
  let ρ0 : S →+* K := (ρ.comp φ).comp (Ideal.Quotient.mk _)
  let c : Fin n → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K 2 := fun l => if l = i then _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator else algebraMap K _ (ρ0 (C.coord l))
  have hc : ∀ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero hN (c l) = ρ0 (C.coord l) := by
    intro l
    by_cases hl : l = i
    · subst hl
      simp only [c, if_pos rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_nilGenerator, ρ0, RingHom.comp_apply, hxy, map_mul, hx, zero_mul]
    · simp only [c, if_neg hl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_algebraMap]
  obtain ⟨σ, hσ, hσρ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.exists_chart_deformation C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero hN) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_surjective hN) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_ker_isNilpotent hN) ρ0 c hc
  have hp : σ ((p : ℕ) : S) = 0 := by
    rw [map_natCast, ← map_natCast (algebraMap K (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K 2)) p]
    have : ((p : ℕ) : K) = 0 := by
      rw [← map_natCast ρ0 p]
      simp only [ρ0, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
        map_zero]
    rw [this, map_zero]
  let g0 : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K 2 := Ideal.Quotient.lift _ σ (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hp, mul_zero])
  obtain ⟨g, hg, hgρ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.exists_lift_of_formallySmooth_nilpotent φ hφ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero hN) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_surjective hN) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.evalZero_ker_isNilpotent hN) g0 ρ (by
    apply Ideal.Quotient.ringHom_ext
    ext a
    simp only [RingHom.comp_apply, g0, Ideal.Quotient.lift_mk]
    exact (RingHom.congr_fun hσρ a).symm)
  have h1 : g (φ (Ideal.Quotient.mk _ (C.coord i))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator := by
    rw [← RingHom.comp_apply, hg]
    simp only [g0, Ideal.Quotient.lift_mk, hσ i, c, if_pos rfl]
  obtain ⟨z, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.eq_nilGenerator_mul_of_evalZero_eq_zero hN (y := g x) (by rw [← RingHom.comp_apply, hgρ, hx])
  obtain ⟨z', hz'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.eq_nilGenerator_mul_of_evalZero_eq_zero hN (y := g y) (by rw [← RingHom.comp_apply, hgρ, hy])
  have h2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.TruncatedPolynomial K 2) ^ 1 = 0 := by
    rw [pow_one, ← h1, hxy, map_mul, hz, hz']
    calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator * z * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator * z') = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator ^ 2 * (z * z') := by ring
      _ = 0 := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator_pow_eq_zero, zero_mul]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.nilGenerator_pow_ne_zero 1 (by omega) h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.BoundaryCoordinates
