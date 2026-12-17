import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHomSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctorialitySupplement
section

open MvPowerSeries

variable {σ : Type*} {R : Type*} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.coeff_eq_zero_of_mem_augmentationIdeal_pow {m : ℕ} {f : MvPowerSeries σ R} (hf : f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.augmentationIdeal σ R ^ m)
    (d : σ →₀ ℕ) (hd : d.degree < m) : coeff d f = 0 := by
  classical
  induction m generalizing f d with
  | zero => exact absurd hd (Nat.not_lt_zero _)
  | succ m ih =>
    rw [pow_succ] at hf
    revert d
    refine Submodule.mul_induction_on (C := fun f => ∀ d : σ →₀ ℕ, d.degree < m + 1 →
      coeff d f = 0) hf ?_ ?_
    · intro a ha b hb d hd
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases h2 : x.2 = 0
      · have hb0 : constantCoeff b = 0 := hb
        rw [h2, coeff_zero_eq_constantCoeff_apply, hb0, mul_zero]
      · have h2' : 1 ≤ x.2.degree := by
          rw [Nat.one_le_iff_ne_zero]
          intro h
          exact h2 ((Finsupp.degree_eq_zero_iff _).1 h)
        have : x.1.degree < m := by
          have := congrArg Finsupp.degree hx
          rw [map_add] at this
          omega
        rw [ih ha x.1 this, zero_mul]
    · intro a b ha hb d hd
      rw [map_add, ha d hd, hb d hd, add_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.iInf_augmentationIdeal_pow_eq_bot : ⨅ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.augmentationIdeal σ R ^ i = ⊥ := by
  ext f
  simp only [Ideal.mem_iInf, Ideal.mem_bot]
  refine ⟨fun h => ?_, fun h i => by simp [h]⟩
  ext d
  simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.coeff_eq_zero_of_mem_augmentationIdeal_pow (h (d.degree + 1)) d (Nat.lt_succ_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.ringHom_ext_of_formallyEtale {P S : Type*} [CommRing P] [CommRing S] (τ : P →+* S)
    (hτ : τ.FormallyEtale) (f g : S →+* MvPowerSeries σ R)
    (h1 : f.comp τ = g.comp τ) (h0 : ∀ s, constantCoeff (f s) = constantCoeff (g s)) :
    f = g := by
  let _ : Algebra P S := τ.toAlgebra
  let _ : Algebra P (MvPowerSeries σ R) := (f.comp τ).toAlgebra
  have : Algebra.FormallyEtale P S := hτ
  let f' : S →ₐ[P] MvPowerSeries σ R := { f with commutes' := fun _ => rfl }
  let g' : S →ₐ[P] MvPowerSeries σ R :=
    { g with commutes' := fun r => (RingHom.congr_fun h1 r).symm }
  have key : f' = g' := by
    refine Algebra.FormallyUnramified.ext_of_iInf (I := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.augmentationIdeal σ R) _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.iInf_augmentationIdeal_pow_eq_bot ?_
    intro x
    rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub]
    exact sub_eq_zero.2 (h0 x)
  ext s : 1
  exact AlgHom.congr_fun key s

end

section

open MvPowerSeries

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

end

section

open MvPowerSeries

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n n' : ℕ} {S : Type w} {S' : Type w'} [CommRing S] [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.exists_isPointLift_comp_toRingHom (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (j' : S' →+* WittVector p O) (τ' : Fin n' → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ') :
    ∃ τ : Fin n → O, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C (j'.comp L.Φ) τ ∧
      V.v (∏ i, τ i ^ C.α i) = V.v (∏ l, τ' l ^ C'.α l) := by
  have hxi : ∀ i ∈ C.xs, ∃ w : WittVector p O, IsUnit w ∧
      j' (L.Φ (C.coord i)) = WittVector.teichmuller p (∏ l, τ' l ^ L.a i l) * w := by
    intro i hi
    obtain ⟨W, hW, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.exists_prod_pow_eq_teichmuller_mul_unit (fun l => j' (C'.coord l)) (L.a i) τ' (fun l hl => by
      have hl' : l ∈ C'.xs := by
        by_contra h
        exact hl (L.a_zero i l h)
      exact hL.1 l hl')
    have he' : ∏ l, j' (C'.coord l) ^ L.a i l =
        WittVector.teichmuller p (∏ l, τ' l ^ L.a i l) * W := he
    refine ⟨W * j' (L.u i), hW.mul ((L.u_unit i).map j'), ?_⟩
    rw [L.hx i hi, map_mul]
    simp only [map_prod, map_pow]
    rw [he', mul_assoc]
    simp only [map_prod, map_pow]
  set τ : Fin n → O := fun i => ∏ l, τ' l ^ L.a i l with hτ
  obtain ⟨W1, hW1, e1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.exists_prod_pow_eq_teichmuller_mul_unit (fun i => j' (L.Φ (C.coord i))) C.α τ (fun i hi => hxi i (by
    by_contra h
    exact hi (C.α_zero i h)))
  obtain ⟨W2, hW2, e2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.exists_prod_pow_eq_teichmuller_mul_unit (fun l => j' (C'.coord l)) C'.α τ' (fun l hl => hL.1 l (by
    by_contra h
    exact hl (C'.α_zero l h)))
  have e1' : ∏ i, j' (L.Φ (C.coord i)) ^ C.α i =
      WittVector.teichmuller p (∏ i, τ i ^ C.α i) * W1 := e1
  have e2' : ∏ l, j' (C'.coord l) ^ C'.α l =
      WittVector.teichmuller p (∏ l, τ' l ^ C'.α l) * W2 := e2
  have hπ := congrArg j' L.hπ
  simp only [map_prod, map_mul, map_pow] at hπ
  rw [e1', e2', mul_assoc] at hπ
  have hv := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.v_eq_of_teichmuller_mul_unit_eq V hW1 (hW2.mul (L.wπ_unit.map j')) hπ
  refine ⟨τ, ⟨fun i hi => hxi i hi, ?_, ?_⟩, hv⟩
  · intro h0
    rw [h0, map_zero] at hv
    exact hL.2.1 (V.eq_zero _ hv.symm)
  · rw [hv]
    exact hL.2.2

end

section

open MvPowerSeries

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n n' : ℕ} {S : Type w} {S' : Type w'} [CommRing S] [CommRing S']

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.logUnitFactor (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (i : Fin n) :
    MvPowerSeries (Fin n') (WittVector p O) :=
  (∏ l, (1 + X l) ^ L.a i l) *
    (algebraMap (WittVector p O) _ (Ring.inverse (j' (L.u i))) * J' (L.u i))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.constantCoeff_logUnitFactor (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (hJ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J') (i : Fin n) :
    constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.logUnitFactor C C' L j' J' i) = 1 := by
  have hu : IsUnit (j' (L.u i)) := (L.u_unit i).map j'
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.logUnitFactor, map_mul, map_mul, hJ'.1, map_prod]
  simp only [map_pow, map_add, map_one, constantCoeff_X, add_zero, one_pow,
    Finset.prod_const_one, one_mul, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, constantCoeff_C]
  exact Ring.inverse_mul_cancel _ hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.map_prod_coord_pow_of_isPowerSeriesExtension (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O))
    (hJ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J') (a : Fin n' → ℕ) (ha : ∀ l, l ∉ C'.xs → a l = 0) :
    J' (∏ l, C'.coord l ^ a l) = algebraMap (WittVector p O) _ (j' (∏ l, C'.coord l ^ a l)) *
      ∏ l, (1 + X l) ^ a l := by
  rw [map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_pow, map_pow, map_pow]
  by_cases hl : l ∈ C'.xs
  · rw [hJ'.2 l, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, if_pos hl, ← mul_pow]
    congr 1
    ring
  · rw [ha l hl, pow_zero, pow_zero, pow_zero, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.map_toRingHom_coord_eq_mul_logUnitFactor (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (hJ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J') (i : Fin n)
    (hi : i ∈ C.xs) :
    J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) *
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.logUnitFactor C C' L j' J' i := by
  have hu : IsUnit (j' (L.u i)) := (L.u_unit i).map j'
  have hc : algebraMap (WittVector p O) (MvPowerSeries (Fin n') (WittVector p O)) (j' (L.u i)) *
      algebraMap (WittVector p O) _ (Ring.inverse (j' (L.u i))) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
  rw [L.hx i hi, map_mul, map_mul, map_mul,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.map_prod_coord_pow_of_isPowerSeriesExtension C' j' J' hJ' (L.a i) (fun l hl => L.a_zero i l hl), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.logUnitFactor]
  linear_combination (-(algebraMap (WittVector p O) (MvPowerSeries (Fin n') (WittVector p O))
    (j' (∏ l, C'.coord l ^ L.a i l)) * (∏ l, (1 + X l) ^ L.a i l) * J' (L.u i))) * hc

end

section

open MvPowerSeries

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n n' : ℕ} {S : Type w} {S' : Type w'} [CommRing S] [CommRing S']

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.coordDisplacement (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (i : Fin n) :
    MvPowerSeries (Fin n') (WittVector p O) :=
  if i ∈ C.xs then _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.logUnitFactor C C' L j' J' i - 1
  else J' (L.Φ (C.coord i)) - algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.constantCoeff_coordDisplacement (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (hJ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J') (i : Fin n) :
    constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.coordDisplacement C C' L j' J' i) = 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.coordDisplacement]
  split_ifs
  · rw [map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.constantCoeff_logUnitFactor C C' L j' J' hJ', map_one, sub_self]
  · rw [map_sub, hJ'.1, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, constantCoeff_C, sub_self]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.map_toRingHom_coord_eq_add_coordDisplacement (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (hJ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J') (i : Fin n) :
    J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
      algebraMap (WittVector p O) _ (j' (L.Φ (C.logCoordOrOne i))) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.coordDisplacement C C' L j' J' i := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.coordDisplacement, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne]
  split_ifs with hi
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.map_toRingHom_coord_eq_mul_logUnitFactor C C' L j' J' hJ' i hi]
    ring
  · rw [map_one, map_one, map_one]
    ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.subst_coordDisplacement_eq_map_toRingHom (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O))
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (hJ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J') (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C (j'.comp L.Φ) J) (s : S) :
    subst (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.coordDisplacement C C' L j' J') (J s) = J' (L.Φ s) := by
  have hE := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.constantCoeff_coordDisplacement C C' L j' J' hJ'
  have ha : HasSubst (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.coordDisplacement C C' L j' J') := hasSubst_of_constantCoeff_zero hE
  have key : (substAlgHom ha).toRingHom.comp J = J'.comp L.Φ := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.ringHom_ext_of_formallyEtale C.τ C.etale _ _ ?_ ?_
    · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · exact RingHom.congr_fun (RingHom.ext_int
          ((((substAlgHom ha).toRingHom.comp J).comp C.τ).comp MvPolynomial.C)
          (((J'.comp L.Φ).comp C.τ).comp MvPolynomial.C)) r
      · have ht : C.τ (MvPolynomial.X i) = C.coord i := rfl
        simp only [RingHom.comp_apply, ht, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [hJ.2 i, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, coe_substAlgHom,
          subst_X ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.map_toRingHom_coord_eq_add_coordDisplacement C C' L j' J' hJ' i]
        rfl
    · intro x
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.constantCoeff_subst_of_constantCoeff_eq_zero hE, hJ.1, hJ'.1]
      rfl
  have := RingHom.congr_fun key s
  simpa [coe_substAlgHom] using this

end

section

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.logLiftFunctoriality (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n n' : ℕ) (S : Type w) (S' : Type w') [CommRing S]
    [CommRing S'] : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftFunctoriality V n n' S S' := by
  intro C C' L j' τ' J' J hL hJ' hJ
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.exists_isPointLift_comp_toRingHom V C C' L j' τ' hL, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.coordDisplacement C C' L j' J',
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.constantCoeff_coordDisplacement C C' L j' J' hJ', _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.map_toRingHom_coord_eq_add_coordDisplacement C C' L j' J' hJ',
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.subst_coordDisplacement_eq_map_toRingHom C C' L j' J' J hJ' hJ⟩

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctorialitySupplement
