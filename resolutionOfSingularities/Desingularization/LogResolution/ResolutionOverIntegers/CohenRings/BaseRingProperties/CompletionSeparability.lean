import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.JacobianGradient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.SeparableCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CoordinateDeviation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.CompletionSeparability
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance IsLocalRing
universe u

theorem coeff_single_one_mul {T : Type u} [CommRing T] {n : ℕ} (k : Fin n) (f g : MvPowerSeries (Fin n) T) :
    MvPowerSeries.coeff (Finsupp.single k 1) (f * g) = MvPowerSeries.constantCoeff f * MvPowerSeries.coeff (Finsupp.single k 1) g +
      MvPowerSeries.constantCoeff g * MvPowerSeries.coeff (Finsupp.single k 1) f := by
  classical
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ, mul_comm]

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)

theorem normAt_eq_zero_of_mul_det_eq_zero {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] {C : StrictLogChart p n S} {C' : StrictLogChart p n S'}
    (hFF : C'.definingEquation p = (p : S')) (L : LogLift p C C') {Del : S'} {μ : Fin n → ℕ} (hT : IsJacobianDeterminant V L Del) (hN : JacobianNormEqMonomial V C' Del μ)
    {j : S' →+* WittVector p O} (hj : LiesOnChart V C' j) (M : Matrix (Fin n) (Fin n) (ChartQuotient C'))
    (hM : ∀ i, IsGradient p (fun k => (Ideal.Quotient.mk _ (C'.coord k) : ChartQuotient C')) (Ideal.Quotient.mk _ (L.Φ (C.coord i))) (M i))
    (s : S') (hs : Ideal.Quotient.mk _ s * M.det = 0) : normAt V C' j s = 0 := by
  classical
  obtain ⟨τ, hj⟩ := hj
  have hξ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S' C' j τ hj
  have hU := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have := UntiltFieldNorm.isDomain V _ hU hξ
  obtain ⟨J', hJ'⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) n S' C' j).1
  obtain ⟨J, hJ⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) n S C (j.comp L.Φ)).1
  obtain ⟨-, E, e0, e1, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.logLiftFormalExpansionFunctorial V n n S S' C C' L j τ J' J hj hJ' hJ
  have hD := hT j τ J' E hj hJ' e0 e1
  let q : WittVector p O →+* UntiltRing V (j (C'.definingEquation p)) := Ideal.Quotient.mk _
  have hq : q (j (C'.definingEquation p)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hp : (p : UntiltRing V (j (C'.definingEquation p))) = 0 := by rw [← map_natCast q, ← map_natCast j, ← hFF]; exact hq
  let Ψ : ChartQuotient C' →+* MvPowerSeries (Fin n) (UntiltRing V (j (C'.definingEquation p))) := Ideal.Quotient.lift _ ((MvPowerSeries.map q).comp J')
    fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      have : ((MvPowerSeries.map q).comp J') (C'.definingEquation p) = 0 := by
        rw [show ((MvPowerSeries.map q).comp J') (C'.definingEquation p) = ((MvPowerSeries.map q).comp J') (p : S') from congrArg _ hFF,
          map_natCast, ← map_natCast (MvPowerSeries.C (σ := Fin n)), hp, map_zero]
      rw [map_mul, this, mul_zero]
  let g : ChartQuotient C' →+* UntiltRing V (j (C'.definingEquation p)) := MvPowerSeries.constantCoeff.comp Ψ
  have hg : ∀ a, g (Ideal.Quotient.mk _ a) = q (j a) := fun a => by
    change MvPowerSeries.constantCoeff (MvPowerSeries.map q (J' a)) = _
    rw [MvPowerSeries.constantCoeff_map, hJ'.1]
  have rel : ∀ i k, q (j (L.Φ (C.logFactor i))) * q (MvPowerSeries.coeff (Finsupp.single k 1) (E i)) = g (M i k) * q (j (C'.logFactor k)) := by
    intro i k
    have h := hM i _ _ g (fun b => MvPowerSeries.coeff (Finsupp.single k 1) (Ψ b)) hp
      ⟨fun x y => by simp only [map_add], fun x y => by simp only [map_mul]; rw [coeff_single_one_mul]; rfl⟩
    have a1 : ∀ a, MvPowerSeries.coeff (Finsupp.single k 1) (Ψ (Ideal.Quotient.mk _ a)) =
        q (MvPowerSeries.coeff (Finsupp.single k 1) (J' a)) := fun a => MvPowerSeries.coeff_map q _ _
    simp only [a1, e1, hJ'.2] at h
    rw [Finset.sum_eq_single k (fun l _ hl => by
      simp [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X, Finsupp.single_left_inj, hl.symm])
      (by simp)] at h
    simpa [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X] using h
  have hdet : (∏ i, q (j (L.Φ (C.logFactor i)))) * q (j Del) = g M.det * ∏ k, q (j (C'.logFactor k)) := by
    have e : Matrix.diagonal (fun i => q (j (L.Φ (C.logFactor i)))) *
        q.mapMatrix (Matrix.of fun i k => MvPowerSeries.coeff (Finsupp.single k 1) (E i)) =
        g.mapMatrix M * Matrix.diagonal fun k => q (j (C'.logFactor k)) := by
      ext i k; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]; exact rel i k
    have := congrArg Matrix.det e
    rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, ← RingHom.map_det, ← RingHom.map_det,
      show (Matrix.of fun i k => MvPowerSeries.coeff (Finsupp.single k 1) (E i)).det = j Del from hD] at this
  have z0 : ∀ a, q a = 0 ↔ untiltNorm V (j (C'.definingEquation p)) a = 0 := fun a => by
    rw [← UntiltFieldNorm.untiltRingNorm_mk V _ hU hξ, UntiltFieldNorm.untiltRingNorm_eq_zero_iff V _ hU hξ]
  have n1 : q (j Del) ≠ 0 := fun h => by
    obtain ⟨b1, b2⟩ := hN j τ hj hξ
    rw [← b1, (z0 _).1 h] at b2
    simp at b2
  have nx : q (j (L.Φ C.monomial)) ≠ 0 := by
    rw [show L.Φ C.monomial = _ from L.hπ, map_mul, map_mul]
    exact mul_ne_zero (fun h => untiltNorm_monomial_ne_zero_of_isLift V hj hξ ((z0 _).1 h)) ((L.wπ_unit.map j).map q).ne_zero
  have n2 : ∏ i, q (j (L.Φ (C.logFactor i))) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ h => by
    unfold StrictLogChart.logFactor at h
    split_ifs at h with hi
    · refine nx ?_
      simp only [StrictLogChart.monomial, map_prod, map_pow]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, zero_pow (by have := C.α_pos i hi; omega)])
    · simp at h
  have n3 : g M.det ≠ 0 := fun h => mul_ne_zero n2 n1 (by rw [hdet, h, zero_mul])
  have := congrArg g hs
  rw [map_mul, map_zero, hg] at this
  exact (z0 _).1 ((mul_eq_zero.1 this).resolve_right n3)

omit [Fact p.Prime] in
theorem isPBasisOfRing_chartQuotient_coord {n : ℕ} {S' : Type u} [CommRing S'] (C' : StrictLogChart p n S') (hFF : C'.definingEquation p = (p : S')) :
    IsPBasisOfRing p fun k => (Ideal.Quotient.mk _ (C'.coord k) : ChartQuotient C') := by
  have aux : ∀ a : S', a = (p : S') → IsPBasisOfRing p fun k => Ideal.Quotient.mk (Ideal.span {a}) (C'.coord k) := by
    rintro _ rfl
    exact C'.fpair.2.2
  exact aux _ hFF

variable {n : ℕ} {S : Type u} [CommRing S] {Co Cs : StrictLogChart p n S} {κ ko Ko ks Ks : Type u} [Field κ] [CommRing ko]
  [Field Ko] [Algebra ko Ko] [CommRing ks] [Field Ks] [Algebra ks Ks]

theorem completionIsSeparable_of_exists_liesOnChart {so : DoubleChartSide p Co κ ko Ko} {ss : DoubleChartSide p Cs κ ks Ks}
    (hpt : ∀ Rs (sc : LogLiftChart ss Rs), ∃ j, LiesOnChart V (sc.twistedChart Co) j ∧ ∀ s, s ∈ sc.z ↔ normAt V (sc.twistedChart Co) j s < 1) :
    CompletionIsSeparable V true so ss := by
  intro Ro Rs sc jd rd rf _ _ A₀ _ _ _ hA
  have hFF : (sc.twistedChart Co).definingEquation p = (p : sc.S') := by
    have : sc.twistedChart Co = tiltChart sc.C' := jd.tilt'
    rw [this, tiltChart_definingEquation]
  have hB : (p : ChartQuotient (sc.twistedChart Co)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), ← hFF]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have ht := isPBasisOfRing_chartQuotient_coord (sc.twistedChart Co) hFF
  have := (sc.twistedChart Co).noeth
  have : IsNoetherianRing (Localization.AtPrime (quotientPrime (sc.twistedChart Co) sc.z)) :=
    IsLocalization.isNoetherianRing (quotientPrime (sc.twistedChart Co) sc.z).primeCompl _ inferInstance
  choose M hM using fun i => exists_isGradient (Fact.out : p.Prime) ht (Ideal.Quotient.mk _ (jd.Lo.Φ (Co.coord i)))
  have hxz : sc.C'.monomial ∈ sc.z := sc.ccz (Ideal.subset_span (by simp))
  have hπz : rd.ρ (Subalgebra.inclusion rd.le so.π) ∈ quotientPrime (sc.twistedChart Co) sc.z :=
    (Ideal.span_singleton_le_iff_mem _).1 (rf.pi ▸ (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ hxz))
  refine @fractionFieldSeparableOfFinite_of_det_ne_zero p _ _ _ A₀ _ _ _ ht hB (quotientPrime (sc.twistedChart Co) sc.z) _ _ _ _ _ _ _ _ _ _ _ (Matrix.of M) hM (fun h => ?_) _ hπz
    fun m i => ?_
  · obtain ⟨⟨s, hs⟩, e⟩ := (IsLocalization.map_eq_zero_iff (quotientPrime (sc.twistedChart Co) sc.z).primeCompl _ _).1 h
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨j, hj, hc⟩ := hpt Rs sc
    have := normAt_eq_zero_of_mul_det_eq_zero V hFF jd.Lo jd.tieO jd.normO hj (Matrix.of M) hM s e
    exact hs (Ideal.mem_map_of_mem _ ((hc s).2 (by rw [this]; exact zero_lt_one)))
  · obtain ⟨r, y, e⟩ := (so.fch.modπ m).1 (Co.coord i)
    have e1 := rd.compat r (Co.coord i - Co.monomial ^ m * y) (by rw [map_sub, ← e]; ring)
    have e2 := rd.compat so.π Co.monomial so.hπ.symm
    obtain ⟨a₀, ha⟩ := hA (Subalgebra.inclusion rd.le r)
    refine ⟨_, Ideal.Quotient.mk _ (sc.L.Φ y), a₀, ?_, ha⟩
    rw [e1, e2, jd.sameΦ]; simp only [map_sub, map_mul, map_pow]; ring

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.CompletionSeparability
