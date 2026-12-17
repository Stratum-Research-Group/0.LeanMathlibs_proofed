import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LinearFormMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StratumMonomialExpansion
import Mathlib.RingTheory.Filtration
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.VanishingOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LinearFormMonomialValuation

open NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def valuationMaximalIdeal (V : PerfectCompleteValuation p O) : Ideal O where
  carrier := {x | V.v x < 1}
  zero_mem' := by show V.v 0 < 1; simp
  add_mem' := by
    intro x y hx hy
    exact lt_of_le_of_lt (V.v.map_add x y) (max_lt hx hy)
  smul_mem' := by
    intro c x hx
    show V.v (c * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one c)) hx

theorem mem_valuationMaximalIdeal {V : PerfectCompleteValuation p O} {x : O} : x ∈ valuationMaximalIdeal V ↔ V.v x < 1 := Iff.rfl

theorem valuationMaximalIdeal_isPrime (V : PerfectCompleteValuation p O) : (valuationMaximalIdeal V).IsPrime where
  ne_top' := by
    intro h
    have h1 : (1 : O) ∈ valuationMaximalIdeal V := h ▸ Submodule.mem_top
    rw [mem_valuationMaximalIdeal, map_one] at h1
    exact lt_irrefl _ h1
  mem_or_mem' := by
    intro x y hxy
    by_contra hc
    rw [not_or] at hc
    have hx' : ¬ V.v x < 1 := hc.1
    have hy' : ¬ V.v y < 1 := hc.2
    have hx : V.v x = 1 := le_antisymm (V.le_one x) (not_lt.1 hx')
    have hy : V.v y = 1 := le_antisymm (V.le_one y) (not_lt.1 hy')
    have h2 : V.v (x * y) < 1 := hxy
    rw [map_mul, hx, hy, mul_one] at h2
    exact lt_irrefl _ h2

instance instIsPrimeValuationMaximalIdeal (V : PerfectCompleteValuation p O) : (valuationMaximalIdeal V).IsPrime := valuationMaximalIdeal_isPrime V

instance instCharPQuotientValuationMaximalIdeal (V : PerfectCompleteValuation p O) : CharP (O ⧸ valuationMaximalIdeal V) p :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (Ideal.Quotient.mk (valuationMaximalIdeal V)), CharP.cast_eq_zero, map_zero])

noncomputable def wittToResidue (V : PerfectCompleteValuation p O) : WittVector p O →+* O ⧸ valuationMaximalIdeal V :=
  (Ideal.Quotient.mk (valuationMaximalIdeal V)).comp WittVector.constantCoeff

theorem wittToResidue_eq_zero_iff {V : PerfectCompleteValuation p O} {w : WittVector p O} :
    wittToResidue V w = 0 ↔ V.v (WittVector.constantCoeff w) < 1 := Ideal.Quotient.eq_zero_iff_mem

theorem wittToResidue_teichmuller_mul {V : PerfectCompleteValuation p O} (x : O) (w : WittVector p O) :
    wittToResidue V (WittVector.teichmuller p x * w) = Ideal.Quotient.mk (valuationMaximalIdeal V) x * wittToResidue V w := by
  rw [map_mul]; congr 1

section

variable {n : ℕ} {S : Type w} [CommRing S]

theorem vanishingLogCoordinateIdeal_eq_primeCoordinateIdeal (V : PerfectCompleteValuation p O) (C : StrictLogChart p n S) (τ₀ : Fin n → O) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinateIdeal V C τ₀ = PBasisCoefficients.primeCoordinateIdeal C (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinates V C τ₀) := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinateIdeal, PBasisCoefficients.primeCoordinateIdeal, Ideal.span_insert]

theorem stratumMapInjective (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.StratumMapInjective V n S := by
  classical
  intro C j τ₀ J hL hG f hf
  by_contra hcon
  push Not at hcon
  have := C.noeth
  set small := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinates V C τ₀ with hsmall
  set xI := PBasisCoefficients.primeCoordinateIdeal C small with hxI
  let Jbar : S →+* MvPowerSeries (Fin n) (O ⧸ valuationMaximalIdeal V) := (MvPowerSeries.map (wittToResidue V)).comp J
  have hJbar : ∀ s, Jbar s = MvPowerSeries.map (wittToResidue V) (J s) := fun _ => rfl
  have hcc : ∀ s, (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) (O ⧸ valuationMaximalIdeal V) →+* _) (Jbar s) = wittToResidue V (j s) := by
    intro s; rw [hJbar, MvPowerSeries.constantCoeff_map, hG.1 s]
  have hJt : ∀ i, Jbar (C.coord i) = MvPowerSeries.C (wittToResidue V (j (C.coord i))) +
      MvPowerSeries.C (wittToResidue V (j (C.logFactor i))) * MvPowerSeries.X i := by
    intro i; rw [hJbar, hG.2 i, ← MvPowerSeries.c_eq_algebraMap]
    simp [MvPowerSeries.map_C, MvPowerSeries.map_X]
  have hsm : ∀ i ∈ small, wittToResidue V (j (C.coord i)) = 0 ∧ C.logFactor i = C.coord i := by
    intro i hi
    rw [hsmall, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinates, Finset.mem_filter] at hi
    obtain ⟨w, -, hw⟩ := hL.1 i hi.1
    refine ⟨?_, by simp [StrictLogChart.logFactor, hi.1]⟩
    rw [hw, wittToResidue_teichmuller_mul, Ideal.Quotient.eq_zero_iff_mem.2 (mem_valuationMaximalIdeal.2 hi.2), zero_mul]
  have hJsm : ∀ i ∈ small, Jbar (C.coord i) = 0 := by
    intro i hi; rw [hJt, (hsm i hi).2, (hsm i hi).1]; simp
  have hbig : ∀ i, i ∉ small → wittToResidue V (j (C.logFactor i)) ≠ 0 := by
    intro i hi
    by_cases hx : i ∈ C.xs
    · have hν : C.logFactor i = C.coord i := by simp [StrictLogChart.logFactor, hx]
      obtain ⟨w, hwu, hw⟩ := hL.1 i hx
      have hτ : ¬ V.v (τ₀ i) < 1 := fun h => hi (by
        rw [hsmall, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinates, Finset.mem_filter]; exact ⟨hx, h⟩)
      rw [hν, hw, wittToResidue_teichmuller_mul]
      refine mul_ne_zero (fun h => hτ (mem_valuationMaximalIdeal.1 (Ideal.Quotient.eq_zero_iff_mem.1 h))) ?_
      exact (hwu.map (wittToResidue V)).ne_zero
    · have hν : C.logFactor i = 1 := by simp [StrictLogChart.logFactor, hx]
      rw [hν, map_one, map_one]; exact one_ne_zero
  have hJp : Jbar (p : S) = 0 := by
    rw [map_natCast, ← map_natCast (MvPowerSeries.C : O ⧸ valuationMaximalIdeal V →+* MvPowerSeries (Fin n) (O ⧸ valuationMaximalIdeal V)),
      CharP.cast_eq_zero, map_zero]
  have hle : xI ≤ RingHom.ker Jbar := by
    rw [hxI, PBasisCoefficients.primeCoordinateIdeal]
    refine sup_le ((Ideal.span_le).2 ?_) ((Ideal.span_le).2 ?_)
    · intro x hx
      rw [Set.mem_singleton_iff] at hx; subst hx
      exact RingHom.mem_ker.2 hJp
    · rintro _ ⟨i, hi, rfl⟩
      exact RingHom.mem_ker.2 (hJsm i hi)
  let Jb : S ⧸ xI →+* MvPowerSeries (Fin n) (O ⧸ valuationMaximalIdeal V) :=
    Ideal.Quotient.lift xI Jbar (fun a ha => RingHom.mem_ker.1 (hle ha))
  have hJb : ∀ s, Jb (Ideal.Quotient.mk xI s) = Jbar s := fun s => Ideal.Quotient.lift_mk _ _ _
  let jb : S ⧸ xI →+* O ⧸ valuationMaximalIdeal V :=
    (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) (O ⧸ valuationMaximalIdeal V) →+* _).comp Jb
  set zb := RingHom.ker jb with hzb
  obtain ⟨mm, ⟨e0⟩⟩ : ∃ mm, Nonempty (Fin mm ≃ {i // i ∉ small}) := ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  have hPB : PBasisCoefficients.IsPBasis p (fun q => Ideal.Quotient.mk xI (C.coord (e0 q))) :=
    (PBasisCoefficients.isPBasisOfRing_iff_isPBasis p _).1 (PBasisCoefficients.isPBasisOfRing_quotient_primeCoordinateIdeal C small e0)
  let e' : Fin mm → Fin n := fun q => (e0 q).1
  have he' : Function.Injective e' := fun q1 q2 h => e0.injective (Subtype.ext h)
  let a' : Fin mm → O ⧸ valuationMaximalIdeal V := fun q => wittToResidue V (j (C.coord (e' q)))
  let b' : Fin mm → O ⧸ valuationMaximalIdeal V := fun q => wittToResidue V (j (C.logFactor (e' q)))
  have hb' : ∀ q, b' q ≠ 0 := fun q => hbig _ (e0 q).2
  have hU : ∀ q, Jbar (C.coord (e' q)) =
      ((linearForm e' a' b' q : MvPolynomial (Fin n) (O ⧸ valuationMaximalIdeal V)) : MvPowerSeries (Fin n) (O ⧸ valuationMaximalIdeal V)) := by
    intro q; rw [hJt]; simp [linearForm, a', b']
  have hmono : ∀ α : Fin mm → Fin p, Jb (PBasisCoefficients.monomial (fun q => Ideal.Quotient.mk xI (C.coord (e0 q))) α) =
      (linearFormMonomial e' a' b' α : MvPowerSeries (Fin n) (O ⧸ valuationMaximalIdeal V)) := by
    intro α
    have hc : ∀ q : MvPolynomial (Fin n) (O ⧸ valuationMaximalIdeal V),
        (q : MvPowerSeries (Fin n) (O ⧸ valuationMaximalIdeal V)) = MvPolynomial.coeToMvPowerSeries.ringHom q := fun _ => rfl
    rw [hc, linearFormMonomial, map_prod]
    simp only [PBasisCoefficients.monomial, map_prod, map_pow, hJb]
    refine Finset.prod_congr rfl (fun q _ => ?_)
    rw [← hc]; exact congrArg (· ^ (α q : ℕ)) (hU q)
  have hstep : ∀ x : S ⧸ xI, Jb x = 0 → ∀ α, Jb (PBasisCoefficients.pBasisCoeff hPB x α) = 0 := by
    intro x hx α
    refine eq_zero_of_sum_pow_mul_linearFormMonomial_eq_zero he' (a := a') hb' (fun α => Jb (PBasisCoefficients.pBasisCoeff hPB x α)) ?_ α
    have h2 := congrArg Jb (PBasisCoefficients.eq_sum_pBasisCoeff_pow_mul_monomial hPB x)
    rw [hx, map_sum] at h2
    simp only [map_mul, map_pow, hmono] at h2
    exact h2.symm
  have hiter : ∀ N : ℕ, ∀ x : S ⧸ xI, Jb x = 0 → x ∈ zb ^ (p ^ N) := by
    intro N
    induction N with
    | zero =>
      intro x hx; rw [pow_zero, pow_one]
      exact RingHom.mem_ker.2 (by show (MvPowerSeries.constantCoeff : _ →+* O ⧸ valuationMaximalIdeal V) (Jb x) = 0; rw [hx, map_zero])
    | succ N ih =>
      intro x hx
      rw [PBasisCoefficients.eq_sum_pBasisCoeff_pow_mul_monomial hPB x]
      refine Ideal.sum_mem _ (fun α _ => Ideal.mul_mem_right _ _ ?_)
      rw [pow_succ, pow_mul]
      exact Ideal.pow_mem_pow (ih _ (hstep x hx α)) p
  have hF : Jb (Ideal.Quotient.mk xI f) = 0 := by
    rw [hJb]; ext I; rw [hJbar, MvPowerSeries.coeff_map, map_zero]; exact wittToResidue_eq_zero_iff.2 (hcon I)
  have hmem : Ideal.Quotient.mk xI f ∈ (⨅ i : ℕ, zb ^ i • (⊤ : Submodule (S ⧸ xI) (S ⧸ xI))) := by
    rw [Submodule.mem_iInf]; intro i
    rw [smul_eq_mul, ← Ideal.one_eq_top, mul_one]
    exact Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le (hiter i _ hF)
  obtain ⟨⟨r, hr⟩, hrF⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff zb _).1 hmem
  have h1r : (1 - r) * Ideal.Quotient.mk xI f = 0 := by
    have h3 : r * Ideal.Quotient.mk xI f = Ideal.Quotient.mk xI f := hrF
    rw [sub_mul, one_mul, h3, sub_self]
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (1 - r)
  apply hf s
  · intro hv
    have h0 : jb (1 - r) = 0 := by
      rw [← hs]
      show (MvPowerSeries.constantCoeff : _ →+* O ⧸ valuationMaximalIdeal V) (Jb (Ideal.Quotient.mk xI s)) = 0
      rw [hJb, hcc]; exact wittToResidue_eq_zero_iff.2 hv
    have h1 : (1 - r) + r ∈ zb := zb.add_mem (RingHom.mem_ker.2 h0) hr
    rw [sub_add_cancel, RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  · rw [vanishingLogCoordinateIdeal_eq_primeCoordinateIdeal, ← hsmall, ← hxI, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, hs]; exact h1r

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LinearFormMonomialValuation
