import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.LogFactorCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WeightedFiltration
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.AdicCompleteDistinguishedQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity MvPowerSeries
universe u

theorem exists_extend_of_isAdicComplete {p : ℕ} {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {π : IdealSheaf Λ K} {U : PointSpace Λ K}
    (c : ZariskiChart p π U) {B : Type u} [CommRing B] (I : Ideal B) [IsAdicComplete I B]
    (g : c.A →+* B) (hπ : g (∏ i, c.xA i ^ c.C.α i) ∈ I) :
    ∃ ψ : (c.S ⧸ Ideal.span {c.C.definingEquation p}) →+* B, ∀ x : c.A, ψ (c.fch.ι x) = g x := by
  classical
  let xq : c.S ⧸ Ideal.span {c.C.definingEquation p} := Ideal.Quotient.mk _ c.C.monomial
  let f : ∀ n : ℕ, c.A →+* (c.S ⧸ Ideal.span {c.C.definingEquation p}) ⧸ Ideal.span {xq ^ n} :=
    fun n => (Ideal.Quotient.mk _).comp c.fch.ι
  have hf : ∀ n, Function.Surjective (f n) := by
    intro n z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, y, hxy⟩ := (c.fch.modπ n).1 s
    refine ⟨x, ?_⟩
    show Ideal.Quotient.mk _ (c.fch.ι x) = _
    rw [Ideal.Quotient.eq, ← neg_sub, hxy, map_mul, map_pow]
    exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  let g' : ∀ n : ℕ, c.A →+* B ⧸ I ^ n := fun n => (Ideal.Quotient.mk _).comp g
  have hker : ∀ n, RingHom.ker (f n) ≤ RingHom.ker (g' n) := by
    intro n x hx
    rw [RingHom.mem_ker] at hx ⊢
    have hx' := Ideal.Quotient.eq_zero_iff_mem.1 hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hx'
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hz := (c.fch.modπ n).2 x ⟨y, by
      show c.fch.ι x = _
      rw [← ha, map_mul, map_pow, mul_comm]⟩
    rw [Ideal.span_singleton_pow] at hz
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hz
    show Ideal.Quotient.mk _ (g x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hz, map_mul, map_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hπ n)
  let ψn : ∀ n : ℕ, (c.S ⧸ Ideal.span {c.C.definingEquation p}) →+* B ⧸ I ^ n :=
    fun n => ((f n).liftOfSurjective (hf n) ⟨g' n, hker n⟩).comp (Ideal.Quotient.mk _)
  have hψq : ∀ n (q : c.S ⧸ Ideal.span {c.C.definingEquation p}) (x : c.A),
      Ideal.Quotient.mk (Ideal.span {xq ^ n}) (c.fch.ι x) = Ideal.Quotient.mk _ q → ψn n q = g' n x := by
    intro n q x h
    show (f n).liftOfSurjective (hf n) ⟨g' n, hker n⟩ (Ideal.Quotient.mk _ q) = g' n x
    rw [← h]
    exact RingHom.liftOfSurjective_comp_apply (f n) (hf n) ⟨g' n, hker n⟩ x
  have hmono : ∀ {m n : ℕ} (_ : m ≤ n) (q : c.S ⧸ Ideal.span {c.C.definingEquation p}) (x : c.A),
      Ideal.Quotient.mk (Ideal.span {xq ^ n}) (c.fch.ι x) = Ideal.Quotient.mk _ q →
      Ideal.Quotient.mk (Ideal.span {xq ^ m}) (c.fch.ι x) = Ideal.Quotient.mk _ q := by
    intro m n hle q x h
    rw [Ideal.Quotient.eq] at h ⊢
    exact Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hle) h
  have hcompat : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorPow I hle).comp (ψn n) = ψn m := by
    intro m n hle
    refine RingHom.ext fun q => ?_
    obtain ⟨x, hx⟩ := hf n (Ideal.Quotient.mk _ q)
    rw [RingHom.comp_apply, hψq n q x hx, hψq m q x (hmono hle q x hx)]
    rfl
  refine ⟨IsAdicComplete.liftRingHom I ψn hcompat, fun x => ?_⟩
  rw [← sub_eq_zero]
  apply IsHausdorff.haus' (I := I)
  intro k
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
    IsAdicComplete.mk_liftRingHom, hψq k (c.fch.ι x) x rfl]
  rfl

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isAdicComplete_map_idealOfConstAndVars (V : PerfectCompleteValuation p O) {n : ℕ} (Φ : MvPowerSeries (Fin n) (WittVector p O))
    (hΦ : IsDistinguished V (constantCoeff Φ)) (d : O) (hd : d ≠ 0) (hd1 : V.v d < 1) :
    IsAdicComplete ((WeightedFiltrationFrobeniusLift.idealOfConstAndVars n (WittVector.teichmuller p d)).map (Ideal.Quotient.mk (Ideal.span {Φ})))
      (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ}) := by
  have hA : IsAdicComplete (Ideal.span {WittVector.teichmuller p d}) (WittVector p O) := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete V d hd hd1
  have hH := DistinguishedQuotientHausdorff.isHausdorff_map_quotient_span (WittVector.teichmuller p d) Φ (JacobianPolydiscComparison.TeichmullerMonomialUnits.mem_span_teichmuller_pow_pred_of_mul_mem V hΦ d hd)
  have hle : (WeightedFiltrationFrobeniusLift.idealOfConstAndVars n (WittVector.teichmuller p d)).map (Ideal.Quotient.mk (Ideal.span {Φ})) ≤
      Ideal.map (Ideal.Quotient.mk (Ideal.span {Φ})) (Ideal.span {C (WittVector.teichmuller p d)} ⊔
        RingHom.ker (constantCoeff (σ := Fin n) (R := WittVector p O))) :=
    Ideal.map_mono (Ideal.span_le.2 (by
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
      · exact Ideal.mem_sup_right (constantCoeff_X i)))
  refine { toIsHausdorff := ⟨fun x hx => hH.haus x fun k => (hx k).mono ?_⟩, toIsPrecomplete := ?_ }
  · exact Submodule.smul_mono_left (Ideal.pow_right_mono hle k)
  · exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrecompleteLifting.isPrecomplete_map_of_surjective _ Ideal.Quotient.mk_surjective _
      (WeightedFiltrationFrobeniusLift.isAdicComplete_idealOfConstAndVars _ hA).toIsPrecomplete

noncomputable def constantCoeffQuotientMap {n : ℕ} (Φ : MvPowerSeries (Fin n) (WittVector p O)) :
    (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ}) →+* WittVector p O ⧸ Ideal.span {constantCoeff Φ} :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp constantCoeff) fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem constantCoeffQuotientMap_mk {n : ℕ} (Φ g : MvPowerSeries (Fin n) (WittVector p O)) :
    constantCoeffQuotientMap Φ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ (constantCoeff g) := rfl

theorem exists_mk_eq_of_constantCoeffQuotientMap_eq {n : ℕ} {Φ : MvPowerSeries (Fin n) (WittVector p O)}
    {x : MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ}} {w : WittVector p O}
    (h : constantCoeffQuotientMap Φ x = Ideal.Quotient.mk _ w) : ∃ g, Ideal.Quotient.mk _ g = x ∧ constantCoeff g = w := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp ((constantCoeffQuotientMap_mk Φ g).symm.trans h))
  refine ⟨g - C t * Φ, ?_, by rw [map_sub, map_mul, constantCoeff_C, ht]; ring⟩
  rw [Ideal.Quotient.eq, show g - C t * Φ - g = -(C t) * Φ by ring]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem mem_idealOfConstAndVars_of_constantCoeff_eq_mul {n : ℕ} {g : MvPowerSeries (Fin n) (WittVector p O)} {q w : WittVector p O}
    (h : constantCoeff g = q * w) : g ∈ WeightedFiltrationFrobeniusLift.idealOfConstAndVars n q := by
  have h1 : g - C (q * w) ∈ WeightedFiltrationFrobeniusLift.idealOfVars n (WittVector p O) ^ 1 := WeightedFiltrationFrobeniusLift.mem_idealOfVars_pow_of_coeff_eq_zero fun e he => by
    have : e = 0 := by simpa [Finsupp.degree_eq_zero_iff] using he
    subst this; simp [h]
  rw [pow_one] at h1
  have : g = (g - C (q * w)) + C q * C w := by rw [← map_mul]; ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.span_mono (Set.subset_insert _ _) h1)
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))

theorem exists_map_monomial_eq_teichmuller_mul {V : PerfectCompleteValuation p O} {n : ℕ} {S : Type u} [CommRing S] {C' : StrictLogChart p n S} {j : S →+* WittVector p O}
    {τ : Fin n → O} (hL : IsLift V C' j τ) : ∃ w, j C'.monomial = WittVector.teichmuller p (∏ i, τ i ^ C'.α i) * w := by
  have : ∀ i, ∃ w, j (C'.coord i) ^ C'.α i = WittVector.teichmuller p (τ i ^ C'.α i) * w := fun i => by
    by_cases hi : i ∈ C'.xs
    · obtain ⟨w, -, hw⟩ := hL.1 i hi
      exact ⟨w ^ C'.α i, by rw [hw, mul_pow, map_pow]⟩
    · exact ⟨1, by rw [C'.α_zero i hi]; simp⟩
  choose w hw using this
  refine ⟨∏ i, w i, ?_⟩
  rw [StrictLogChart.monomial, map_prod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [map_pow]; exact hw i

theorem toQuotient_prod_pow_eq_mk_monomial {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : ZariskiChart p π U) :
    c.fch.ι (∏ i, c.xA i ^ c.C.α i) = Ideal.Quotient.mk _ c.C.monomial := by
  simp only [StrictLogChart.monomial, map_prod, map_pow, c.hx]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient
