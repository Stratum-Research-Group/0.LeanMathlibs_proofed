import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.BoundaryNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ZeroLocusAndClosedPoint
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.GenericTiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.UnramifiedRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.BoundaryLocus
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.one_mem_span_p_of_flat {n : ℕ} {S : Type u} [CommRing S] [Algebra (MvPolynomial (Fin n) ℤ) S]
    [Module.Flat (MvPolynomial (Fin n) ℤ) S] (i : Fin n) (s : S)
    (hs : ((p : ℕ) : MvPolynomial (Fin n) ℤ) • s + (-MvPolynomial.X i : MvPolynomial (Fin n) ℤ) • (1 : S) = 0) :
    (1 : S) ∈ Ideal.span {((p : ℕ) : S)} := by
  have hrel : ∑ k : Fin 2, (![((p : ℕ) : MvPolynomial (Fin n) ℤ), -MvPolynomial.X i] k) • (![s, 1] k) = 0 := by
    rw [Fin.sum_univ_two]
    exact hs
  obtain ⟨k, a, y, hx, hf⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := MvPolynomial (Fin n) ℤ) (M := S)
    (f := ![((p : ℕ) : MvPolynomial (Fin n) ℤ), -MvPolynomial.X i]) (x := ![s, 1]) hrel
  have hmem : ∀ j, a 1 j ∈ Ideal.span {((p : ℕ) : MvPolynomial (Fin n) ℤ)} := by
    intro j
    have hj := hf j
    rw [Fin.sum_univ_two] at hj
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hj
    have hm := congrArg (MvPolynomial.map (Int.castRingHom (ZMod p))) hj
    simp only [map_add, map_mul, map_neg, map_natCast, MvPolynomial.map_X, CharP.cast_eq_zero, zero_mul,
      zero_add, map_zero, neg_mul, neg_eq_zero] at hm
    have h0 : MvPolynomial.map (Int.castRingHom (ZMod p)) (a 1 j) = 0 :=
      (mul_eq_zero.1 hm).resolve_left (MvPolynomial.X_ne_zero i)
    have hk : a 1 j ∈ RingHom.ker (MvPolynomial.map (σ := Fin n) (Int.castRingHom (ZMod p))) := h0
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton] at hk
    simpa using hk
  have hx1 := hx 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hx1
  rw [hx1]
  refine Ideal.sum_mem _ fun j _ => ?_
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hmem j)
  rw [Algebra.smul_def, ← hb, map_mul, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.coordinate_mod_p_ne_zero {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (hdom : IsDomain (S ⧸ Ideal.span {((p : ℕ) : S)})) (i : Fin n) :
    Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord i) ≠ 0 := by
  intro h
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  letI := C.τ.toAlgebra
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  haveI : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S := C.eft
  haveI : Module.Flat (MvPolynomial (Fin n) ℤ) S := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.flat_of_formallySmooth_of_essFiniteType _ _
  have h1 : (1 : S) ∈ Ideal.span {((p : ℕ) : S)} := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.one_mem_span_p_of_flat (p := p) i s ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_natCast, map_neg, mul_one]
    have : algebraMap (MvPolynomial (Fin n) ℤ) S (MvPolynomial.X i) = C.coord i := rfl
    rw [this, ← hs, mul_comm]
    exact add_neg_cancel _
  have h2 : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) 1 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h1
  rw [map_one] at h2
  exact one_ne_zero h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.isTiltPoint_of_small_coordinate {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [IsDomain O] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ}
    {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) (hne : ∀ i ∈ C.xs, τ (C.coord i) ≠ 0) {l : Fin n}
    (hl : l ∈ C.xs) (hsm : Vp.v (τ (C.coord l)) < 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp C τ := by
  refine ⟨?_, ?_⟩
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    by_cases hi : i ∈ C.xs
    · exact pow_ne_zero _ (hne i hi)
    · rw [C.α_zero i hi, pow_zero]
      exact one_ne_zero
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    have h1 : ∏ i ∈ Finset.univ.erase l, Vp.v (τ (C.coord i) ^ C.α i) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => zero_le) fun i _ => by
        rw [map_pow]
        exact pow_le_one₀ zero_le (Vp.le_one _)
    have hα : C.α l ≠ 0 := by have := C.α_pos l hl; omega
    calc Vp.v (τ (C.coord l) ^ C.α l) * ∏ i ∈ Finset.univ.erase l, Vp.v (τ (C.coord i) ^ C.α i)
        ≤ Vp.v (τ (C.coord l) ^ C.α l) := mul_le_of_le_one_right zero_le h1
      _ ≤ Vp.v (τ (C.coord l)) := by
        rw [map_pow]
        exact pow_le_of_le_one zero_le (Vp.le_one _) hα
      _ < 1 := hsm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.valuation_lt_one_of_mem_maximal {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {M : Ideal O}
    (hM : M.IsMaximal) {a : O} (ha : a ∈ M) : Vp.v a < 1 := by
  refine lt_of_le_of_ne (Vp.le_one a) fun h => hM.ne_top ?_
  have hd : a ∣ 1 := Vp.dvd_of_le 1 a (by rw [map_one, h])
  exact Ideal.eq_top_of_isUnit_mem _ ha (isUnit_of_dvd_one hd)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.boundaryNorm_eq_one {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Y : Scheme.{u}}
    (ρ : Spec (CommRingCat.of O) ⟶ Y) (I : Y.IdealSheafData)
    (hc : ∀ x, IsClosed ({x} : Set (Spec (CommRingCat.of O))) → ρ.base x ∉ I.support) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp ρ I = 1 := by
  have hall : ∀ x : Spec (CommRingCat.of O), ρ.base x ∉ I.support := by
    intro x hx
    obtain ⟨M, hM, hxM⟩ := Ideal.exists_le_maximal x.asIdeal x.isPrime.ne_top
    let m : Spec (CommRingCat.of O) := ⟨M, hM.isPrime⟩
    have hm : IsClosed ({m} : Set (Spec (CommRingCat.of O))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal m).mpr hM
    have hsp : x ⤳ m := (PrimeSpectrum.le_iff_specializes x m).mp hxM
    exact hc m hm ((hsp.map ρ.base.hom.continuous).mem_closed I.support.isClosed hx)
  have htop : I.comap ρ = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
    apply TopologicalSpace.Closeds.ext
    rw [TopologicalSpace.Closeds.coe_bot]
    exact Set.eq_empty_iff_forall_notMem.2 fun x hx => hall x hx
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp ρ I = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (𝟙 _) (I.comap ρ) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.idealNormAt_comap, Category.id_comp]
  rw [e, htop, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.idealNormAt_top]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.boundaryLocus (p : ℕ) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p S) :=
  PrimeSpectrum.zeroLocus {Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (∏ i ∈ C.xs, C.coord i)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.mem_boundaryLocus {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p S) :
    y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.boundaryLocus p C ↔ Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (∏ i ∈ C.xs, C.coord i) ∈ y.asIdeal :=
  (PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.isClosed_boundaryLocus {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.boundaryLocus p C) :=
  PrimeSpectrum.isClosed_zeroLocus _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.isNowhereDense_boundaryLocus {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (hdom : IsDomain (S ⧸ Ideal.span {((p : ℕ) : S)})) : IsNowhereDense (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.boundaryLocus p C) := by
  have hne : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (∏ i ∈ C.xs, C.coord i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.coordinate_mod_p_ne_zero C hdom i
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isNowhereDense_zeroLocus_of_flat (RingHom.id (S ⧸ Ideal.span {((p : ℕ) : S)})) (RingHom.Flat.id _) _ hne

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.BoundaryLocus
