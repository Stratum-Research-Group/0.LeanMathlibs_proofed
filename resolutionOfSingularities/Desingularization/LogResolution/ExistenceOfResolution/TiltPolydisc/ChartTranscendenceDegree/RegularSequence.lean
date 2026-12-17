import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.NoetherianAndFlat
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Regular.Flat
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.RegularSequence
section
open RingTheory.Sequence
open scoped Pointwise

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.exists_coord_mem_of_boundaryMonomial_mem {n : ℕ} {T : Type*} [CommRing T] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n T) (r : Ideal T) [r.IsPrime]
    (hx : (∏ i, C.coord i ^ C.α i) ∈ r) : ∃ l, 1 ≤ C.α l ∧ C.coord l ∈ r := by
  obtain ⟨l, -, hl⟩ := Ideal.IsPrime.prod_mem_iff.mp hx
  refine ⟨l, ?_, Ideal.IsPrime.mem_of_pow_mem ‹_› _ hl⟩
  by_contra h
  have h0 : C.α l = 0 := by omega
  rw [h0, pow_zero] at hl
  exact Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one _).mpr hl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.isWeaklyRegular_X_p {n : ℕ} (l : Fin n) (p : ℕ) [hp : Fact p.Prime] :
    IsWeaklyRegular (MvPolynomial (Fin n) ℤ) [MvPolynomial.X l, MvPolynomial.C (p : ℤ)] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_cons_iff]
  refine ⟨fun a b h => mul_left_cancel₀ (MvPolynomial.X_ne_zero l) h, ?_, IsWeaklyRegular.nil _ _⟩
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro x hx
  rw [Submodule.mem_smul_pointwise_iff_exists] at hx ⊢
  obtain ⟨y, -, hy⟩ := hx
  have hd : MvPolynomial.X l ∣ MvPolynomial.C (p : ℤ) * x :=
    ⟨y, by rw [smul_eq_mul, smul_eq_mul] at hy; exact hy.symm⟩
  rcases (MvPolynomial.X_prime (σ := Fin n) (R := ℤ) (i := l)).dvd_or_dvd hd with h | ⟨z, hz⟩
  · exfalso
    obtain ⟨w, hw⟩ := h
    have := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : ℤ))) hw
    simp at this
    exact hp.out.ne_zero (by exact_mod_cast this)
  · exact ⟨z, Submodule.mem_top, by rw [hz, smul_eq_mul]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.exists_boundaryMonomial_eq_coord_mul {n : ℕ} {T : Type*} [CommRing T] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n T) (l : Fin n) (hl : 1 ≤ C.α l) :
    ∃ w : T, (∏ i, C.coord i ^ C.α i) = C.coord l * w := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  obtain ⟨k, hk⟩ : ∃ k, C.α l = k + 1 := ⟨C.α l - 1, by omega⟩
  exact ⟨C.coord l ^ k * ∏ i ∈ Finset.univ.erase l, C.coord i ^ C.α i, by rw [hk, pow_succ']; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.exists_mul_eq_zero_of_equation_mul {Λ : Type*} [CommRing Λ] (M : Submonoid ℤ) [IsLocalization M Λ] {n : ℕ} {T : Type*}
    [CommRing T] [Algebra Λ T] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n T) (hft : (algebraMap Λ T).FiniteType) (p : ℕ) [Fact p.Prime]
    (r : Ideal T) [r.IsPrime] (hx : (∏ i, C.coord i ^ C.α i) ∈ r) (y : T)
    (h : ∃ m ∉ r, m * (C.equation p * y) = 0) : ∃ m ∉ r, m * y = 0 := by
  obtain ⟨l, hl1, hlr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.exists_coord_mem_of_boundaryMonomial_mem C r hx
  obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.exists_boundaryMonomial_eq_coord_mul C l hl1
  letI : Algebra (MvPolynomial (Fin n) ℤ) T := C.τ.toAlgebra
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.flat_coordinates M C hft
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.isNoetherianRing_of_finiteType M hft
  haveI : IsNoetherianRing (Localization.AtPrime r) :=
    IsLocalization.isNoetherianRing r.primeCompl _ inferInstance
  have hreg := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.isWeaklyRegular_X_p l p).of_flat (S := Localization.AtPrime r)
  simp only [List.map_cons, List.map_nil, isWeaklyRegular_cons_iff] at hreg
  obtain ⟨hX, hP, -⟩ := hreg
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hP
  have hxe : algebraMap (MvPolynomial (Fin n) ℤ) (Localization.AtPrime r) (MvPolynomial.X l) =
      algebraMap T (Localization.AtPrime r) (C.coord l) := by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) ℤ) T]; rfl
  have hpe : algebraMap (MvPolynomial (Fin n) ℤ) (Localization.AtPrime r) (MvPolynomial.C (p : ℤ)) =
      (p : Localization.AtPrime r) := by
    rw [show (MvPolynomial.C (p : ℤ) : MvPolynomial (Fin n) ℤ) = (p : MvPolynomial (Fin n) ℤ) by simp,
      map_natCast]
  rw [hxe] at hX hP
  rw [hpe] at hP
  set x := algebraMap T (Localization.AtPrime r) (C.coord l) with hxdef
  set f := algebraMap T (Localization.AtPrime r) (C.equation p) with hfdef
  have hf : f = (p : Localization.AtPrime r) - x * algebraMap T _ (w * C.g) := by
    rw [hfdef, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, hw, map_sub, map_natCast, map_mul, map_mul, map_mul, hxdef]; ring
  have key : ∀ k : ℕ, ∀ a, f * a = 0 → x ^ k ∣ a := by
    intro k
    induction k with
    | zero => intro a _; exact one_dvd a
    | succ k ih =>
      intro a ha
      have h1 : (p : Localization.AtPrime r) • a ∈ x • (⊤ : Submodule (Localization.AtPrime r) _) := by
        rw [Submodule.mem_smul_pointwise_iff_exists]
        refine ⟨algebraMap T _ (w * C.g) * a, Submodule.mem_top, ?_⟩
        rw [hf] at ha
        rw [smul_eq_mul, smul_eq_mul]
        linear_combination (-1 : Localization.AtPrime r) * ha
      obtain ⟨b, -, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hP a h1)
      rw [smul_eq_mul] at hb
      have hfb : f * b = 0 := by
        apply hX
        simp only [smul_eq_mul, mul_zero]
        rw [← ha, ← hb]; ring
      obtain ⟨c, hc⟩ := ih b hfb
      exact ⟨c, by rw [← hb, hc]; ring⟩
  have hne : Ideal.span {x} ≠ ⊤ := by
    intro htop
    have : x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime r) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ r _).mpr hlr
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp
      (htop ▸ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr this))))
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {x}) hne
  obtain ⟨m, hm, hmy⟩ := h
  have hy0 : algebraMap T (Localization.AtPrime r) y = 0 := by
    have hu : IsUnit (algebraMap T (Localization.AtPrime r) m) :=
      IsLocalization.map_units (M := r.primeCompl) _ ⟨m, hm⟩
    have h2 : f * algebraMap T (Localization.AtPrime r) y = 0 := by
      have := congrArg (algebraMap T (Localization.AtPrime r)) hmy
      rw [map_mul, map_mul, map_zero] at this
      exact (hu.mul_right_eq_zero).mp this
    have hmem : algebraMap T (Localization.AtPrime r) y ∈ ⨅ k : ℕ, Ideal.span {x} ^ k := by
      rw [Ideal.mem_iInf]
      intro k
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact key k _ h2
    rw [hbot] at hmem
    exact hmem
  obtain ⟨⟨m', hm'⟩, hm'y⟩ := (IsLocalization.map_eq_zero_iff r.primeCompl _ y).mp hy0
  exact ⟨m', hm', hm'y⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.RegularSequence
