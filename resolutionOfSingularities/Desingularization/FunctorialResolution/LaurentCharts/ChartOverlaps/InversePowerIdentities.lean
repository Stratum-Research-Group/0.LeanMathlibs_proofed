import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.DegreeZeroSaturation
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.Saturation
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.SecondChartDirection
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.InversePowerIdentities
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturated_mul {L : Type*} [CommRing L] {R₀ : Type*} [CommSemiring R₀] [Algebra R₀ L] {R : Subalgebra R₀ L}
    {g g' x : L} (hg' : g' ∈ R) (h : ∃ M : ℕ, g ^ M * x ∈ R) : ∃ M : ℕ, (g * g') ^ M * x ∈ R := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, ?_⟩
  rw [mul_pow, mul_comm (g ^ M), mul_assoc]
  exact R.mul_mem (R.pow_mem hg' M) hM

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.zpow_mem_of_inv_mem {K : Type*} [Field K] {R₀ : Type*} [CommSemiring R₀] [Algebra R₀ K] {P : Subalgebra R₀ K}
    {u : K} (hu : u ∈ P) (hu' : u⁻¹ ∈ P) (m : ℤ) : u ^ m ∈ P := by
  rcases m with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact P.pow_mem hu n
  · rw [zpow_negSucc, ← inv_pow]
    exact P.pow_mem hu' _

section

variable {K : Type*} [Field K]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.inv_mul_inv_eq (a b : K) : (a * b⁻¹)⁻¹ = b * a⁻¹ := by
  rw [mul_inv, inv_inv, mul_comm]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.inv_pow_mul_pow_mul_cancel (g x : K) (M : ℕ) (hg : g ≠ 0) : g⁻¹ ^ M * (g ^ M * x) = x := by
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hg, one_pow, one_mul]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mul_pow_mul_inv_eq_pow_succ' (g Z : K) (M : ℕ) (hZ : Z ≠ 0) : g * (g ^ M * Z) * Z⁻¹ = g ^ (M + 1) := by
  field_simp
  ring

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mul_pow_mul_inv_eq_pow_succ (a h' : K) (M : ℕ) (hh : h' ≠ 0) : a * (a ^ M * h') * h'⁻¹ = a ^ (M + 1) := by
  field_simp
  ring

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.inv_pow_mul_identity (g Z h' : K) (Mζ Mh : ℕ) : (g * (g ^ Mζ * Z) * ((g * (g ^ Mζ * Z)) ^ Mh * h'))⁻¹ =
    g⁻¹ * (g⁻¹ ^ Mζ * Z⁻¹) * ((g⁻¹ * (g⁻¹ ^ Mζ * Z⁻¹)) ^ Mh * h'⁻¹) := by
  simp only [mul_inv, inv_pow, mul_pow]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mul_pow_mul_comm {R : Type*} [CommRing R] (x y z : R) (M : ℕ) : (x * y) ^ M * z = y ^ M * (x ^ M * z) := by
  ring

end

section

variable {K : Type*} [Field K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mul_monomialInverse_eq_factorization (g' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) {cn cn' : K} (hcn : cn ≠ 0) (hcn' : cn' ≠ 0) (nn nn' : Fin r → ℤ) {l : Fin r → K}
    (hPi : ∏ D, (l D)⁻¹ ^ (-((nn' + -nn) D)) ≠ 0) :
    g' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn' nn' = (g' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn nn) * (single nn' cn' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn nn) *
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist (fun D => (l D)⁻¹) (nn' + -nn) *
      (single 0 ((cn' * cn⁻¹) ^ 2 * ∏ D, (l D)⁻¹ ^ (-((nn' + -nn) D)))⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist, single_mul_single, mul_assoc]
  congr 1
  congr 1
  · abel
  · generalize hP : ∏ D, (l D)⁻¹ ^ (-((nn' + -nn) D)) = P at hPi ⊢
    field_simp

end

section

variable {A : Type u} [CommRing A] [IsDomain A] {k : Type u} [Field k] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_degreeZero_of_single_zero_mem {C3 : Subalgebra A (FractionRing A)} {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    (hC3 : (fun x => single 0 x) '' (C3 : Set (FractionRing A)) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)))
    {z : FractionRing A} (hz : (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ S) : z ∈ C3 := by
  have h0 : (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ S ⊓ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k (FractionRing A) r :=
    Algebra.mem_inf.mpr ⟨hz, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants z⟩
  have h1 : (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := h0
  rw [← hC3] at h1
  obtain ⟨c, hc, hce⟩ := h1
  have hce' : (single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 z := hce
  have h2 := congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => f.coeff 0) hce'
  have hcz : c = z := by simpa only [coeff_single, Finsupp.single_eq_same] using h2
  rw [← hcz]
  exact hc

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_of_mem_degreeZero {C3 : Subalgebra A (FractionRing A)} {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    (hC3 : (fun x => single 0 x) '' (C3 : Set (FractionRing A)) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)))
    {z : FractionRing A} (hz : z ∈ C3) : (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ S := by
  have h1 : (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (fun x => single 0 x) '' (C3 : Set (FractionRing A)) :=
    ⟨z, hz, rfl⟩
  rw [hC3] at h1
  have h2 : (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ S ⊓ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k (FractionRing A) r := h1
  exact (Algebra.mem_inf.mp h2).1

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.span_mul_monomialInverse_mem {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    {Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {cn : FractionRing A} {nn : Fin r → ℤ} :
    ∀ g ∈ Submodule.span Y Gn, g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn nn ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn cn nn := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem y hy => exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mul_monomialInverse_mem_normalizedGradedBlowup Y cn nn hy
  | zero =>
    rw [zero_mul]
    exact Subalgebra.zero_mem _
  | add a b _ _ ha hb =>
    rw [add_mul]
    exact Subalgebra.add_mem _ ha hb
  | smul a y _ hy =>
    show (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * y * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn nn ∈ _
    rw [mul_assoc]
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.le_normalizedGradedBlowup Y Gn cn nn a.2) hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.overlap_side (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) {C3 : Subalgebra A (FractionRing A)} {O O' : Subalgebra k (FractionRing A)}
    {l l' : Fin r → FractionRing A} {Gn Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {cn cn' : FractionRing A}
    {nn nn' : Fin r → ℤ} (hl : ∀ D, l D ≠ 0)
    (hspan : Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn =
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l))))
    (hspan' : Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' =
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l'))))
    (hnn' : (single nn' cn' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Gn')
    (hC3 : (fun x => single 0 x) '' (C3 : Set (FractionRing A)) =
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)))
    {γ : FractionRing A} (hΓ : (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)
    (hY : ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l', ∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ M * y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) :
    (∀ g' ∈ Gn', ∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ M * (g' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn nn) ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) ∧
    (∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ M * (single nn' cn' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn nn) ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) ∧
    ∃ M : ℕ, γ ^ M * ((cn' * cn⁻¹) ^ 2 * ∏ D, (l D)⁻¹ ^ (-((nn' + -nn) D))) ∈ C3 := by
  have ha : ∀ g' ∈ Gn', ∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ M * (g' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn nn) ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn := by
    intro g' hg'
    have h1 : g' ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' := Submodule.subset_span hg'
    rw [hspan'] at h1
    have hs : ∀ x ∈ Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')), ∃ M : ℕ,
        (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ M * x ∈
          Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l))) := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      obtain ⟨Ma, hMa⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.normalizingSet_saturated C hΓ hY ha
      obtain ⟨Mb, hMb⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.normalizingSet_saturated C hΓ hY hb
      refine ⟨Ma + Mb, Submodule.subset_span ⟨_, hMa, _, hMb, ?_⟩⟩
      simp only
      ring
    obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_pow_mul_mem_span_of_mem_span hΓ hY hs h1
    rw [← hspan] at hM
    exact ⟨M, by rw [← mul_assoc]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.span_mul_monomialInverse_mem _ hM⟩
  have hb := ha _ hnn'
  refine ⟨ha, hb, ?_⟩
  obtain ⟨M, hM⟩ := hb
  have htp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist (fun D => (l D)⁻¹) (nn' + -nn) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.le_normalizedGradedBlowup _ Gn cn nn (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_mem (fun D => inv_ne_zero (hl D)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)
      (fun D => ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.squareMonomial_mem_normalizedLaurentChart O l D, by simp only [inv_inv]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.inverseSquareMonomial_mem_normalizedLaurentChart O l D⟩) _)
  have e : ((single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ M * (single nn' cn' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn nn)) ^ 2 *
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist (fun D => (l D)⁻¹) (nn' + -nn) =
      single 0 (γ ^ (2 * M) * ((cn' * cn⁻¹) ^ 2 * ∏ D, (l D)⁻¹ ^ (-((nn' + -nn) D)))) := by
    simp only [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist, pow_two, single_mul_single]
    congr 1
    · abel
    · ring
  exact ⟨2 * M, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_degreeZero_of_single_zero_mem hC3 (by rw [← e]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hM 2) htp)⟩

end

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.InversePowerIdentities
