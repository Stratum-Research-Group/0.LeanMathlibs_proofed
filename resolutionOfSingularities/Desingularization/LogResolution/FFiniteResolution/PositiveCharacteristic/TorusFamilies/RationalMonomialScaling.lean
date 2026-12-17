import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
def MonomialOverNormalizedChart (k : Type u) [Field k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (R S : Subalgebra k K),
  IsPoint R → IsPoint S → π R ⊆ R → (∀ f ∈ π R, f ∈ π S) → π S ⊆ spanIn S (π R) → IsLogRegular π R → ∀ E : Set K, E.Finite →
  (∀ e ∈ E, ∃ a ∈ monomials π R, ∃ b ∈ monomials π R, e = a / b) →
  S ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k ((R : Set K) ∪ E))) → IsMonomialLocalizationOver π R S

namespace RationalScaling
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

def CoeffsMem (R : Subalgebra k K) (P : MvPolynomial σ K) : Prop := ∀ d, P.coeff d ∈ R
theorem CoeffsMem.mul {R : Subalgebra k K} {P Q : MvPolynomial σ K} (hP : CoeffsMem R P) (hQ : CoeffsMem R Q) : CoeffsMem R (P * Q) := by
  classical
  intro d; rw [MvPolynomial.coeff_mul]; exact sum_mem fun x _ => mul_mem (hP _) (hQ _)
theorem CoeffsMem.add {R : Subalgebra k K} {P Q : MvPolynomial σ K} (hP : CoeffsMem R P) (hQ : CoeffsMem R Q) : CoeffsMem R (P + Q) := by
  intro d; rw [MvPolynomial.coeff_add_apply]; exact add_mem (hP _) (hQ _)
theorem CoeffsMem.c_of_mem {R : Subalgebra k K} {r : K} (hr : r ∈ R) : CoeffsMem R (MvPolynomial.C r : MvPolynomial σ K) := by
  classical
  intro d; rw [MvPolynomial.coeff_C]; split_ifs; exacts [hr, zero_mem _]
theorem CoeffsMem.one {R : Subalgebra k K} : CoeffsMem R (1 : MvPolynomial σ K) := CoeffsMem.c_of_mem (one_mem R)
theorem CoeffsMem.x_mem {R : Subalgebra k K} (i : σ) : CoeffsMem R (MvPolynomial.X i : MvPolynomial σ K) := by
  classical
  intro d; rw [MvPolynomial.coeff_X']; split_ifs; exacts [one_mem _, zero_mem _]

theorem isRationalModulo_zero_iff {R : Subalgebra k K} {F : MvPowerSeries σ K} : IsRationalModulo (R : Set K) 0 F ↔
    ∃ h P : MvPolynomial σ K, CoeffsMem R h ∧ CoeffsMem R P ∧ h.coeff 0 = 1 ∧ (h : MvPowerSeries σ K) * F = P := by
  constructor
  · rintro ⟨h, P, G, h1, h2, h3, -, h5⟩
    rw [map_zero, zero_mul, sub_eq_zero] at h5
    exact ⟨h, P, h1, h2, h3, h5⟩
  · rintro ⟨h, P, h1, h2, h3, h5⟩
    exact ⟨h, P, 0, h1, h2, h3, fun d => by rw [map_zero]; exact zero_mem R, by rw [h5, sub_self, mul_zero]⟩

theorem coeff_zero_mul (h h' : MvPolynomial σ K) : (h * h').coeff 0 = h.coeff 0 * h'.coeff 0 := by
  simp only [← MvPolynomial.constantCoeff_eq, map_mul]

variable {R : Subalgebra k K} {F G : MvPowerSeries σ K}
theorem of_coeffsMem {P : MvPolynomial σ K} (hP : CoeffsMem R P) : IsRationalModulo (R : Set K) 0 (P : MvPowerSeries σ K) :=
  isRationalModulo_zero_iff.2 ⟨1, P, CoeffsMem.one, hP, by simp, by simp⟩
theorem c_of_mem {r : K} (hr : r ∈ R) : IsRationalModulo (R : Set K) 0 (C r : MvPowerSeries σ K) := by
  simpa using of_coeffsMem (σ := σ) (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RationalScaling.CoeffsMem.c_of_mem hr)
theorem one : IsRationalModulo (R : Set K) 0 (1 : MvPowerSeries σ K) := by simpa using c_of_mem (σ := σ) (one_mem R)
theorem x_isRationalModulo (i : σ) : IsRationalModulo (R : Set K) 0 (X i : MvPowerSeries σ K) := by simpa using of_coeffsMem (R := R) (CoeffsMem.x_mem i)
theorem mul (hF : IsRationalModulo (R : Set K) 0 F) (hG : IsRationalModulo (R : Set K) 0 G) : IsRationalModulo (R : Set K) 0 (F * G) := by
  obtain ⟨h, P, a1, a2, a3, a4⟩ := isRationalModulo_zero_iff.1 hF
  obtain ⟨h', P', b1, b2, b3, b4⟩ := isRationalModulo_zero_iff.1 hG
  refine isRationalModulo_zero_iff.2 ⟨h * h', P * P', a1.mul b1, a2.mul b2, by rw [coeff_zero_mul, a3, b3, mul_one], ?_⟩
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← a4, ← b4]; ring
theorem add (hF : IsRationalModulo (R : Set K) 0 F) (hG : IsRationalModulo (R : Set K) 0 G) : IsRationalModulo (R : Set K) 0 (F + G) := by
  obtain ⟨h, P, a1, a2, a3, a4⟩ := isRationalModulo_zero_iff.1 hF
  obtain ⟨h', P', b1, b2, b3, b4⟩ := isRationalModulo_zero_iff.1 hG
  refine isRationalModulo_zero_iff.2 ⟨h * h', h' * P + h * P', a1.mul b1, (b1.mul a2).add (a1.mul b2), by rw [coeff_zero_mul, a3, b3, mul_one], ?_⟩
  rw [MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← a4, ← b4]; ring
theorem inv_of_constantCoeff_eq_one (hF : IsRationalModulo (R : Set K) 0 F) (h1 : constantCoeff F = 1) (hG : F * G = 1) : IsRationalModulo (R : Set K) 0 G := by
  obtain ⟨h, P, a1, a2, a3, a4⟩ := isRationalModulo_zero_iff.1 hF
  refine isRationalModulo_zero_iff.2 ⟨P, h, a2, a1, ?_, by rw [← a4, mul_assoc, hG, mul_one]⟩
  have := congrArg (coeff (0 : σ →₀ ℕ)) a4
  rw [MvPolynomial.coeff_coe, coeff_zero_eq_constantCoeff_apply, map_mul, h1, mul_one,
    ← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, a3] at this
  exact this.symm
theorem mono {S S' : Set K} (h : S ⊆ S') {t : K} (hF : IsRationalModulo S t F) : IsRationalModulo S' t F := by
  obtain ⟨a, P, G, h1, h2, h3, h4, h5⟩ := hF
  exact ⟨a, P, G, fun d => h (h1 d), fun d => h (h2 d), h3, fun d => h (h4 d), h5⟩

def ScalesRational (R : Subalgebra k K) (τ : K → MvPowerSeries σ K) (m : K) : Prop := m ≠ 0 ∧ IsRationalModulo (R : Set K) 0 (C m⁻¹ * τ m)
theorem ScalesRational.mul (τ : PowerSeriesHom k K σ) {a b : K} (ha : ScalesRational R τ a) (hb : ScalesRational R τ b) : ScalesRational R τ (a * b) := by
  refine ⟨mul_ne_zero ha.1 hb.1, ?_⟩
  have := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RationalScaling.mul ha.2 hb.2
  rwa [mul_mul_mul_comm, ← map_mul, ← map_mul, ← mul_inv] at this
theorem ScalesRational.inv (τ : PowerSeriesHom k K σ) (hτ : IsConstantCoeffSection τ) {a : K} (ha : ScalesRational R τ a) : ScalesRational R τ a⁻¹ := by
  refine ⟨inv_ne_zero ha.1, RationalScaling.inv_of_constantCoeff_eq_one ha.2 (by rw [map_mul, constantCoeff_C, hτ, inv_mul_cancel₀ ha.1]) ?_⟩
  rw [mul_mul_mul_comm, ← map_mul, ← map_mul, mul_inv_cancel₀ ha.1, mul_inv_cancel₀ (inv_ne_zero ha.1), map_one,
    map_one, one_mul]
theorem ScalesRational.div (τ : PowerSeriesHom k K σ) (hτ : IsConstantCoeffSection τ) {a b : K} (ha : ScalesRational R τ a) (hb : ScalesRational R τ b) : ScalesRational R τ (a / b) := by
  rw [div_eq_mul_inv]; exact ha.mul τ (hb.inv τ hτ)
theorem ScalesRational.one (τ : PowerSeriesHom k K σ) : ScalesRational R τ 1 := ⟨one_ne_zero, by simpa using Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RationalScaling.one⟩
theorem ScalesRational.of_eq_C {τ : K → MvPowerSeries σ K} {a : K} (h0 : a ≠ 0) (h : τ a = C a) : ScalesRational R τ a :=
  ⟨h0, by rw [h, ← map_mul, inv_mul_cancel₀ h0, map_one]; exact RationalScaling.one⟩
theorem ScalesRational.isRationalModulo_of_mem {τ : K → MvPowerSeries σ K} {a : K} (ha : ScalesRational R τ a) (haR : a ∈ R) : IsRationalModulo (R : Set K) 0 (τ a) := by
  have := RationalScaling.mul (c_of_mem haR) ha.2
  rwa [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha.1, map_one, one_mul] at this
theorem scalesRational_of_isUnitIn_div {τ : K → MvPowerSeries σ K} {m m' : K} (hu : IsUnitIn R (m / m')) (h : IsRationalModulo (R : Set K) 0 (C m'⁻¹ * τ m')) :
    ScalesRational R τ m' := ⟨fun h0 => hu.2.1 (by rw [h0, div_zero]), h⟩

theorem isUnitIn_mul {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩
theorem isUnitIn_inv {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ := ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩
theorem isUnitIn_mono {R' : Subalgebra k K} (h : R ≤ R') {a : K} (ha : IsUnitIn R a) : IsUnitIn R' a := ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem isPGenerating_of_adjoin_generators (hp : 1 < ringExpChar K) {τ : K → MvPowerSeries σ K} {Z : Set K}
    (hk : ∀ c : k, algebraMap k K c ∈ Z) (hZ : ∀ x ∈ Z, x ∈ powExpCharClosure R {f | f ∈ R ∧ IsRationalModulo (R : Set K) 0 (τ f)})
    (hR : ∀ f ∈ R, ∃ a ∈ Algebra.adjoin k Z, ∃ b ∈ Algebra.adjoin k Z, b⁻¹ ∈ R ∧ f = a / b) :
    IsPGenerating R {f | f ∈ R ∧ IsRationalModulo (R : Set K) 0 (τ f)} := by
  have hB : ∀ x ∈ Algebra.adjoin k Z, x ∈ powExpCharClosure R {f | f ∈ R ∧ IsRationalModulo (R : Set K) 0 (τ f)} := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hZ x hx
    | algebraMap c => exact hZ _ (hk c)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  refine ⟨hp, fun x hx => hx.1, fun f hf => ?_⟩
  obtain ⟨a, ha, b, hb, hi, rfl⟩ := hR f hf
  rw [div_eq_mul_inv]
  exact mul_mem (hB a ha) (inv_mem_powExpCharClosure hp (hB b hb) hi)

theorem isRationalAt_of_mem_powExpCharClosure (hp : 1 < ringExpChar K) (τ : PowerSeriesHom k K σ) (hτ : IsConstantCoeffSection τ) {π π' : IdealSheaf k K} {R₀ : Subalgebra k K}
    (hle : R₀ ≤ R) (h1 : ∀ x ∈ R₀, x ∈ powExpCharClosure R {f | f ∈ R ∧ IsRationalModulo (R : Set K) 0 (τ f)})
    (h2 : ∀ m ∈ monomials π R₀, ∃ m', IsUnitIn R₀ (m / m') ∧ IsRationalModulo (R : Set K) 0 (C m'⁻¹ * τ m'))
    (hM : IsMonomialLocalizationOver π R₀ R) (hπ : monomials π' R ⊆ monomials π R) : IsRationalAt π' R τ := by
  have key : ∀ n ∈ monomials π R₀, ∀ n' ∈ monomials π R₀, ∃ m', IsUnitIn R₀ (n / n' / m') ∧ ScalesRational R τ m' := by
    intro n hn n' hn'
    obtain ⟨a, ha, ha'⟩ := h2 n hn
    obtain ⟨b, hb, hb'⟩ := h2 n' hn'
    have sa := scalesRational_of_isUnitIn_div (isUnitIn_mono hle ha) ha'
    have sb := scalesRational_of_isUnitIn_div (isUnitIn_mono hle hb) hb'
    refine ⟨a / b, ?_, sa.div τ hτ sb⟩
    have e : n / n' / (a / b) = n / a * (n' / b)⁻¹ := by
      have := sa.1; have := sb.1; have := hn'.2.1; field_simp
    rw [e]; exact isUnitIn_mul ha (isUnitIn_inv hb)
  refine ⟨isPGenerating_of_adjoin_generators hp (fun c => Or.inl (R₀.algebraMap_mem c)) ?_ hM.1, fun m hm => ?_⟩
  · rintro x (hx | ⟨hxR, n, hn, n', hn', rfl⟩)
    · exact h1 x hx
    · obtain ⟨m', hu, hs⟩ := key n hn n' hn'
      have hm' : m' ∈ R := by
        have e : m' = n / n' * (n / n' / m')⁻¹ := by
          have := hs.1; have := hn.2.1; have := hn'.2.1; field_simp
        rw [e]; exact mul_mem hxR (hle hu.2.2)
      have e : n / n' = n / n' / m' * m' := (div_mul_cancel₀ _ hs.1).symm
      rw [e]; exact mul_mem (h1 _ hu.1) (mem_powExpCharClosure_of_mem ⟨hm', hs.isRationalModulo_of_mem hm'⟩)
  · obtain ⟨n, hn, n', hn', hu⟩ := hM.2 m (hπ hm)
    obtain ⟨m', hu', hs⟩ := key n hn n' hn'
    refine ⟨m', ?_, hs.2⟩
    have e : m / m' = m / (n / n') * (n / n' / m') := by
      have := hs.1; have := hn.2.1; have := hn'.2.1; field_simp
    rw [e]; exact isUnitIn_mul hu (isUnitIn_mono hle hu')

theorem isRationalAt_of_isMonomialLocalizationOver (τ : PowerSeriesHom k K σ) (hτ : IsConstantCoeffSection τ) {π π' : IdealSheaf k K} {R₀ : Subalgebra k K} (hle : R₀ ≤ R)
    (h : IsRationalAt π R₀ τ) (hM : IsMonomialLocalizationOver π R₀ R) (hπ : monomials π' R ⊆ monomials π R) : IsRationalAt π' R τ :=
  isRationalAt_of_mem_powExpCharClosure h.1.1 τ hτ hle
    (fun x hx => powExpCharClosure_mono hle
      (fun y (hy : y ∈ {f | f ∈ R₀ ∧ IsRationalModulo (R₀ : Set K) 0 (τ f)}) =>
        mem_powExpCharClosure_of_mem (show y ∈ {f | f ∈ R ∧ IsRationalModulo (R : Set K) 0 (τ f)}
          from ⟨hle hy.1, mono hle hy.2⟩)) (h.1.2.2 x hx))
    (fun m hm => by obtain ⟨m', a, b⟩ := h.2 m hm; exact ⟨m', a, mono hle b⟩) hM hπ

theorem isRationalAt_of_monomials_subset {π π' : IdealSheaf k K} {τ : K → MvPowerSeries σ K} (h : IsRationalAt π R τ) (hπ : monomials π' R ⊆ monomials π R) :
    IsRationalAt π' R τ := ⟨h.1, fun m hm => h.2 m (hπ hm)⟩
end RationalScaling
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
