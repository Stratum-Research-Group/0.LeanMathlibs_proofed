import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.DerivationsAtZero.Representative
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.DerivationReduction

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω} {p : ℕ} {b : Ω}

theorem valuation_independent (hMin : KummerExtension.minimalPolynomial (k := k) w p) (hK : KummerExtension.IsKummer w p p K b) {y h₁ c₁ h₂ c₂ : Ω} {f₁ f₂ : K[X]}
    (R₁ : representative w p K b y h₁ c₁ f₁) (R₂ : representative w p K b y h₂ c₂ f₂) : valuation b h₁ c₁ f₁ = valuation b h₂ c₂ f₂ := by
  obtain ⟨f', R', hv⟩ := representative_change R₁ R₂.1
  have hm := hMin p K b hK h₂ c₂ R₂.1
  have hf : f' = f₂ :=
    unique_of_same (by rw [hm.1]; exact hm.2.2.2.1) R'.2.1 R₂.2.1 (R'.2.2.trans R₂.2.2.symm)
  rw [← hv, hf]

open Classical in
noncomputable def derivationAtZero (w : Valuation Ω ℝ≥0) (p : ℕ) (K : IntermediateField k Ω) (b y : Ω) : Ω :=
  if h : ∃ h c, ∃ f : K[X], representative w p K b y h c f then valuation b h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose else 0

theorem derivation_eq (hMin : KummerExtension.minimalPolynomial (k := k) w p) (hK : KummerExtension.IsKummer w p p K b) {y h c : Ω} {f : K[X]} (R : representative w p K b y h c f) :
    derivationAtZero w p K b y = valuation b h c f := by
  have hex : ∃ h c, ∃ f : K[X], representative w p K b y h c f := ⟨h, c, f, R⟩
  rw [derivationAtZero, dif_pos hex]
  exact valuation_independent hMin hK hex.choose_spec.choose_spec.choose_spec R

theorem element_mem {h c : Ω} (P : KummerExtension.IsKummerPair w K b h c) : (b - h) / c ∈ KummerExtension.extension K b :=
  div_mem (sub_mem ((le_sup_right : k⟮b⟯ ≤ KummerExtension.extension K b) (mem_adjoin_simple_self k b))
    ((le_sup_left : K ≤ KummerExtension.extension K b) P.1))
    ((le_sup_left : K ≤ KummerExtension.extension K b) P.2.1)

theorem valuation_mem {h c : Ω} (P : KummerExtension.IsKummerPair w K b h c) (f : K[X]) : valuation b h c f ∈ KummerExtension.extension K b :=
  div_mem (aeval_mem le_sup_left _ (element_mem P)) ((le_sup_left : K ≤ KummerExtension.extension K b) P.2.1)

theorem valuation_element_le {h c : Ω} (P : KummerExtension.IsKummerPair w K b h c) : w ((b - h) / c) ≤ 1 := by
  rw [map_div₀]
  exact div_le_one_of_le₀ P.2.2.2 zero_le

theorem coeffs_mul {f g : K[X]} (hf : HasIntegralCoeffs w f) (hg : HasIntegralCoeffs w g) : HasIntegralCoeffs w (f * g) := by
  have hsub : ∀ {q : K[X]}, HasIntegralCoeffs w q → (↑q.coeffs : Set K) ⊆ (IsAdmissibleExtension w K : Set K) := by
    intro q hq c hc
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 (Finset.mem_coe.1 hc)
    exact hq n
  have e1 : (f.toSubring (IsAdmissibleExtension w K) (hsub hf)).map (IsAdmissibleExtension w K).subtype = f :=
    map_toSubring f (IsAdmissibleExtension w K) (hsub hf)
  have e2 : (g.toSubring (IsAdmissibleExtension w K) (hsub hg)).map (IsAdmissibleExtension w K).subtype = g :=
    map_toSubring g (IsAdmissibleExtension w K) (hsub hg)
  intro i
  rw [← e1, ← e2, ← Polynomial.map_mul, coeff_map]
  exact ((f.toSubring (IsAdmissibleExtension w K) (hsub hf) * g.toSubring (IsAdmissibleExtension w K) (hsub hg)).coeff i).2

theorem leibniz_defect_eq (hMin : KummerExtension.minimalPolynomial (k := k) w p) (hK : KummerExtension.IsKummer w p p K b) {x y h c : Ω} {fx fy fxy : K[X]}
    (hx : HasIntegralCoeffs w fx) (hy : HasIntegralCoeffs w fy) (Rx : representative w p K b x h c fx) (Ry : representative w p K b y h c fy)
    (Rxy : representative w p K b (x * y) h c fxy) : IsInIdeal w p K b (derivationAtZero w p K b (x * y) - (x * derivationAtZero w p K b y + y * derivationAtZero w p K b x)) := by
  have P := Rx.1
  obtain ⟨hmin, hint, hmon, hdeg, hder, -⟩ := hMin p K b hK h c P
  set g : K[X] := KummerExtension.polynomial p ⟨b ^ p, hK.pow⟩ ⟨h, P.1⟩ ⟨c, P.2.1⟩ with hg
  set z : Ω := (b - h) / c with hz
  have hc0 : c ≠ 0 := P.2.2.1
  have hp1 : 1 ≤ p := hK.prime.one_lt.le
  have hgz : aeval z g = 0 := by rw [← hmin]; exact minpoly.aeval K z
  have hdiv : fx * fy %ₘ g + g * (fx * fy /ₘ g) = fx * fy := modByMonic_add_div _ _
  have hg1 : g ≠ 1 := fun h1 => by rw [h1, natDegree_one] at hdeg; omega
  have hR : (fx * fy %ₘ g).natDegree < p := by
    have := natDegree_modByMonic_lt (fx * fy) hmon hg1
    rwa [hdeg] at this
  have hRz : aeval z (fx * fy %ₘ g) = x * y := by
    have h1 := congrArg (aeval z) hdiv
    rw [map_add, map_mul, hgz, zero_mul, add_zero, map_mul, Rx.2.2, Ry.2.2] at h1
    exact h1
  have hRe : fx * fy %ₘ g = fxy :=
    unique_of_same (by rw [hmin]; exact hdeg) hR Rxy.2.1 (hRz.trans Rxy.2.2.symm)
  have hQ : w (aeval z (fx * fy /ₘ g)) ≤ 1 :=
    valuation_aeval_le_one (coeffs_divByMonic (coeffs_mul hx hy) hint hmon) (valuation_element_le P)
  have hxz : aeval z fx = x := Rx.2.2
  have hyz : aeval z fy = y := Ry.2.2
  have hD := congrArg (fun q => aeval z (derivative q)) hdiv
  simp only [derivative_mul, map_add, map_mul, hgz, zero_mul, add_zero, hRe, hxz, hyz, hder] at hD
  rw [derivation_eq hMin hK Rxy, derivation_eq hMin hK Rx, derivation_eq hMin hK Ry]
  refine ⟨h, c, P, ?_⟩
  have e : (valuation b h c fxy - (x * valuation b h c fy + y * valuation b h c fx)) * c ^ p =
      - ((p : Ω) * b ^ (p - 1) * aeval z (fx * fy /ₘ g)) := by
    have hfxy : aeval z (derivative fxy) = aeval z (derivative fx) * y + x * aeval z (derivative fy) -
        (p : Ω) * b ^ (p - 1) / c ^ (p - 1) * aeval z (fx * fy /ₘ g) := by
      rw [← hD]; ring
    unfold valuation
    rw [← hz, hfxy]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    field_simp
    ring
  rw [← map_pow, ← map_mul, e, Valuation.map_neg, map_mul, map_mul, map_pow]
  exact mul_le_of_le_one_right zero_le hQ

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.DerivationReduction
