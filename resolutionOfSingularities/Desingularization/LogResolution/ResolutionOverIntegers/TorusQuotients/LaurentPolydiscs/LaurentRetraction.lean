import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.GradedCoeffGroups
open AddMonoidAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin

variable {l : ℕ} {κ : Type*} [Field κ] (C : GradedCoeffGroups κ l)

def IsDegreeDifference (d : Fin l →₀ ℤ) (w : (Fin l →₀ ℤ) × (Fin l →₀ ℤ) × κ × κ) : Prop :=
  w.2.2.1 ∈ C.A w.1 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2 ∈ C.A w.2.1 ∧ w.2.2.2 ≠ 0 ∧ d = w.1 - w.2.1

open Classical in
noncomputable def degreeRatio (d : Fin l →₀ ℤ) : κ := if h : ∃ w, IsDegreeDifference C d w then h.choose.2.2.1 / h.choose.2.2.2 else 1

theorem exists_isDegreeDifference_and_degreeRatio_eq {d : Fin l →₀ ℤ} (h : ∃ w, IsDegreeDifference C d w) : ∃ w, IsDegreeDifference C d w ∧ degreeRatio C d = w.2.2.1 / w.2.2.2 :=
  ⟨h.choose, h.choose_spec, by rw [degreeRatio, dif_pos h]⟩

theorem degreeRatio_ne_zero (d : Fin l →₀ ℤ) : degreeRatio C d ≠ 0 := by
  unfold degreeRatio
  split_ifs with h
  · exact div_ne_zero h.choose_spec.2.1 h.choose_spec.2.2.2.1
  · exact one_ne_zero

structure IsRatioSubfieldProjection (φ : κ → κ) : Prop where
  add : ∀ x y, φ (x + y) = φ x + φ y
  smul : ∀ k ∈ ratioSubfield C, ∀ x, φ (k * x) = k * φ x
  mem : ∀ x, φ x ∈ ratioSubfield C
  apply_of_mem : ∀ k ∈ ratioSubfield C, φ k = k

variable {C} {φ : κ → κ} (hφ : IsRatioSubfieldProjection C φ)
include hφ

theorem IsRatioSubfieldProjection.map_zero : φ 0 = 0 := by
  have h := hφ.add 0 0
  rw [add_zero] at h
  calc φ 0 = φ 0 + φ 0 - φ 0 := by ring
    _ = 0 := by rw [← h, sub_self]

omit hφ in
variable (C φ) in
open Classical in
noncomputable def homogeneousProjection (d : Fin l →₀ ℤ) (x : κ) : κ := if ∃ w, IsDegreeDifference C d w then degreeRatio C d * φ (x / degreeRatio C d) else 0

theorem homogeneousProjection_add (d : Fin l →₀ ℤ) (x y : κ) : homogeneousProjection C φ d (x + y) = homogeneousProjection C φ d x + homogeneousProjection C φ d y := by
  unfold homogeneousProjection
  split_ifs
  · rw [add_div, hφ.add, mul_add]
  · simp

theorem homogeneousProjection_zero (d : Fin l →₀ ℤ) : homogeneousProjection C φ d 0 = 0 := by
  unfold homogeneousProjection
  split_ifs <;> simp [hφ.map_zero]

omit hφ in
theorem exists_isDegreeDifference_add_iff {d e : Fin l →₀ ℤ} {μ : κ} (hμ : μ ∈ C.A e) (hμ0 : μ ≠ 0) :
    (∃ w, IsDegreeDifference C (d + e) w) ↔ ∃ w, IsDegreeDifference C d w := by
  constructor
  · rintro ⟨⟨f₁, f₂, a, b⟩, ha, ha0, hb, hb0, hd⟩
    refine ⟨⟨f₁, f₂ + e, a, b * μ⟩, ha, ha0, C.mul _ _ _ _ hb hμ, mul_ne_zero hb0 hμ0, ?_⟩
    simp only at hd ⊢
    calc d = (d + e) - e := by abel
      _ = f₁ - f₂ - e := by rw [hd]
      _ = _ := by abel
  · rintro ⟨⟨d₁, d₂, a, b⟩, ha, ha0, hb, hb0, hd⟩
    refine ⟨⟨d₁ + e, d₂, a * μ, b⟩, C.mul _ _ _ _ ha hμ, mul_ne_zero ha0 hμ0, hb, hb0, ?_⟩
    simp only at hd ⊢
    rw [hd]
    abel

theorem homogeneousProjection_add_mul_of_mem_coeffSet {d e : Fin l →₀ ℤ} {μ : κ} (hμ : μ ∈ C.A e) (x : κ) :
    homogeneousProjection C φ (d + e) (x * μ) = homogeneousProjection C φ d x * μ := by
  by_cases hμ0 : μ = 0
  · subst hμ0
    rw [mul_zero, mul_zero, homogeneousProjection_zero hφ]
  have hh := exists_isDegreeDifference_add_iff (d := d) hμ hμ0
  unfold homogeneousProjection
  by_cases hd : ∃ w, IsDegreeDifference C d w
  · have hde := hh.mpr hd
    rw [if_pos hde, if_pos hd]
    obtain ⟨⟨d₁, d₂, a, b⟩, ⟨ha, ha0, hb, hb0, hdd⟩, hl⟩ := exists_isDegreeDifference_and_degreeRatio_eq C hd
    obtain ⟨⟨f₁, f₂, a', b'⟩, ⟨ha', ha0', hb', hb0', hdd'⟩, hl'⟩ := exists_isDegreeDifference_and_degreeRatio_eq C hde
    simp only at hdd hdd' hl hl' ha ha0 hb hb0 ha' ha0' hb' hb0'
    have hdeg : e + d₁ + f₂ = d₂ + f₁ := by
      calc e + d₁ + f₂ = (d₁ - d₂ + e) + d₂ + f₂ := by abel
        _ = (f₁ - f₂) + d₂ + f₂ := by rw [← hdd, hdd']
        _ = d₂ + f₁ := by abel
    have hk : μ * a * b' / (b * a') ∈ ratioSubfield C :=
      div_mem_ratioSubfield C (e := d₂ + f₁) (by rw [← hdeg]; exact C.mul _ _ _ _ (C.mul _ _ _ _ hμ ha) hb')
        (C.mul _ _ _ _ hb ha') (mul_ne_zero hb0 ha0')
    have hx : x * μ / degreeRatio C (d + e) = (μ * a * b' / (b * a')) * (x / degreeRatio C d) := by
      rw [hl, hl']
      field_simp
    rw [hx, hφ.smul _ hk, hl, hl']
    field_simp
  · rw [if_neg (mt hh.mp hd), if_neg hd, zero_mul]

omit hφ in
variable (C) in
def IsNonzeroCoeffMonomial (h : LaurentPolynomialRing κ l) : Prop := ∃ d μ, μ ∈ C.A d ∧ μ ≠ 0 ∧ h = single d μ

omit hφ in
theorem isNonzeroCoeffMonomial_one : IsNonzeroCoeffMonomial C 1 := ⟨0, 1, C.one, one_ne_zero, AddMonoidAlgebra.one_def⟩

omit hφ in
theorem isNonzeroCoeffMonomial_mul {h h' : LaurentPolynomialRing κ l} (hh : IsNonzeroCoeffMonomial C h) (hh' : IsNonzeroCoeffMonomial C h') : IsNonzeroCoeffMonomial C (h * h') := by
  obtain ⟨d, μ, h1, h2, rfl⟩ := hh
  obtain ⟨d', μ', h1', h2', rfl⟩ := hh'
  exact ⟨d + d', μ * μ', C.mul _ _ _ _ h1 h1', mul_ne_zero h2 h2', single_mul_single _ _ _ _⟩

omit hφ in
theorem coeffsMem_of_isNonzeroCoeffMonomial {h : LaurentPolynomialRing κ l} (hh : IsNonzeroCoeffMonomial C h) : CoeffsMem C h := by
  obtain ⟨d, μ, h1, -, rfl⟩ := hh
  exact coeffsMem_single C h1

noncomputable def laurentRetraction : LaurentPolynomialRing κ l →+ LaurentPolynomialRing κ l where
  toFun P := P.coeff.sum fun d x => (single d (homogeneousProjection C φ d x) : LaurentPolynomialRing κ l)
  map_zero' := by simp
  map_add' P Q := by
    rw [coeff_add, Finsupp.sum_add_index']
    · intro d
      rw [homogeneousProjection_zero hφ, single_zero]
    · intro d x y
      rw [homogeneousProjection_add hφ, single_add]

theorem laurentRetraction_single (d : Fin l →₀ ℤ) (x : κ) : laurentRetraction hφ (single d x) = single d (homogeneousProjection C φ d x) := by
  show (single d x : LaurentPolynomialRing κ l).coeff.sum (fun d x => (single d (homogeneousProjection C φ d x) : LaurentPolynomialRing κ l)) = _
  rw [coeff_single, Finsupp.sum_single_index]
  rw [homogeneousProjection_zero hφ, single_zero]

theorem laurentRetraction_mul_single {e : Fin l →₀ ℤ} {μ : κ} (hμ : μ ∈ C.A e) (y : LaurentPolynomialRing κ l) :
    laurentRetraction hφ (y * single e μ) = laurentRetraction hφ y * single e μ := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | single d x => rw [single_mul_single, laurentRetraction_single, laurentRetraction_single, single_mul_single, homogeneousProjection_add_mul_of_mem_coeffSet hφ hμ]

theorem laurentRetraction_mul_of_coeffsMem {a : LaurentPolynomialRing κ l} (ha : CoeffsMem C a) (y : LaurentPolynomialRing κ l) : laurentRetraction hφ (y * a) = laurentRetraction hφ y * a := by
  have ea := sum_coeff_single a
  rw [← ea, Finsupp.sum, Finset.mul_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => laurentRetraction_mul_single hφ (ha d) y

theorem laurentRetraction_one : laurentRetraction hφ 1 = 1 := by
  rw [AddMonoidAlgebra.one_def, laurentRetraction_single]
  congr 1
  have h0 : ∃ w, IsDegreeDifference C 0 w := ⟨⟨0, 0, 1, 1⟩, C.one, one_ne_zero, C.one, one_ne_zero, by simp⟩
  unfold homogeneousProjection
  rw [if_pos h0]
  obtain ⟨⟨d₁, d₂, a, b⟩, ⟨ha, ha0, hb, hb0, hdd⟩, hl⟩ := exists_isDegreeDifference_and_degreeRatio_eq C h0
  simp only at hdd hl ha ha0 hb hb0
  have hd : d₁ = d₂ := (sub_eq_zero.mp hdd.symm)
  subst hd
  have hk : 1 / degreeRatio C 0 ∈ ratioSubfield C := by
    rw [hl, one_div_div]
    exact div_mem_ratioSubfield C hb ha ha0
  rw [hφ.apply_of_mem _ hk]
  field_simp [degreeRatio_ne_zero C 0]

theorem exists_isNonzeroCoeffMonomial_mul_laurentRetraction (y : LaurentPolynomialRing κ l) : ∃ h, IsNonzeroCoeffMonomial C h ∧ CoeffsMem C (h * laurentRetraction hφ y) := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨1, isNonzeroCoeffMonomial_one, by simpa using coeffsMem_zero C⟩
  | add x y hx hy =>
    obtain ⟨h₁, hm₁, hg₁⟩ := hx
    obtain ⟨h₂, hm₂, hg₂⟩ := hy
    refine ⟨h₁ * h₂, isNonzeroCoeffMonomial_mul hm₁ hm₂, ?_⟩
    have : h₁ * h₂ * laurentRetraction hφ (x + y) = h₂ * (h₁ * laurentRetraction hφ x) + h₁ * (h₂ * laurentRetraction hφ y) := by
      rw [map_add]; ring
    rw [this]
    exact coeffsMem_add C (coeffsMem_mul C (coeffsMem_of_isNonzeroCoeffMonomial hm₂) hg₁) (coeffsMem_mul C (coeffsMem_of_isNonzeroCoeffMonomial hm₁) hg₂)
  | single d x =>
    rw [laurentRetraction_single]
    unfold homogeneousProjection
    by_cases hd : ∃ w, IsDegreeDifference C d w
    · rw [if_pos hd]
      obtain ⟨⟨d₁, d₂, a, b⟩, ⟨ha, ha0, hb, hb0, hdd⟩, hl⟩ := exists_isDegreeDifference_and_degreeRatio_eq C hd
      simp only at hdd hl ha ha0 hb hb0
      obtain ⟨e, ν, ν', h1, h2, h3, he⟩ := hφ.mem (x / degreeRatio C d)
      refine ⟨single (d₂ + e) (b * ν'), ⟨_, _, C.mul _ _ _ _ hb h2, mul_ne_zero hb0 h3, rfl⟩, ?_⟩
      rw [he, hl, single_mul_single]
      have hdeg : d₂ + e + d = d₁ + e := by rw [hdd]; abel
      have hv : b * ν' * (a / b * (ν / ν')) = a * ν := by field_simp
      rw [hdeg, hv]
      exact coeffsMem_single C (C.mul _ _ _ _ ha h1)
    · rw [if_neg hd, single_zero]
      exact ⟨1, isNonzeroCoeffMonomial_one, by rw [mul_zero]; exact coeffsMem_zero C⟩

omit hφ in
theorem exists_single_mem_of_forall_exists_evalTorusPoint_ne_zero [IsAlgClosed κ] (𝔞 : Set (LaurentPolynomialRing κ l)) (hgr : ∀ a ∈ 𝔞, CoeffsMem C a) (h0 : (0 : LaurentPolynomialRing κ l) ∈ 𝔞)
    (hadd : ∀ a b, a ∈ 𝔞 → b ∈ 𝔞 → a + b ∈ 𝔞) (hmul : ∀ P a, CoeffsMem C P → a ∈ 𝔞 → P * a ∈ 𝔞)
    (hz : ∀ t : Fin l → κˣ, ∃ a ∈ 𝔞, evalTorusPoint t a ≠ 0) : ∃ d μ, μ ≠ 0 ∧ single d μ ∈ 𝔞 := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_linear_projection_ratioSubfield C
  have hφ : IsRatioSubfieldProjection C φ := ⟨h1, h2, h3, h4⟩
  have hI : Ideal.span 𝔞 = ⊤ :=
    eq_top_of_forall_exists_evalTorusPoint_ne_zero _ fun t => (hz t).imp fun a ⟨ha, hne⟩ => ⟨Ideal.subset_span ha, hne⟩
  have key : ∀ x ∈ Ideal.span 𝔞, ∀ y, ∃ h, IsNonzeroCoeffMonomial C h ∧ h * laurentRetraction hφ (y * x) ∈ 𝔞 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro y
      obtain ⟨h, hm, hg⟩ := exists_isNonzeroCoeffMonomial_mul_laurentRetraction hφ y
      refine ⟨h, hm, ?_⟩
      rw [laurentRetraction_mul_of_coeffsMem hφ (hgr x hx), ← mul_assoc]
      exact hmul _ _ hg hx
    | zero => intro y; exact ⟨1, isNonzeroCoeffMonomial_one, by simpa using h0⟩
    | add x x' _ _ ihx ihx' =>
      intro y
      obtain ⟨h, hm, hg⟩ := ihx y
      obtain ⟨h', hm', hg'⟩ := ihx' y
      refine ⟨h * h', isNonzeroCoeffMonomial_mul hm hm', ?_⟩
      have : h * h' * laurentRetraction hφ (y * (x + x')) = h' * (h * laurentRetraction hφ (y * x)) + h * (h' * laurentRetraction hφ (y * x')) := by
        rw [mul_add, map_add]; ring
      rw [this]
      exact hadd _ _ (hmul _ _ (coeffsMem_of_isNonzeroCoeffMonomial hm') hg) (hmul _ _ (coeffsMem_of_isNonzeroCoeffMonomial hm) hg')
    | smul r x _ ih =>
      intro y
      obtain ⟨h, hm, hg⟩ := ih (y * r)
      refine ⟨h, hm, ?_⟩
      rw [smul_eq_mul, ← mul_assoc]
      exact hg
  obtain ⟨h, ⟨d, μ, -, hμ, rfl⟩, hh⟩ := key 1 (hI ▸ Submodule.mem_top) 1
  rw [one_mul, laurentRetraction_one hφ, mul_one] at hh
  exact ⟨d, μ, hμ, hh⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin
