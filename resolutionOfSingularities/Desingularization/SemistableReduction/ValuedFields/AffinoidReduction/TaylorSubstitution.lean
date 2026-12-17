import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.HasseDerivative
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerTaylor

section
variable {j : ℕ} {R : Type*} [CommRing R]

def support (n : ℕ) (F : MvPowerSeries (Fin j) R) : Prop :=
  ∀ I : Fin j →₀ ℕ, I.degree < n → coeff I F = 0

lemma support.mul {n m : ℕ} {F G : MvPowerSeries (Fin j) R} (hF : support n F) (hG : support m G) :
    support (n + m) (F * G) := fun I hI => by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.1 hx)
  rw [map_add] at hx'
  by_cases h : x.1.degree < n
  · rw [hF _ h, zero_mul]
  · rw [hG _ (by omega), mul_zero]

lemma supportedIn_one : support 0 (1 : MvPowerSeries (Fin j) R) := fun _ h => absurd h (Nat.not_lt_zero _)

lemma support.pow {n : ℕ} {F : MvPowerSeries (Fin j) R} (hF : support n F) (k : ℕ) :
    support (n * k) (F ^ k) := by
  induction k with
  | zero => simpa using supportedIn_one
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hF

lemma supportedIn_prod {D : Fin j → MvPowerSeries (Fin j) R} (h0 : ∀ a, constantCoeff (D a) = 0)
    (d : Fin j →₀ ℕ) : support d.degree (d.prod fun s e => D s ^ e) := by
  have h1 : ∀ a, support 1 (D a) := fun a I hI => by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hI
    rw [hI, coeff_zero_eq_constantCoeff_apply, h0]
  have key : ∀ s : Finset (Fin j), support (∑ x ∈ s, d x) (∏ x ∈ s, D x ^ d x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using supportedIn_one
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have := ((h1 a).pow (d a)).mul ih
      simpa using this
  have := key d.support
  rwa [← Finsupp.degree_apply] at this

lemma coeff_prod_eq_zero {D : Fin j → MvPowerSeries (Fin j) R} (h0 : ∀ a, constantCoeff (D a) = 0)
    {d I : Fin j →₀ ℕ} (h : I.degree < d.degree) : coeff I (d.prod fun s e => D s ^ e) = 0 :=
  supportedIn_prod h0 d I h

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma support_subst {B : Fin j → series j P} (hB0 : ∀ a, constantCoeff (B a) = 0) {n : ℕ} {r : series j P}
    (hr : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.support n r) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.support n (subst B r) := by
  intro J hJ
  rw [← comp_eq_subst hB0, coeff_comp]
  have : ∀ I, coeff I r * coeff J (monomialSet B I) = 0 := fun I => by
    by_cases hI : I.degree < n
    · rw [hr I hI, zero_mul]
    · rw [support_monomial hB0 I J (by omega), mul_zero]
  simp [this]

lemma support_of_vanishing {n : ℕ} {F : indexBound j P} (hF : fieldTower n F) {I J : Fin j →₀ ℕ} (h : I.degree + J.degree ≤ n) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.support (J.degree + 1) (coeff I F) := fun J' hJ' => hF I J' (by omega)

noncomputable def baseSeries {B : Fin j → series j P} (hB0 : ∀ a, constantCoeff (B a) = 0) : series j P →+* series j P :=
  (substAlgHom (R := P) (hasSubst_of_constantCoeff_zero hB0)).toRingHom

lemma baseSubst_apply {B : Fin j → series j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (f : series j P) :
    baseSeries hB0 f = subst B f := by
  simp [baseSeries]

lemma fieldTower.map_subst {B : Fin j → series j P} (hB0 : ∀ a, constantCoeff (B a) = 0) {n : ℕ} {F : indexBound j P}
    (hF : fieldTower n F) : fieldTower n (map (baseSeries hB0) F) := by
  intro I J h
  rw [coeff_map, baseSubst_apply]
  exact support_subst hB0 (support_of_vanishing hF h) J (by omega)

lemma fieldTower.subst {D : Fin j → indexBound j P} (hD0 : ∀ a, constantCoeff (D a) = 0) {n : ℕ} {G : indexBound j P}
    (hG : fieldTower n G) : fieldTower n (MvPowerSeries.subst D G) := by
  intro I J h
  have hD := hasSubst_of_constantCoeff_zero hD0
  rw [coeff_subst hD, finsum_eq_sum _ (coeff_subst_finite hD G I), map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [smul_eq_mul]
  by_cases hd : I.degree < d.degree
  · rw [coeff_prod_eq_zero hD0 hd, mul_zero, map_zero]
  · rw [mul_comm]
    exact (support_of_vanishing hG (I := d) (J := J) (by omega)).mul_left _ J (by omega)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def derivative (B : Fin j → series j P) : Fin j → indexBound j P := fun a => taylorExpansion (B a) - C (B a)

lemma derivation_const (B : Fin j → series j P) (a : Fin j) : constantCoeff (derivative B a) = 0 := by
  rw [derivative, map_sub, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, coeff_taylor, hasseDeriv_zero, sub_self]

noncomputable def derivSeries {D : Fin j → indexBound j P} (hD : HasSubst D) : indexBound j P →+* indexBound j P where
  toFun := subst D
  map_one' := by
    have := subst_C (a := D) (S := series j P) (1 : series j P)
    simpa using this
  map_mul' := subst_mul hD
  map_zero' := by
    have := subst_C (a := D) (S := series j P) (0 : series j P)
    simpa using this
  map_add' := subst_add hD

lemma derivSubst_apply {D : Fin j → indexBound j P} (hD : HasSubst D) (F : indexBound j P) : derivSeries hD F = subst D F := rfl

theorem taylor_subst {B : Fin j → series j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (g : series j P) :
    taylorExpansion (subst B g) = subst (derivative B) (map (baseSeries hB0) (taylorExpansion g)) := by
  have hD := hasSubst_of_constantCoeff_zero (derivation_const B)
  let φ₁ : series j P →+* indexBound j P := taylorExpansionHom.comp (baseSeries hB0)
  let φ₂ : series j P →+* indexBound j P := (derivSeries hD).comp ((map (baseSeries hB0)).comp taylorExpansionHom)
  have h1 : ∀ f, φ₁ f = taylorExpansion (subst B f) := fun f => by
    simp only [φ₁, RingHom.comp_apply, taylorHom_apply, baseSubst_apply]
  have h2 : ∀ f, φ₂ f = subst (derivative B) (map (baseSeries hB0) (taylorExpansion f)) := fun f => by
    simp only [φ₂, RingHom.comp_apply, taylorHom_apply, derivSubst_apply]
  have hpoly : φ₁.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      φ₂.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C,
        h1, h2, taylor_C, map_C, baseSubst_apply, subst_C]
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, h1, h2]
      rw [subst_X (hasSubst_of_constantCoeff_zero hB0), taylor_X, map_add, map_C, map_X, baseSubst_apply,
        subst_X (hasSubst_of_constantCoeff_zero hB0), subst_add hD, subst_C, subst_X hD, derivative]
      ring
  refine eq_of_vanishing fun n => ?_
  have hr := support_sub_trunc n g
  have hp := DFunLike.congr_fun hpoly (truncate n g)
  simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply] at hp
  have e : φ₁ g - φ₂ g = φ₁ (g - (truncate n g : series j P)) - φ₂ (g - (truncate n g : series j P)) := by
    rw [map_sub, map_sub, hp]; ring
  rw [← h1, ← h2, e, h1, h2]
  exact (vanishing_taylor (support_subst hB0 hr)).sub (fieldTower.subst (derivation_const B) (fieldTower.map_subst hB0 (vanishing_taylor hr)))

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerTaylor
