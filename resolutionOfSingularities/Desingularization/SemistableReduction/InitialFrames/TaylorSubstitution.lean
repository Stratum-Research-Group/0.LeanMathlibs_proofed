import Desingularization.SemistableReduction.InitialFrames.HasseTaylorExpansion
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ArtinSchreierTaylor

section
variable {j : ℕ} {R : Type*} [CommRing R]

def IsSupportedInDegreeGe (n : ℕ) (F : MvPowerSeries (Fin j) R) : Prop :=
  ∀ I : Fin j →₀ ℕ, I.degree < n → coeff I F = 0

lemma IsSupportedInDegreeGe.mul {n m : ℕ} {F G : MvPowerSeries (Fin j) R} (hF : IsSupportedInDegreeGe n F) (hG : IsSupportedInDegreeGe m G) :
    IsSupportedInDegreeGe (n + m) (F * G) := fun I hI => by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.1 hx)
  rw [map_add] at hx'
  by_cases h : x.1.degree < n
  · rw [hF _ h, zero_mul]
  · rw [hG _ (by omega), mul_zero]

lemma isSupportedInDegreeGe_one : IsSupportedInDegreeGe 0 (1 : MvPowerSeries (Fin j) R) := fun _ h => absurd h (Nat.not_lt_zero _)

lemma IsSupportedInDegreeGe.pow {n : ℕ} {F : MvPowerSeries (Fin j) R} (hF : IsSupportedInDegreeGe n F) (k : ℕ) :
    IsSupportedInDegreeGe (n * k) (F ^ k) := by
  induction k with
  | zero => simpa using isSupportedInDegreeGe_one
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hF

lemma isSupportedInDegreeGe_finsuppProd_pow {D : Fin j → MvPowerSeries (Fin j) R} (h0 : ∀ a, constantCoeff (D a) = 0)
    (d : Fin j →₀ ℕ) : IsSupportedInDegreeGe d.degree (d.prod fun s e => D s ^ e) := by
  have h1 : ∀ a, IsSupportedInDegreeGe 1 (D a) := fun a I hI => by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hI
    rw [hI, coeff_zero_eq_constantCoeff_apply, h0]
  have key : ∀ s : Finset (Fin j), IsSupportedInDegreeGe (∑ x ∈ s, d x) (∏ x ∈ s, D x ^ d x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isSupportedInDegreeGe_one
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have := ((h1 a).pow (d a)).mul ih
      simpa using this
  have := key d.support
  rwa [← Finsupp.degree_apply] at this

lemma coeff_finsuppProd_pow_eq_zero_of_degree_lt {D : Fin j → MvPowerSeries (Fin j) R} (h0 : ∀ a, constantCoeff (D a) = 0)
    {d I : Fin j →₀ ℕ} (h : I.degree < d.degree) : coeff I (d.prod fun s e => D s ^ e) = 0 :=
  isSupportedInDegreeGe_finsuppProd_pow h0 d I h

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasOrderGe_subst {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) {n : ℕ} {r : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hr : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n r) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (subst B r) := by
  intro J hJ
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hB0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  have : ∀ I, coeff I r * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst B I) = 0 := fun I => by
    by_cases hI : I.degree < n
    · rw [hr I hI, zero_mul]
    · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst hB0 I J (by omega), mul_zero]
  simp [this]

lemma hasOrderGe_coeff_of_vanishesToTotalDegree {n : ℕ} {F : IteratedPowerSeries j P} (hF : VanishesToTotalDegree n F) {I J : Fin j →₀ ℕ} (h : I.degree + J.degree ≤ n) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (J.degree + 1) (coeff I F) := fun J' hJ' => hF I J' (by omega)

noncomputable def substHom {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  (MvPowerSeries.substAlgHom (R := P) (hasSubst_of_constantCoeff_zero hB0)).toRingHom

lemma substHom_apply {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    substHom hB0 f = subst B f := by
  simp [substHom]

lemma VanishesToTotalDegree.map_substHom {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) {n : ℕ} {F : IteratedPowerSeries j P}
    (hF : VanishesToTotalDegree n F) : VanishesToTotalDegree n (map (substHom hB0) F) := by
  intro I J h
  rw [coeff_map, substHom_apply]
  exact hasOrderGe_subst hB0 (hasOrderGe_coeff_of_vanishesToTotalDegree hF h) J (by omega)

lemma VanishesToTotalDegree.subst {D : Fin j → IteratedPowerSeries j P} (hD0 : ∀ a, constantCoeff (D a) = 0) {n : ℕ} {G : IteratedPowerSeries j P}
    (hG : VanishesToTotalDegree n G) : VanishesToTotalDegree n (MvPowerSeries.subst D G) := by
  intro I J h
  have hD := hasSubst_of_constantCoeff_zero hD0
  rw [coeff_subst hD, finsum_eq_sum _ (coeff_subst_finite hD G I), map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [smul_eq_mul]
  by_cases hd : I.degree < d.degree
  · rw [coeff_finsuppProd_pow_eq_zero_of_degree_lt hD0 hd, mul_zero, map_zero]
  · rw [mul_comm]
    exact (hasOrderGe_coeff_of_vanishesToTotalDegree hG (I := d) (J := J) (by omega)).mul_left _ J (by omega)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def taylorSubConst (B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Fin j → IteratedPowerSeries j P := fun a => taylor (B a) - C (B a)

lemma constantCoeff_taylorSubConst (B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j) : constantCoeff (taylorSubConst B a) = 0 := by
  rw [taylorSubConst, map_sub, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, coeff_taylor, hasseDeriv_zero_apply, sub_self]

noncomputable def substIteratedHom {D : Fin j → IteratedPowerSeries j P} (hD : HasSubst D) : IteratedPowerSeries j P →+* IteratedPowerSeries j P where
  toFun := subst D
  map_one' := by
    have := subst_C (a := D) (S := Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    simpa using this
  map_mul' := subst_mul hD
  map_zero' := by
    have := subst_C (a := D) (S := Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    simpa using this
  map_add' := subst_add hD

lemma substIteratedHom_apply {D : Fin j → IteratedPowerSeries j P} (hD : HasSubst D) (F : IteratedPowerSeries j P) : substIteratedHom hD F = subst D F := rfl

theorem taylor_subst {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    taylor (subst B g) = subst (taylorSubConst B) (map (substHom hB0) (taylor g)) := by
  have hD := hasSubst_of_constantCoeff_zero (constantCoeff_taylorSubConst B)
  let φ₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* IteratedPowerSeries j P := taylorHom.comp (substHom hB0)
  let φ₂ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* IteratedPowerSeries j P := (substIteratedHom hD).comp ((map (substHom hB0)).comp taylorHom)
  have h1 : ∀ f, φ₁ f = taylor (subst B f) := fun f => by
    simp only [φ₁, RingHom.comp_apply, taylorHom_apply, substHom_apply]
  have h2 : ∀ f, φ₂ f = subst (taylorSubConst B) (map (substHom hB0) (taylor f)) := fun f => by
    simp only [φ₂, RingHom.comp_apply, taylorHom_apply, substIteratedHom_apply]
  have hpoly : φ₁.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      φ₂.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C,
        h1, h2, taylor_C, map_C, substHom_apply, subst_C]
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, h1, h2]
      rw [subst_X (hasSubst_of_constantCoeff_zero hB0), taylor_X, map_add, map_C, map_X, substHom_apply,
        subst_X (hasSubst_of_constantCoeff_zero hB0), subst_add hD, subst_C, subst_X hD, taylorSubConst]
      ring
  refine eq_of_forall_vanishesToTotalDegree_sub fun n => ?_
  have hr := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_sub_truncBox n g
  have hp := DFunLike.congr_fun hpoly (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox n g)
  simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply] at hp
  have e : φ₁ g - φ₂ g = φ₁ (g - (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox n g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) - φ₂ (g - (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox n g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
    rw [map_sub, map_sub, hp]; ring
  rw [← h1, ← h2, e, h1, h2]
  exact (vanishesToTotalDegree_taylor_of_hasOrderGe (hasOrderGe_subst hB0 hr)).sub (VanishesToTotalDegree.subst (constantCoeff_taylorSubConst B) (VanishesToTotalDegree.map_substHom hB0 (vanishesToTotalDegree_taylor_of_hasOrderGe hr)))

end

end Desingularization.SemistableReduction.AffinoidFrames.ArtinSchreierTaylor
