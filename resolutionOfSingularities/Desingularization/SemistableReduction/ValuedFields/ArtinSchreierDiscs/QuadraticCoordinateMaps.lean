import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.InitialForm
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.IntegralSeriesSubstitution
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TwoVariableTaylor
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationFiberCriteria
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition

section
variable {A : Type*} [CommRing A] {j : ℕ}

lemma coeff_single_mul (i : Fin j) (n : ℕ) (F G : MvPowerSeries (Fin j) A) :
    coeff (Finsupp.single i n) (F * G) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, coeff (Finsupp.single i q.1) F * coeff (Finsupp.single i q.2) G := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rfl

noncomputable def remainderSeries (i : Fin j) : MvPowerSeries (Fin j) A →+* PowerSeries A where
  toFun F := PowerSeries.mk fun n => coeff (Finsupp.single i n) F
  map_one' := by
    classical
    ext n; simp [PowerSeries.coeff_mk, coeff_one, PowerSeries.coeff_one]
  map_mul' F G := by
    ext n; rw [PowerSeries.coeff_mk, coeff_single_mul, PowerSeries.coeff_mul]; simp [PowerSeries.coeff_mk]
  map_zero' := by ext n; simp
  map_add' F G := by ext n; simp

lemma coeff_remainder (i : Fin j) (F : MvPowerSeries (Fin j) A) (n : ℕ) :
    PowerSeries.coeff n (remainderSeries i F) = coeff (Finsupp.single i n) F :=
  PowerSeries.coeff_mk (R := A) n (fun n => coeff (Finsupp.single i n) F)

end

section
variable {P : Type u} [NormedField P] {j : ℕ}

noncomputable def evalRight (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (lam : P) :
    series j P →+* PowerSeries P :=
  ((PowerSeries.rescale lam).comp (PowerSeries.map (constantCoeff : series j P →+* P))).comp
    ((remainderSeries i).comp T.toRingHom)

lemma coeff_evalRight (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (lam : P) (f : series j P) (n : ℕ) :
    PowerSeries.coeff n (evalRight T i lam f) = lam ^ n * constantCoeff (coeff (Finsupp.single i n) (T f)) := by
  simp [evalRight, PowerSeries.coeff_rescale, PowerSeries.coeff_map, coeff_remainder]

noncomputable def evalLeft (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (lam : P) :
    series j P →ₐ[P] PowerSeries P :=
  { evalRight T i lam with
    commutes' := fun r => by
      classical
      ext n
      show PowerSeries.coeff n (evalRight T i lam (algebraMap P (series j P) r)) = _
      rw [coeff_evalRight, T.commutes, MvPowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, coeff_C, PowerSeries.coeff_C]
      rcases n with _ | n
      · simp [MvPowerSeries.algebraMap_apply]
      · simp [Finsupp.single_eq_zero] }

lemma coeff_evalLeft (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (lam : P) (f : series j P) (n : ℕ) :
    PowerSeries.coeff n (evalLeft T i lam f) = lam ^ n * constantCoeff (coeff (Finsupp.single i n) (T f)) :=
  coeff_evalRight T i lam f n

end

section
variable {P : Type u} [NormedField P] {j : ℕ}

lemma evalLeft_const {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)} (hT0 : ∀ f, constantCoeff (T f) = f)
    (i : Fin j) (lam : P) (f : series j P) : PowerSeries.constantCoeff (evalLeft T i lam f) = constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evalLeft, pow_zero, one_mul, Finsupp.single_zero,
    coeff_zero_eq_constantCoeff_apply, hT0]

lemma evalLeft_beta {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)} {b : Fin j → series j P}
    (hT : ∀ m, T (b m) = C (b m) + X m) (i : Fin j) (lam : P) (m : Fin j) :
    evalLeft T i lam (b m) = PowerSeries.C (constantCoeff (b m)) +
      if m = i then PowerSeries.C lam * PowerSeries.X else 0 := by
  classical
  ext n
  rw [coeff_evalLeft, hT]
  rcases n with _ | n
  · simp only [pow_zero, one_mul, Finsupp.single_zero, map_add, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_C, constantCoeff_X, add_zero, map_add]
    split_ifs <;> simp
  · by_cases hm : m = i
    · subst hm
      rcases n with _ | n <;> simp [coeff_C, coeff_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        Finsupp.single_eq_single_iff, Finsupp.single_eq_zero]
    · rw [map_add, coeff_C, coeff_X, if_neg (by simp [Finsupp.single_eq_zero]),
        if_neg (fun h => hm (((Finsupp.single_eq_single_iff _ _ _ _).1 h).elim (fun h' => h'.1.symm)
          (fun h' => absurd h'.2 one_ne_zero))), if_neg hm]
      simp

lemma det_constantCoeff_jacobian (β' : Fin j → series j P) :
    (Matrix.of fun m l => constantCoeff (MvPowerSeries.pderiv (R := P) l (β' m))).det = constantCoeff (jacobian β') := by
  have : (Matrix.of fun m l => constantCoeff (MvPowerSeries.pderiv (R := P) l (β' m))) =
      (constantCoeff : series j P →+* P).mapMatrix (Matrix.of fun a b => pairing b (β' a)) := by
    ext m l; simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.pderiv_eq]
  rw [this, ← RingHom.map_det]; rfl

theorem evalLeft_subst {w β' : Fin j → series j P} {U : Fin j → PowerSeries P} {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)} {i : Fin j} {lam : P}
    (hw : ∀ m, constantCoeff (w m) = 0) (hT : IsBoundedTaylorSeries (fun m => subst w (β' m)) T)
    (hJ' : constantCoeff (jacobian β') ≠ 0) (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0)
    (hU : ∀ m, (subst U (β' m) : PowerSeries P) = PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0) :
    ∀ g : series j P, evalLeft T i lam (subst w g) = subst U g := by
  have hsw : HasSubst w := hasSubst_C hw
  have hsU : HasSubst U := hasSubst_C (τ := Unit) hU0
  have key : (evalLeft T i lam).comp (substAlgHom hsw) = substAlgHom (R := P) hsU := by
    refine algHom_unique (τ := Unit) (R := P) _ _ orderInY
      (fun M x y hx hy => by rw [add_comm]; exact orderY_mul hx hy)
      (fun x => mem_orderY_zero x) (fun n x h => orderY_separable n x h) ?_ ?_ β' ?_ ?_
    · intro l
      rw [mem_orderY_one, AlgHom.comp_apply, substAlgHom_apply, subst_X hsw]
      exact (evalLeft_const hT.1 i lam _).trans (hw l)
    · intro l
      rw [AlgHom.comp_apply, substAlgHom_apply, substAlgHom_apply, subst_X hsw, subst_X hsU]
      exact ((evalLeft_const hT.1 i lam _).trans (hw l)).trans (hU0 l).symm
    · intro m
      rw [AlgHom.comp_apply, substAlgHom_apply, substAlgHom_apply, hU m]
      have := evalLeft_beta (b := fun m => subst w (β' m)) hT.2 i lam m
      rw [this, constantCoeff_subst hw]
    · simp only [substAlgHom_apply, constantCoeff_subst hU0]
      rw [det_constantCoeff_jacobian]
      exact isUnit_iff_ne_zero.2 hJ'
  intro g
  have := DFunLike.congr_fun key g
  simpa only [AlgHom.comp_apply, substAlgHom_apply] using this

end

section
variable {P : Type u} [NormedField P] {j : ℕ}

lemma field_eq (K : Unit ⊕ Unit →₀ ℕ) :
    ∃ k n : ℕ, K = seriesEval.symm (Finsupp.single () k, Finsupp.single () n) := by
  have h1 : (seriesEval K).1 = Finsupp.single () ((seriesEval K).1 ()) := by ext; simp
  have h2 : (seriesEval K).2 = Finsupp.single () ((seriesEval K).2 ()) := by ext; simp
  refine ⟨(seriesEval K).1 (), (seriesEval K).2 (), ?_⟩
  rw [← h1, ← h2]; simp

lemma exceptionalCoord_eq_zero (k n : ℕ) :
    (seriesEval.symm (Finsupp.single () k, Finsupp.single () n) : Unit ⊕ Unit →₀ ℕ) = 0 ↔ k = 0 ∧ n = 0 := by
  constructor
  · intro h
    have h1 := DFunLike.congr_fun h (Sum.inl ())
    have h2 := DFunLike.congr_fun h (Sum.inr ())
    simp at h1 h2; exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; ext x; rcases x with x | x <;> simp

noncomputable def phiLinear (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (lam : P) :
    series j P →ₐ[P] MvPowerSeries (Unit ⊕ Unit) P :=
  (taylorSecondOrder (σ := Unit) (R := P)).comp (evalLeft T i lam)

lemma coeff_firstCoordMap (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (lam : P) (k n : ℕ)
    (h : series j P) : coeff (seriesEval.symm (Finsupp.single () k, Finsupp.single () n)) (phiLinear T i lam h) =
      ((k + n).choose n : P) * PowerSeries.coeff (k + n) (evalLeft T i lam h) := by
  rw [phiLinear, AlgHom.comp_apply, coeff_taylorTwoVar, jacobianCoeff,
    show (Finsupp.single () k + Finsupp.single () n : Unit →₀ ℕ) = Finsupp.single () (k + n) from
      (Finsupp.single_add _ _ _).symm]
  congr 1
  simp

noncomputable def nestedSeries (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (lam : P) :
    series j P →+* PowerSeries (PowerSeries P) :=
  ((PowerSeries.rescale (PowerSeries.C lam)).comp (PowerSeries.map (evalLeft T i lam).toRingHom)).comp
    ((remainderSeries i).comp T.toRingHom)

lemma coeff_nested (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (lam : P) (h : series j P)
    (n : ℕ) : PowerSeries.coeff n (nestedSeries T i lam h) =
      PowerSeries.C lam ^ n * evalLeft T i lam (coeff (Finsupp.single i n) (T h)) := by
  simp [nestedSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_map, coeff_remainder]

noncomputable def phiQuadraticRemainder (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (lam : P) :
    series j P →+* MvPowerSeries (Unit ⊕ Unit) P :=
  (curryEquiv (σ := Unit) (τ := Unit) (R := P)).symm.toRingHom.comp (nestedSeries T i lam)

lemma coeff_secondCoordMap_restrict (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (lam : P) (k n : ℕ)
    (h : series j P) : coeff (seriesEval.symm (Finsupp.single () k, Finsupp.single () n)) (phiQuadraticRemainder T i lam h) =
      lam ^ n * PowerSeries.coeff k (evalLeft T i lam (coeff (Finsupp.single i n) (T h))) := by
  rw [phiQuadraticRemainder, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, curryEquiv_symm_coeff]
  change PowerSeries.coeff k (PowerSeries.coeff n (nestedSeries T i lam h)) = _
  rw [coeff_nested, ← map_pow, PowerSeries.coeff_C_mul]

lemma evalLeft_C (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (lam r : P) :
    evalLeft T i lam (C r) = PowerSeries.C r := by
  rw [show (C r : series j P) = algebraMap P (series j P) r by simp [MvPowerSeries.algebraMap_apply],
    AlgHom.commutes, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

noncomputable def phiQuadratic (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (lam : P) :
    series j P →ₐ[P] MvPowerSeries (Unit ⊕ Unit) P :=
  { phiQuadraticRemainder T i lam with
    commutes' := fun r => by
      classical
      ext K
      obtain ⟨k, n, rfl⟩ := field_eq K
      show coeff _ (phiQuadraticRemainder T i lam (algebraMap P (series j P) r)) = _
      rw [coeff_secondCoordMap_restrict, T.commutes]
      simp only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coeff_C, exceptionalCoord_eq_zero]
      rcases n with _ | n
      · simp [evalLeft_C, PowerSeries.coeff_C]
      · simp [Finsupp.single_eq_zero] }

lemma coeff_secondCoordMap (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (lam : P) (k n : ℕ)
    (h : series j P) : coeff (seriesEval.symm (Finsupp.single () k, Finsupp.single () n)) (phiQuadratic T i lam h) =
      lam ^ n * PowerSeries.coeff k (evalLeft T i lam (coeff (Finsupp.single i n) (T h))) :=
  coeff_secondCoordMap_restrict T i lam k n h

end

section
variable {P : Type u} [NormedField P] {j : ℕ}

lemma exceptionalCoord_zero_zero : (seriesEval.symm (Finsupp.single () 0, Finsupp.single () 0) : Unit ⊕ Unit →₀ ℕ) = 0 :=
  (exceptionalCoord_eq_zero 0 0).2 ⟨rfl, rfl⟩

lemma firstCoordMap_const {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)} (hT0 : ∀ f, constantCoeff (T f) = f)
    (i : Fin j) (lam : P) (h : series j P) : constantCoeff (phiLinear T i lam h) = constantCoeff h := by
  have := coeff_firstCoordMap T i lam 0 0 h
  rw [exceptionalCoord_zero_zero, coeff_zero_eq_constantCoeff_apply] at this
  rw [this]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, evalLeft_const hT0]

lemma secondCoordMap_const {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)} (hT0 : ∀ f, constantCoeff (T f) = f)
    (i : Fin j) (lam : P) (h : series j P) : constantCoeff (phiQuadratic T i lam h) = constantCoeff h := by
  have := coeff_secondCoordMap T i lam 0 0 h
  rw [exceptionalCoord_zero_zero, coeff_zero_eq_constantCoeff_apply] at this
  rw [this]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, evalLeft_const hT0, coeff_zero_eq_constantCoeff_apply, hT0]

lemma coordMap_apply_beta {β : Fin j → series j P} {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)}
    (hT : IsBoundedTaylorSeries β T) (i : Fin j) (lam : P) (m : Fin j) : phiLinear T i lam (β m) = phiQuadratic T i lam (β m) := by
  classical
  ext K
  obtain ⟨k, n, rfl⟩ := field_eq K
  rw [coeff_firstCoordMap, coeff_secondCoordMap, evalLeft_beta hT.2, hT.2 m]
  rcases n with _ | _ | n
  · simp only [Finsupp.single_zero, map_add, coeff_zero_eq_constantCoeff_apply, constantCoeff_C,
      constantCoeff_X, add_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one]
    rw [evalLeft_beta hT.2]; simp
  · by_cases hm : m = i
    · subst hm
      rcases k with _ | k
      · simp [coeff_C, coeff_X, PowerSeries.coeff_C, PowerSeries.coeff_X, Finsupp.single_eq_zero]
      · simp [coeff_C, coeff_X, PowerSeries.coeff_C, PowerSeries.coeff_X, Finsupp.single_eq_zero,
          PowerSeries.coeff_one]
    · have h1 : ¬ (Finsupp.single i 1 = Finsupp.single m 1) := fun h =>
        hm (((Finsupp.single_eq_single_iff _ _ _ _).1 h).elim (fun h' => h'.1.symm)
          (fun h' => absurd h'.2 one_ne_zero))
      simp [coeff_C, coeff_X, PowerSeries.coeff_C, Finsupp.single_eq_zero, hm, h1]
  · have h1 : ¬ (Finsupp.single i (n + 1 + 1) = Finsupp.single m 1) := fun h =>
      (((Finsupp.single_eq_single_iff _ _ _ _).1 h).elim (fun h' => absurd h'.2 (by omega))
          (fun h' => absurd h'.2 one_ne_zero))
    have h0 : ¬ (Finsupp.single i (n + 1 + 1) = 0) := by simp [Finsupp.single_eq_zero]
    have h2 : k + (n + 1 + 1) ≠ 1 := by omega
    have h3 : k + (n + 1 + 1) ≠ 0 := by omega
    have hc : coeff (Finsupp.single i (n + 1 + 1)) (C (β m) + X m : MvPowerSeries (Fin j) (series j P)) = 0 := by
      rw [map_add, coeff_C, coeff_X, if_neg h0, if_neg h1, add_zero]
    rw [hc, map_zero, map_zero, mul_zero, map_add, PowerSeries.coeff_C, if_neg h3, zero_add]
    split_ifs
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg h2, mul_zero, mul_zero]
    · rw [map_zero, mul_zero]

theorem coordMap_eq {β : Fin j → series j P} {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)}
    (hT : IsBoundedTaylorSeries β T) (hJ : constantCoeff (jacobian β) ≠ 0) (i : Fin j) (lam : P) :
    phiLinear T i lam = phiQuadratic T i lam := by
  refine algHom_unique (τ := Unit ⊕ Unit) (R := P) _ _ orderInY
    (fun M x y hx hy => by rw [add_comm]; exact orderY_mul hx hy)
    (fun x => mem_orderY_zero x) (fun n x h => orderY_separable n x h) ?_ ?_ β (coordMap_apply_beta hT i lam) ?_
  · intro l; rw [mem_orderY_one, firstCoordMap_const hT.1, constantCoeff_X]
  · intro l; rw [firstCoordMap_const hT.1, secondCoordMap_const hT.1]
  · simp only [secondCoordMap_const hT.1]
    rw [det_constantCoeff_jacobian]
    exact isUnit_iff_ne_zero.2 hJ

end

section
variable {P : Type u} [NormedField P] {j : ℕ}

lemma choose_orderProjection_ne_zero {p : ℕ} [hp : Fact p.Prime] [CharP P p] {m : ℕ} (hm : m ≠ 0) :
    ((m.choose (p ^ m.factorization p) : ℕ) : P) ≠ 0 := by
  have hmu : m = p ^ m.factorization p * (m / p ^ m.factorization p) :=
    (Nat.ordProj_mul_ordCompl_eq_self m p).symm
  have hu : ¬ p ∣ m / p ^ m.factorization p := Nat.not_dvd_ordCompl hp.out hm
  have aux : ∀ v u : ℕ, ((Polynomial.X + 1 : Polynomial P) ^ (p ^ v * u)).coeff (p ^ v) = (u : P) := by
    intro v u
    have hq' : 0 < p ^ v := pow_pos hp.out.pos _
    rw [pow_mul, add_pow_char_pow, one_pow,
      show ((Polynomial.X : Polynomial P) ^ p ^ v + 1) ^ u =
        Polynomial.expand P (p ^ v) ((Polynomial.X + 1) ^ u) by simp [map_pow],
      Polynomial.coeff_expand hq', if_pos dvd_rfl, Nat.div_self hq', Polynomial.coeff_X_add_one_pow,
      Nat.choose_one_right]
  have key := aux (m.factorization p) (m / p ^ m.factorization p)
  rw [← hmu] at key
  rw [← Polynomial.coeff_X_add_one_pow, key]
  exact fun h => hu ((CharP.cast_eq_zero_iff P p _).1 h)

theorem evalLeft_eq_zero_of_vanishing {p : ℕ} [Fact p.Prime] [CharP P p] {β : Fin j → series j P} {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)}
    (hT : IsBoundedTaylorSeries β T) (hJ : constantCoeff (jacobian β) ≠ 0) (i : Fin j) (lam : P) {N : ℕ} {h : series j P}
    (hk : Annihilates T i (p ^ N) h) : ∀ n, ¬ p ^ N ∣ n → PowerSeries.coeff n (evalLeft T i lam h) = 0 := by
  intro m hm
  have hp : p.Prime := Fact.out
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  have hvN : m.factorization p < N := by
    by_contra hc
    push Not at hc
    exact hm ((pow_dvd_pow p hc).trans (Nat.ordProj_dvd m p))
  have hq0 : 0 < p ^ m.factorization p := pow_pos hp.pos _
  have hqN : p ^ m.factorization p < p ^ N := Nat.pow_lt_pow_right hp.one_lt hvN
  have hqm : p ^ m.factorization p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.ordProj_dvd m p)
  have e : phiLinear T i lam h = phiQuadratic T i lam h := by rw [coordMap_eq hT hJ]
  have e2 := congrArg (coeff (seriesEval.symm (Finsupp.single () (m - p ^ m.factorization p),
    Finsupp.single () (p ^ m.factorization p)))) e
  rw [coeff_firstCoordMap, coeff_secondCoordMap, hk _ hq0 hqN, map_zero, map_zero, mul_zero, Nat.sub_add_cancel hqm] at e2
  exact (mul_eq_zero.1 e2).resolve_left (choose_orderProjection_ne_zero hm0)

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
