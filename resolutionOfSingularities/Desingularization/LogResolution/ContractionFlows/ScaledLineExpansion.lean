import Desingularization.ReductionOrder.IteratedOrderIdeal
import Desingularization.ReductionOrder.DivXOfFirstVarNorm
import Desingularization.ReductionOrder.SumExponentTaylor
import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineTaylorExpansion

section
variable {A : Type*} [CommRing A] {j : ℕ}

lemma coeff_single_mul (i : Fin j) (n : ℕ) (F G : MvPowerSeries (Fin j) A) :
    coeff (Finsupp.single i n) (F * G) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, coeff (Finsupp.single i q.1) F * coeff (Finsupp.single i q.2) G := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rfl

noncomputable def coordinateLineRestriction (i : Fin j) : MvPowerSeries (Fin j) A →+* PowerSeries A where
  toFun F := PowerSeries.mk fun n => coeff (Finsupp.single i n) F
  map_one' := by
    classical
    ext n; simp [PowerSeries.coeff_mk, coeff_one, PowerSeries.coeff_one]
  map_mul' F G := by
    ext n; rw [PowerSeries.coeff_mk, coeff_single_mul, PowerSeries.coeff_mul]; simp [PowerSeries.coeff_mk]
  map_zero' := by ext n; simp
  map_add' F G := by ext n; simp

lemma coeff_coordinateLineRestriction (i : Fin j) (F : MvPowerSeries (Fin j) A) (n : ℕ) :
    PowerSeries.coeff n (coordinateLineRestriction i F) = coeff (Finsupp.single i n) F :=
  PowerSeries.coeff_mk (R := A) n (fun n => coeff (Finsupp.single i n) F)

end

section
variable {P : Type u} [NormedField P] {j : ℕ}

noncomputable def scaledLineRingHom (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (lam : P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* PowerSeries P :=
  ((PowerSeries.rescale lam).comp (PowerSeries.map (constantCoeff : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* P))).comp
    ((coordinateLineRestriction i).comp T.toRingHom)

lemma coeff_scaledLineRingHom (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (lam : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (n : ℕ) :
    PowerSeries.coeff n (scaledLineRingHom T i lam f) = lam ^ n * constantCoeff (coeff (Finsupp.single i n) (T f)) := by
  simp [scaledLineRingHom, PowerSeries.coeff_rescale, PowerSeries.coeff_map, coeff_coordinateLineRestriction]

noncomputable def scaledLineAlgHom (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (lam : P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] PowerSeries P :=
  { scaledLineRingHom T i lam with
    commutes' := fun r => by
      classical
      ext n
      show PowerSeries.coeff n (scaledLineRingHom T i lam (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) r)) = _
      rw [coeff_scaledLineRingHom, T.commutes, MvPowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, coeff_C, PowerSeries.coeff_C]
      rcases n with _ | n
      · simp [MvPowerSeries.algebraMap_apply]
      · simp [Finsupp.single_eq_zero] }

lemma coeff_scaledLineAlgHom (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (lam : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (n : ℕ) :
    PowerSeries.coeff n (scaledLineAlgHom T i lam f) = lam ^ n * constantCoeff (coeff (Finsupp.single i n) (T f)) :=
  coeff_scaledLineRingHom T i lam f n

end

section
variable {P : Type u} [NormedField P] {j : ℕ}

lemma constantCoeff_scaledLineAlgHom {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hT0 : ∀ f, constantCoeff (T f) = f)
    (i : Fin j) (lam : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : PowerSeries.constantCoeff (scaledLineAlgHom T i lam f) = constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_scaledLineAlgHom, pow_zero, one_mul, Finsupp.single_zero,
    coeff_zero_eq_constantCoeff_apply, hT0]

lemma scaledLineAlgHom_coord {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {b : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hT : ∀ m, T (b m) = C (b m) + X m) (i : Fin j) (lam : P) (m : Fin j) :
    scaledLineAlgHom T i lam (b m) = PowerSeries.C (constantCoeff (b m)) +
      if m = i then PowerSeries.C lam * PowerSeries.X else 0 := by
  classical
  ext n
  rw [coeff_scaledLineAlgHom, hT]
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

lemma det_constantCoeff_pderiv_eq_constantCoeff_jacobian (β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    (Matrix.of fun m l => constantCoeff (MvPowerSeries.pderiv (R := P) l (β' m))).det = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') := by
  have : (Matrix.of fun m l => constantCoeff (MvPowerSeries.pderiv (R := P) l (β' m))) =
      (constantCoeff : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* P).mapMatrix (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β' a)) := by
    ext m l; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv]
  rw [this, ← RingHom.map_det]; rfl

theorem scaledLineAlgHom_subst {w β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {U : Fin j → PowerSeries P} {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {i : Fin j} {lam : P}
    (hw : ∀ m, constantCoeff (w m) = 0) (hT : IsTaylorExpansionInCoords (fun m => subst w (β' m)) T)
    (hJ' : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') ≠ 0) (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0)
    (hU : ∀ m, (subst U (β' m) : PowerSeries P) = PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0) :
    ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, scaledLineAlgHom T i lam (subst w g) = subst U g := by
  have hsw : HasSubst w := Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero hw
  have hsU : HasSubst U := Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero (τ := Unit) hU0
  have key : (scaledLineAlgHom T i lam).comp (substAlgHom hsw) = substAlgHom (R := P) hsU := by
    refine Desingularization.NilpotentDerivations.OrderIdeals.algHom_eq_of_isUnit_jacobian (τ := Unit) (R := P) _ _ Desingularization.NilpotentDerivations.OrderIdeals.orderIdeal
      (fun M x y hx hy => by rw [add_comm]; exact Desingularization.NilpotentDerivations.OrderIdeals.mul_mem_orderIdeal_add hx hy)
      (fun x => Desingularization.NilpotentDerivations.OrderIdeals.mem_orderIdeal_zero x) (fun n x h => Desingularization.NilpotentDerivations.OrderIdeals.mem_orderIdeal_of_approx_orderIdeal n x h) ?_ ?_ β' ?_ ?_
    · intro l
      rw [Desingularization.NilpotentDerivations.OrderIdeals.mem_orderIdeal_one_iff, AlgHom.comp_apply, substAlgHom_apply, subst_X hsw]
      exact (constantCoeff_scaledLineAlgHom hT.1 i lam _).trans (hw l)
    · intro l
      rw [AlgHom.comp_apply, substAlgHom_apply, substAlgHom_apply, subst_X hsw, subst_X hsU]
      exact ((constantCoeff_scaledLineAlgHom hT.1 i lam _).trans (hw l)).trans (hU0 l).symm
    · intro m
      rw [AlgHom.comp_apply, substAlgHom_apply, substAlgHom_apply, hU m]
      have := scaledLineAlgHom_coord (b := fun m => subst w (β' m)) hT.2 i lam m
      rw [this, Desingularization.NilpotentDerivations.OrderIdeals.constantCoeff_subst_of_constantCoeff_eq_zero hw]
    · simp only [substAlgHom_apply, Desingularization.NilpotentDerivations.OrderIdeals.constantCoeff_subst_of_constantCoeff_eq_zero hU0]
      rw [det_constantCoeff_pderiv_eq_constantCoeff_jacobian]
      exact isUnit_iff_ne_zero.2 hJ'
  intro g
  have := DFunLike.congr_fun key g
  simpa only [AlgHom.comp_apply, substAlgHom_apply] using this

end

section
variable {P : Type u} [NormedField P] {j : ℕ}

lemma exists_eq_sumExponentEquiv_symm_single (K : Unit ⊕ Unit →₀ ℕ) :
    ∃ k n : ℕ, K = Desingularization.NilpotentDerivations.OrderIdeals.sumExponentEquiv.symm (Finsupp.single () k, Finsupp.single () n) := by
  have h1 : (Desingularization.NilpotentDerivations.OrderIdeals.sumExponentEquiv K).1 = Finsupp.single () ((Desingularization.NilpotentDerivations.OrderIdeals.sumExponentEquiv K).1 ()) := by ext; simp
  have h2 : (Desingularization.NilpotentDerivations.OrderIdeals.sumExponentEquiv K).2 = Finsupp.single () ((Desingularization.NilpotentDerivations.OrderIdeals.sumExponentEquiv K).2 ()) := by ext; simp
  refine ⟨(Desingularization.NilpotentDerivations.OrderIdeals.sumExponentEquiv K).1 (), (Desingularization.NilpotentDerivations.OrderIdeals.sumExponentEquiv K).2 (), ?_⟩
  rw [← h1, ← h2]; simp

lemma sumExponentEquiv_symm_single_eq_zero_iff (k n : ℕ) :
    (Desingularization.NilpotentDerivations.OrderIdeals.sumExponentEquiv.symm (Finsupp.single () k, Finsupp.single () n) : Unit ⊕ Unit →₀ ℕ) = 0 ↔ k = 0 ∧ n = 0 := by
  constructor
  · intro h
    have h1 := DFunLike.congr_fun h (Sum.inl ())
    have h2 := DFunLike.congr_fun h (Sum.inr ())
    simp at h1 h2; exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; ext x; rcases x with x | x <;> simp

noncomputable def lineTaylorExpansion (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (lam : P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Unit ⊕ Unit) P :=
  (Desingularization.NilpotentDerivations.OrderIdeals.taylorExpansion (σ := Unit) (R := P)).comp (scaledLineAlgHom T i lam)

lemma coeff_lineTaylorExpansion (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (lam : P) (k n : ℕ)
    (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : coeff (Desingularization.NilpotentDerivations.OrderIdeals.sumExponentEquiv.symm (Finsupp.single () k, Finsupp.single () n)) (lineTaylorExpansion T i lam h) =
      ((k + n).choose n : P) * PowerSeries.coeff (k + n) (scaledLineAlgHom T i lam h) := by
  rw [lineTaylorExpansion, AlgHom.comp_apply, Desingularization.NilpotentDerivations.OrderIdeals.coeff_taylorExpansion, Desingularization.NilpotentDerivations.OrderIdeals.prodChoose,
    show (Finsupp.single () k + Finsupp.single () n : Unit →₀ ℕ) = Finsupp.single () (k + n) from
      (Finsupp.single_add _ _ _).symm]
  congr 1
  simp

noncomputable def nestedLineExpansion (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (lam : P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* PowerSeries (PowerSeries P) :=
  ((PowerSeries.rescale (PowerSeries.C lam)).comp (PowerSeries.map (scaledLineAlgHom T i lam).toRingHom)).comp
    ((coordinateLineRestriction i).comp T.toRingHom)

lemma coeff_nestedLineExpansion (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (lam : P) (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (n : ℕ) : PowerSeries.coeff n (nestedLineExpansion T i lam h) =
      PowerSeries.C lam ^ n * scaledLineAlgHom T i lam (coeff (Finsupp.single i n) (T h)) := by
  simp [nestedLineExpansion, PowerSeries.coeff_rescale, PowerSeries.coeff_map, coeff_coordinateLineRestriction]

noncomputable def uncurriedNestedLineRingHom (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (lam : P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* MvPowerSeries (Unit ⊕ Unit) P :=
  (Desingularization.NilpotentDerivations.OrderIdeals.curryRingEquiv (σ := Unit) (τ := Unit) (R := P)).symm.toRingHom.comp (nestedLineExpansion T i lam)

lemma coeff_uncurriedNestedLineRingHom (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (lam : P) (k n : ℕ)
    (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : coeff (Desingularization.NilpotentDerivations.OrderIdeals.sumExponentEquiv.symm (Finsupp.single () k, Finsupp.single () n)) (uncurriedNestedLineRingHom T i lam h) =
      lam ^ n * PowerSeries.coeff k (scaledLineAlgHom T i lam (coeff (Finsupp.single i n) (T h))) := by
  rw [uncurriedNestedLineRingHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Desingularization.NilpotentDerivations.OrderIdeals.coeff_curryRingEquiv_symm]
  change PowerSeries.coeff k (PowerSeries.coeff n (nestedLineExpansion T i lam h)) = _
  rw [coeff_nestedLineExpansion, ← map_pow, PowerSeries.coeff_C_mul]

lemma scaledLineAlgHom_C (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (lam r : P) :
    scaledLineAlgHom T i lam (C r) = PowerSeries.C r := by
  rw [show (C r : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) r by simp [MvPowerSeries.algebraMap_apply],
    AlgHom.commutes, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

noncomputable def uncurriedNestedLineAlgHom (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (lam : P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Unit ⊕ Unit) P :=
  { uncurriedNestedLineRingHom T i lam with
    commutes' := fun r => by
      classical
      ext K
      obtain ⟨k, n, rfl⟩ := exists_eq_sumExponentEquiv_symm_single K
      show coeff _ (uncurriedNestedLineRingHom T i lam (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) r)) = _
      rw [coeff_uncurriedNestedLineRingHom, T.commutes]
      simp only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coeff_C, sumExponentEquiv_symm_single_eq_zero_iff]
      rcases n with _ | n
      · simp [scaledLineAlgHom_C, PowerSeries.coeff_C]
      · simp [Finsupp.single_eq_zero] }

lemma coeff_uncurriedNestedLineAlgHom (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (lam : P) (k n : ℕ)
    (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : coeff (Desingularization.NilpotentDerivations.OrderIdeals.sumExponentEquiv.symm (Finsupp.single () k, Finsupp.single () n)) (uncurriedNestedLineAlgHom T i lam h) =
      lam ^ n * PowerSeries.coeff k (scaledLineAlgHom T i lam (coeff (Finsupp.single i n) (T h))) :=
  coeff_uncurriedNestedLineRingHom T i lam k n h

end

section
variable {P : Type u} [NormedField P] {j : ℕ}

lemma sumExponentEquiv_symm_single_zero : (Desingularization.NilpotentDerivations.OrderIdeals.sumExponentEquiv.symm (Finsupp.single () 0, Finsupp.single () 0) : Unit ⊕ Unit →₀ ℕ) = 0 :=
  (sumExponentEquiv_symm_single_eq_zero_iff 0 0).2 ⟨rfl, rfl⟩

lemma constantCoeff_lineTaylorExpansion {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hT0 : ∀ f, constantCoeff (T f) = f)
    (i : Fin j) (lam : P) (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (lineTaylorExpansion T i lam h) = constantCoeff h := by
  have := coeff_lineTaylorExpansion T i lam 0 0 h
  rw [sumExponentEquiv_symm_single_zero, coeff_zero_eq_constantCoeff_apply] at this
  rw [this]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_scaledLineAlgHom hT0]

lemma constantCoeff_uncurriedNestedLineAlgHom {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hT0 : ∀ f, constantCoeff (T f) = f)
    (i : Fin j) (lam : P) (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (uncurriedNestedLineAlgHom T i lam h) = constantCoeff h := by
  have := coeff_uncurriedNestedLineAlgHom T i lam 0 0 h
  rw [sumExponentEquiv_symm_single_zero, coeff_zero_eq_constantCoeff_apply] at this
  rw [this]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_scaledLineAlgHom hT0, coeff_zero_eq_constantCoeff_apply, hT0]

lemma lineTaylorExpansion_coord_eq_uncurriedNestedLineAlgHom {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    (hT : IsTaylorExpansionInCoords β T) (i : Fin j) (lam : P) (m : Fin j) : lineTaylorExpansion T i lam (β m) = uncurriedNestedLineAlgHom T i lam (β m) := by
  classical
  ext K
  obtain ⟨k, n, rfl⟩ := exists_eq_sumExponentEquiv_symm_single K
  rw [coeff_lineTaylorExpansion, coeff_uncurriedNestedLineAlgHom, scaledLineAlgHom_coord hT.2, hT.2 m]
  rcases n with _ | _ | n
  · simp only [Finsupp.single_zero, map_add, coeff_zero_eq_constantCoeff_apply, constantCoeff_C,
      constantCoeff_X, add_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one]
    rw [scaledLineAlgHom_coord hT.2]; simp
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
    have hc : coeff (Finsupp.single i (n + 1 + 1)) (C (β m) + X m : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = 0 := by
      rw [map_add, coeff_C, coeff_X, if_neg h0, if_neg h1, add_zero]
    rw [hc, map_zero, map_zero, mul_zero, map_add, PowerSeries.coeff_C, if_neg h3, zero_add]
    split_ifs
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg h2, mul_zero, mul_zero]
    · rw [map_zero, mul_zero]

theorem lineTaylorExpansion_eq_uncurriedNestedLineAlgHom {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    (hT : IsTaylorExpansionInCoords β T) (hJ : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) ≠ 0) (i : Fin j) (lam : P) :
    lineTaylorExpansion T i lam = uncurriedNestedLineAlgHom T i lam := by
  refine Desingularization.NilpotentDerivations.OrderIdeals.algHom_eq_of_isUnit_jacobian (τ := Unit ⊕ Unit) (R := P) _ _ Desingularization.NilpotentDerivations.OrderIdeals.orderIdeal
    (fun M x y hx hy => by rw [add_comm]; exact Desingularization.NilpotentDerivations.OrderIdeals.mul_mem_orderIdeal_add hx hy)
    (fun x => Desingularization.NilpotentDerivations.OrderIdeals.mem_orderIdeal_zero x) (fun n x h => Desingularization.NilpotentDerivations.OrderIdeals.mem_orderIdeal_of_approx_orderIdeal n x h) ?_ ?_ β (lineTaylorExpansion_coord_eq_uncurriedNestedLineAlgHom hT i lam) ?_
  · intro l; rw [Desingularization.NilpotentDerivations.OrderIdeals.mem_orderIdeal_one_iff, constantCoeff_lineTaylorExpansion hT.1, constantCoeff_X]
  · intro l; rw [constantCoeff_lineTaylorExpansion hT.1, constantCoeff_uncurriedNestedLineAlgHom hT.1]
  · simp only [constantCoeff_uncurriedNestedLineAlgHom hT.1]
    rw [det_constantCoeff_pderiv_eq_constantCoeff_jacobian]
    exact isUnit_iff_ne_zero.2 hJ

end

section
variable {P : Type u} [NormedField P] {j : ℕ}

lemma choose_pow_factorization_ne_zero {p : ℕ} [hp : Fact p.Prime] [CharP P p] {m : ℕ} (hm : m ≠ 0) :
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

theorem coeff_scaledLineAlgHom_eq_zero_of_isKilledByHasseDerivatives {p : ℕ} [Fact p.Prime] [CharP P p] {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    (hT : IsTaylorExpansionInCoords β T) (hJ : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) ≠ 0) (i : Fin j) (lam : P) {N : ℕ} {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hk : IsKilledByHasseDerivatives T i (p ^ N) h) : ∀ n, ¬ p ^ N ∣ n → PowerSeries.coeff n (scaledLineAlgHom T i lam h) = 0 := by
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
  have e : lineTaylorExpansion T i lam h = uncurriedNestedLineAlgHom T i lam h := by rw [lineTaylorExpansion_eq_uncurriedNestedLineAlgHom hT hJ]
  have e2 := congrArg (coeff (Desingularization.NilpotentDerivations.OrderIdeals.sumExponentEquiv.symm (Finsupp.single () (m - p ^ m.factorization p),
    Finsupp.single () (p ^ m.factorization p)))) e
  rw [coeff_lineTaylorExpansion, coeff_uncurriedNestedLineAlgHom, hk _ hq0 hqN, map_zero, map_zero, mul_zero, Nat.sub_add_cancel hqm] at e2
  exact (mul_eq_zero.1 e2).resolve_left (choose_pow_factorization_ne_zero hm0)

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineTaylorExpansion
