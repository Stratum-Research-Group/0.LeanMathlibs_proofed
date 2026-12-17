import Desingularization.Functorial.FormalGroupActions.FormalGroupActions
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
open MvPowerSeries

namespace Desingularization.FunctorialResolution.AlgebraicityOfCharts

open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies.FlattenSeries Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution Desingularization.Functorial.FormalGroupActions

universe u

section

theorem isLocalizationAway_of_injective {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (x : R)
    (hinj : Function.Injective (algebraMap R S)) (hu : IsUnit (algebraMap R S x))
    (hs : ∀ z : S, ∃ (n : R) (m : ℕ), z * algebraMap R S x ^ m = algebraMap R S n) :
    IsLocalization.Away x S := by
  refine (isLocalization_iff_isLocalizationMap _ _).2 ⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, by rw [hinj h]⟩⟩
  · obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 y.2
    rw [← hm, map_pow]; exact hu.pow m
  · obtain ⟨n, m, h⟩ := hs z
    exact ⟨(n, ⟨x ^ m, m, rfl⟩), by simpa [map_pow] using h⟩

def localizationSubring {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (P : R) : Subring S where
  carrier := {x | ∃ (n : R) (m : ℕ), x * φ P ^ m = φ n}
  mul_mem' := by
    rintro a b ⟨n, m, h⟩ ⟨n', m', h'⟩
    exact ⟨n * n', m + m', by rw [map_mul, ← h, ← h', pow_add]; ring⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨n, m, h⟩ ⟨n', m', h'⟩
    exact ⟨n * P ^ m' + n' * P ^ m, m + m', by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← h, ← h', pow_add]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro a ⟨n, m, h⟩
    exact ⟨-n, m, by rw [map_neg, ← h]; ring⟩

theorem map_mem_localizationSubring {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (P n : R) : φ n ∈ localizationSubring φ P :=
  ⟨n, 0, by simp⟩

theorem localizationSubring_mono {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (P c : R) :
    localizationSubring φ P ≤ localizationSubring φ (P * c) := by
  rintro x ⟨n, m, h⟩
  exact ⟨n * c ^ m, m, by rw [map_mul, map_mul, map_pow, ← h, mul_pow]; ring⟩

theorem map_mem_of_C_mem_of_X_mem {σ R S : Type*} [CommRing R] [CommRing S] (φ : MvPolynomial σ R →+* S) (T : Subring S)
    (hC : ∀ a, φ (MvPolynomial.C a) ∈ T) (hX : ∀ i, φ (MvPolynomial.X i) ∈ T) (n : MvPolynomial σ R) : φ n ∈ T := by
  induction n using MvPolynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact T.mul_mem hp (hX i)

end

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {N : ℕ} (A : Subalgebra k K)

noncomputable def polynomialToPowerSeries : MvPolynomial (Fin N) A →+* MvPowerSeries (Fin N) K :=
  (MvPowerSeries.map (algebraMap A K)).comp MvPolynomial.coeToMvPowerSeries.ringHom

theorem coeff_polynomialToPowerSeries (n : MvPolynomial (Fin N) A) (d : Fin N →₀ ℕ) : coeff d (polynomialToPowerSeries A n) = ((n.coeff d : A) : K) := by
  simp [polynomialToPowerSeries, coeff_map, MvPolynomial.coeff_coe]

theorem polynomialToPowerSeries_injective : Function.Injective (polynomialToPowerSeries (N := N) A) := by
  intro a b h
  ext d
  have := congrArg (coeff d) h
  rw [coeff_polynomialToPowerSeries, coeff_polynomialToPowerSeries] at this
  exact this

theorem polynomialToPowerSeries_C (a : A) : polynomialToPowerSeries (N := N) A (MvPolynomial.C a) = C (a : K) := by simp [polynomialToPowerSeries]

theorem polynomialToPowerSeries_X (i : Fin N) : polynomialToPowerSeries (N := N) A (MvPolynomial.X i) = X i := by simp [polynomialToPowerSeries]

theorem constantCoeff_polynomialToPowerSeries (n : MvPolynomial (Fin N) A) : constantCoeff (polynomialToPowerSeries A n) = ((MvPolynomial.constantCoeff n : A) : K) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_polynomialToPowerSeries, MvPolynomial.constantCoeff_eq]

noncomputable def powerSeriesInverse (P : MvPolynomial (Fin N) A) (hP : IsUnit (MvPolynomial.constantCoeff P)) :
    MvPowerSeries (Fin N) K :=
  MvPowerSeries.map (algebraMap A K) (MvPowerSeries.invOfUnit (P : MvPowerSeries (Fin N) A) hP.unit)

theorem polynomialToPowerSeries_mul_powerSeriesInverse (P : MvPolynomial (Fin N) A) (hP : IsUnit (MvPolynomial.constantCoeff P)) :
    polynomialToPowerSeries A P * powerSeriesInverse A P hP = 1 := by
  rw [polynomialToPowerSeries, RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply, powerSeriesInverse, ← map_mul,
    mul_invOfUnit, map_one]
  rw [IsUnit.unit_spec, ← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, MvPolynomial.constantCoeff_eq]

def HasCoeffsIn (x : MvPowerSeries (Fin N) K) : Prop := ∃ y : MvPowerSeries (Fin N) A, x = MvPowerSeries.map (algebraMap A K) y

theorem hasCoeffsIn_polynomialToPowerSeries (n : MvPolynomial (Fin N) A) : HasCoeffsIn A (polynomialToPowerSeries A n) := ⟨n, rfl⟩

theorem hasCoeffsIn_powerSeriesInverse (P : MvPolynomial (Fin N) A) (hP : IsUnit (MvPolynomial.constantCoeff P)) : HasCoeffsIn A (powerSeriesInverse A P hP) :=
  ⟨_, rfl⟩

theorem hasCoeffsIn_mul {x y : MvPowerSeries (Fin N) K} (hx : HasCoeffsIn A x) (hy : HasCoeffsIn A y) : HasCoeffsIn A (x * y) := by
  obtain ⟨x', rfl⟩ := hx; obtain ⟨y', rfl⟩ := hy; exact ⟨x' * y', (map_mul _ _ _).symm⟩

theorem hasCoeffsIn_pow {x : MvPowerSeries (Fin N) K} (hx : HasCoeffsIn A x) (m : ℕ) : HasCoeffsIn A (x ^ m) := by
  obtain ⟨x', rfl⟩ := hx; exact ⟨x' ^ m, (map_pow _ _ _).symm⟩

theorem coefIn_of_hasCoeffsIn {x : MvPowerSeries (Fin N) K} (hx : HasCoeffsIn A x) : _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (A : Set K) x := by
  obtain ⟨y, rfl⟩ := hx; intro d; rw [coeff_map]; exact (coeff d y).2

end

section

noncomputable def diagonalVariables (σ : Type) : σ ⊕ σ → MvPowerSeries σ K := Sum.elim X X

theorem constantCoeff_diagonalVariables {σ : Type} (j : σ ⊕ σ) : constantCoeff (diagonalVariables (K := K) σ j) = 0 := by cases j <;> simp [diagonalVariables]

noncomputable def diagonalTwist {σ : Type} [Fintype σ] (Φ : K →ₐ[k] MvPowerSeries σ K) :
    MvPowerSeries σ K →ₐ[k] MvPowerSeries σ K :=
  (Desingularization.Functorial.FormalGroupActions.substAlg (k := k) (hasSubst_of_constantCoeff_zero (constantCoeff_diagonalVariables (K := K) (σ := σ)))).comp (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom Φ)

theorem diagonalTwist_apply {σ : Type} [Fintype σ] (Φ : K →ₐ[k] MvPowerSeries σ K) (F : MvPowerSeries σ K) :
    diagonalTwist Φ F = subst (diagonalVariables σ) (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom Φ F) := by
  rw [diagonalTwist, AlgHom.comp_apply, Desingularization.Functorial.FormalGroupActions.substAlg_apply]

theorem diagonalTwist_C {σ : Type} [Fintype σ] (Φ : K →ₐ[k] MvPowerSeries σ K) (f : K) : diagonalTwist Φ (C f) = Φ f := by
  rw [diagonalTwist_apply, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom_C, Desingularization.Functorial.FormalGroupActions.flatten_C_eq,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inl) (hasSubst_of_constantCoeff_zero constantCoeff_diagonalVariables)]
  have : (fun m => subst (diagonalVariables (K := K) σ) (X (Sum.inl m) : MvPowerSeries (σ ⊕ σ) K)) = X := by
    funext m; rw [subst_X (hasSubst_of_constantCoeff_zero constantCoeff_diagonalVariables)]; rfl
  rw [this, subst_self]; rfl

theorem diagonalTwist_X {σ : Type} [Fintype σ] (Φ : K →ₐ[k] MvPowerSeries σ K) (i : σ) : diagonalTwist Φ (X i) = X i := by
  rw [diagonalTwist_apply, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom_X, subst_X (hasSubst_of_constantCoeff_zero constantCoeff_diagonalVariables)]; rfl

end

section
variable (q : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) (A : Subalgebra k K)

noncomputable def presentationEval : MvPolynomial (Fin q.N) A →+* MvPowerSeries (Fin q.N) K :=
  MvPolynomial.eval₂Hom (q.τ.toRingHom.comp (algebraMap A K)) X

theorem presentationEval_C (a : A) : presentationEval q A (MvPolynomial.C a) = q.τ a := by simp [presentationEval]

theorem presentationEval_X (i : Fin q.N) : presentationEval q A (MvPolynomial.X i) = X i := by simp [presentationEval]

theorem constantCoeff_presentationEval (n : MvPolynomial (Fin q.N) A) :
    constantCoeff (presentationEval q A n) = ((MvPolynomial.constantCoeff n : A) : K) := by
  induction n using MvPolynomial.induction_on with
  | C a => rw [presentationEval_C, q.id0, MvPolynomial.constantCoeff_C]
  | add p r hp hr => simp only [map_add, hp, hr, Subalgebra.coe_add]
  | mul_X p i hp => simp only [map_mul, hp, presentationEval_X, constantCoeff_X, MvPolynomial.constantCoeff_X, mul_zero,
      ZeroMemClass.coe_zero]

theorem diagonalTwist_polynomialToPowerSeries (n : MvPolynomial (Fin q.N) A) : diagonalTwist q.τ (polynomialToPowerSeries A n) = presentationEval q A n := by
  have : (diagonalTwist q.τ).toRingHom.comp (polynomialToPowerSeries A) = presentationEval q A := by
    apply MvPolynomial.ringHom_ext
    · intro a
      show diagonalTwist q.τ (polynomialToPowerSeries A (MvPolynomial.C a)) = presentationEval q A (MvPolynomial.C a)
      rw [polynomialToPowerSeries_C, diagonalTwist_C, presentationEval_C]
    · intro i
      show diagonalTwist q.τ (polynomialToPowerSeries A (MvPolynomial.X i)) = presentationEval q A (MvPolynomial.X i)
      rw [polynomialToPowerSeries_X, diagonalTwist_X, presentationEval_X]
  exact congrArg (fun φ => φ n) this

noncomputable def negVariables (σ : Type) : σ → MvPowerSeries σ K := fun i => -X i

theorem constantCoeff_negVariables {σ : Type} (i : σ) : constantCoeff (negVariables (K := K) σ i) = 0 := by simp [negVariables]

noncomputable def negatedAction : K →ₐ[k] MvPowerSeries (Fin q.N) K :=
  (Desingularization.Functorial.FormalGroupActions.substAlg (k := k) (hasSubst_of_constantCoeff_zero (constantCoeff_negVariables (K := K) (σ := Fin q.N)))).comp q.τ

theorem negatedAction_apply (f : K) : negatedAction q f = subst (negVariables (Fin q.N)) (q.τ f) := by rw [negatedAction, AlgHom.comp_apply, Desingularization.Functorial.FormalGroupActions.substAlg_apply]

theorem constantCoeff_additiveLaw (i : Fin q.N) :
    constantCoeff (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin q.N ⊕ Fin q.N) K) = 0 := by simp

theorem action_action_eq_additiveLaw (hT : q.T = 0) (hG : q.IsGroupLaw) (f : K) :
    Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom q.τ (q.τ f) = subst (fun i => (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin q.N ⊕ Fin q.N) K))
      (q.τ f) := by
  rw [← Desingularization.SemistableReduction.BallFamilies.FlattenSeries.compExpand_eq_flattenMapAlgHom, hG f]; congr 1; funext i; simp [hT]

theorem diagonalTwist_action_negatedAction (hT : q.T = 0) (hG : q.IsGroupLaw) (f : K) : diagonalTwist q.τ (negatedAction q f) = C f := by
  have hβ : ∀ i : Fin q.N, constantCoeff (-X i : MvPowerSeries (Fin q.N) k) = 0 := fun i => by simp
  have e := Desingularization.Functorial.FormalGroupActions.doubleCoord_subst_right q.τ q.τ (fun i : Fin q.N => (-X i : MvPowerSeries (Fin q.N) k)) hβ f
  have hm : (fun i : Fin q.N => map (algebraMap k K) (-X i : MvPowerSeries (Fin q.N) k)) = negVariables (Fin q.N) := by
    funext i; simp [negVariables]
  rw [Desingularization.SemistableReduction.BallFamilies.FlattenSeries.compExpand_eq_flattenMapAlgHom, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.compExpand_eq_flattenMapAlgHom, action_action_eq_additiveLaw q hT hG] at e
  simp only [hm] at e
  have h1 : ∀ j, constantCoeff ((Sum.elim (fun m => (X (Sum.inl m) : MvPowerSeries (Fin q.N ⊕ Fin q.N) K))
      (fun i => subst (fun m => X (Sum.inr m) : Fin q.N → MvPowerSeries (Fin q.N ⊕ Fin q.N) K)
        (map (algebraMap k K) (-X i : MvPowerSeries (Fin q.N) k)))) j) = 0 := by
    intro j; cases j with
    | inl m => simp
    | inr m => exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inr) Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inr (Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (hβ m))
  have hE := hasSubst_of_constantCoeff_zero h1
  have hdg := hasSubst_of_constantCoeff_zero (constantCoeff_diagonalVariables (K := K) (σ := Fin q.N))
  have hX : ∀ m : Fin q.N, subst (fun m => X (Sum.inr m) : Fin q.N → MvPowerSeries (Fin q.N ⊕ Fin q.N) K)
      (map (algebraMap k K) (-X m : MvPowerSeries (Fin q.N) k)) = -X (Sum.inr m) := by
    intro m
    rw [map_neg, MvPowerSeries.map_X, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inr), map_neg,
      coe_substAlgHom, subst_X (hasSubst_of_constantCoeff_zero Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inr)]
  have hc : ∀ s : Fin q.N, subst (diagonalVariables (K := K) (Fin q.N)) (subst (Sum.elim (fun m => (X (Sum.inl m) :
      MvPowerSeries (Fin q.N ⊕ Fin q.N) K)) (fun i => subst (fun m => X (Sum.inr m) :
        Fin q.N → MvPowerSeries (Fin q.N ⊕ Fin q.N) K) (map (algebraMap k K) (-X i : MvPowerSeries (Fin q.N) k))))
        (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (Fin q.N ⊕ Fin q.N) K)) = 0 := by
    intro s
    rw [subst_add hE, subst_X hE, subst_X hE, Sum.elim_inl, Sum.elim_inr, hX, ← coe_substAlgHom hdg, map_add,
      map_neg, coe_substAlgHom, subst_X hdg, subst_X hdg]
    simp [diagonalVariables]
  have h2 : HasSubst (fun s : Fin q.N => subst (Sum.elim (fun m => (X (Sum.inl m) :
      MvPowerSeries (Fin q.N ⊕ Fin q.N) K)) (fun i => subst (fun m => X (Sum.inr m) :
        Fin q.N → MvPowerSeries (Fin q.N ⊕ Fin q.N) K) (map (algebraMap k K) (-X i : MvPowerSeries (Fin q.N) k))))
        (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (Fin q.N ⊕ Fin q.N) K)) :=
    hasSubst_of_constantCoeff_zero fun s => constantCoeff_subst_eq_zero hE h1 (constantCoeff_additiveLaw q s)
  rw [diagonalTwist_apply, negatedAction_apply, e,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_additiveLaw q)) hE, subst_comp_subst_apply h2 hdg]
  simp only [hc]
  rw [show (fun _ : Fin q.N => (0 : MvPowerSeries (Fin q.N) K)) = 0 from rfl, subst_zero_eq_C_constantCoeff, q.id0]
  simp

theorem diagonalTwist_negatedAction_action (hT : q.T = 0) (hG : q.IsGroupLaw) (f : K) : diagonalTwist (negatedAction q) (q.τ f) = C f := by
  have e := Desingularization.Functorial.FormalGroupActions.doubleCoord_subst_left q.τ q.τ (negVariables (K := K) (Fin q.N)) constantCoeff_negVariables f
  have ht : (fun c => subst (negVariables (K := K) (Fin q.N)) (q.τ c)) = ⇑(negatedAction q) := by funext c; rw [negatedAction_apply]
  rw [ht, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.compExpand_eq_flattenMapAlgHom, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.compExpand_eq_flattenMapAlgHom, action_action_eq_additiveLaw q hT hG] at e
  have h1 : ∀ j, constantCoeff ((Sum.elim (fun i => subst (fun m => X (Sum.inl m) :
      Fin q.N → MvPowerSeries (Fin q.N ⊕ Fin q.N) K) (negVariables (K := K) (Fin q.N) i))
      (fun m => (X (Sum.inr m) : MvPowerSeries (Fin q.N ⊕ Fin q.N) K))) j) = 0 := by
    intro j; cases j with
    | inl m => exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inl) Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inl (constantCoeff_negVariables m)
    | inr m => simp
  have hE := hasSubst_of_constantCoeff_zero h1
  have hdg := hasSubst_of_constantCoeff_zero (constantCoeff_diagonalVariables (K := K) (σ := Fin q.N))
  have hX : ∀ m : Fin q.N, subst (fun m => X (Sum.inl m) : Fin q.N → MvPowerSeries (Fin q.N ⊕ Fin q.N) K)
      (negVariables (K := K) (Fin q.N) m) = -X (Sum.inl m) := by
    intro m
    show subst _ (-X m : MvPowerSeries (Fin q.N) K) = _
    rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inl), map_neg,
      coe_substAlgHom, subst_X (hasSubst_of_constantCoeff_zero Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inl)]
  have hc : ∀ s : Fin q.N, subst (diagonalVariables (K := K) (Fin q.N)) (subst (Sum.elim (fun i => subst (fun m => X (Sum.inl m) :
      Fin q.N → MvPowerSeries (Fin q.N ⊕ Fin q.N) K) (negVariables (K := K) (Fin q.N) i))
      (fun m => (X (Sum.inr m) : MvPowerSeries (Fin q.N ⊕ Fin q.N) K)))
        (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (Fin q.N ⊕ Fin q.N) K)) = 0 := by
    intro s
    rw [subst_add hE, subst_X hE, subst_X hE, Sum.elim_inl, Sum.elim_inr, hX, ← coe_substAlgHom hdg, map_add,
      map_neg, coe_substAlgHom, subst_X hdg, subst_X hdg]
    simp [diagonalVariables]
  have h2 : HasSubst (fun s : Fin q.N => subst (Sum.elim (fun i => subst (fun m => X (Sum.inl m) :
      Fin q.N → MvPowerSeries (Fin q.N ⊕ Fin q.N) K) (negVariables (K := K) (Fin q.N) i))
      (fun m => (X (Sum.inr m) : MvPowerSeries (Fin q.N ⊕ Fin q.N) K)))
        (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (Fin q.N ⊕ Fin q.N) K)) :=
    hasSubst_of_constantCoeff_zero fun s => constantCoeff_subst_eq_zero hE h1 (constantCoeff_additiveLaw q s)
  rw [diagonalTwist_apply, e, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_additiveLaw q)) hE,
    subst_comp_subst_apply h2 hdg]
  simp only [hc]
  rw [show (fun _ : Fin q.N => (0 : MvPowerSeries (Fin q.N) K)) = 0 from rfl, subst_zero_eq_C_constantCoeff, q.id0]
  simp

theorem diagonalTwist_comp_negated_polynomialToPowerSeries (hT : q.T = 0) (hG : q.IsGroupLaw) (n : MvPolynomial (Fin q.N) A) :
    diagonalTwist q.τ (diagonalTwist (negatedAction q) (polynomialToPowerSeries A n)) = polynomialToPowerSeries A n := by
  have : ((diagonalTwist q.τ).comp (diagonalTwist (negatedAction q))).toRingHom.comp (polynomialToPowerSeries A) = polynomialToPowerSeries A := by
    apply MvPolynomial.ringHom_ext
    · intro a
      show diagonalTwist q.τ (diagonalTwist (negatedAction q) (polynomialToPowerSeries A (MvPolynomial.C a))) = polynomialToPowerSeries A (MvPolynomial.C a)
      rw [polynomialToPowerSeries_C, diagonalTwist_C, diagonalTwist_action_negatedAction q hT hG]
    · intro i
      show diagonalTwist q.τ (diagonalTwist (negatedAction q) (polynomialToPowerSeries A (MvPolynomial.X i))) = polynomialToPowerSeries A (MvPolynomial.X i)
      rw [polynomialToPowerSeries_X, diagonalTwist_X, diagonalTwist_X]
  exact congrArg (fun φ => φ n) this

theorem diagonalTwist_negated_comp_polynomialToPowerSeries (hT : q.T = 0) (hG : q.IsGroupLaw) (n : MvPolynomial (Fin q.N) A) :
    diagonalTwist (negatedAction q) (diagonalTwist q.τ (polynomialToPowerSeries A n)) = polynomialToPowerSeries A n := by
  have : ((diagonalTwist (negatedAction q)).comp (diagonalTwist q.τ)).toRingHom.comp (polynomialToPowerSeries A) = polynomialToPowerSeries A := by
    apply MvPolynomial.ringHom_ext
    · intro a
      show diagonalTwist (negatedAction q) (diagonalTwist q.τ (polynomialToPowerSeries A (MvPolynomial.C a))) = polynomialToPowerSeries A (MvPolynomial.C a)
      rw [polynomialToPowerSeries_C, diagonalTwist_C, diagonalTwist_negatedAction_action q hT hG]
    · intro i
      show diagonalTwist (negatedAction q) (diagonalTwist q.τ (polynomialToPowerSeries A (MvPolynomial.X i))) = polynomialToPowerSeries A (MvPolynomial.X i)
      rw [polynomialToPowerSeries_X, diagonalTwist_X, diagonalTwist_X]
  exact congrArg (fun φ => φ n) this

theorem presentationEval_injective (hT : q.T = 0) (hG : q.IsGroupLaw) : Function.Injective (presentationEval q A) := by
  intro a b h
  apply polynomialToPowerSeries_injective A
  rw [← diagonalTwist_negated_comp_polynomialToPowerSeries q A hT hG a, ← diagonalTwist_negated_comp_polynomialToPowerSeries q A hT hG b, diagonalTwist_polynomialToPowerSeries, diagonalTwist_polynomialToPowerSeries, h]

noncomputable def negVariablesPolynomial : MvPolynomial (Fin q.N) A →+* MvPolynomial (Fin q.N) A :=
  (MvPolynomial.aeval (R := A) (fun i : Fin q.N => -MvPolynomial.X i)).toRingHom

theorem subst_negVariables_polynomialToPowerSeries (n : MvPolynomial (Fin q.N) A) :
    subst (negVariables (K := K) (Fin q.N)) (polynomialToPowerSeries A n) = polynomialToPowerSeries A (negVariablesPolynomial q A n) := by
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_negVariables (K := K) (σ := Fin q.N))
  have : (substAlgHom (R := K) hs).toRingHom.comp (polynomialToPowerSeries A) = (polynomialToPowerSeries A).comp (negVariablesPolynomial q A) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      show substAlgHom hs (polynomialToPowerSeries A (MvPolynomial.C a)) = polynomialToPowerSeries A (negVariablesPolynomial q A (MvPolynomial.C a))
      rw [polynomialToPowerSeries_C, coe_substAlgHom, subst_C]
      simp [negVariablesPolynomial, polynomialToPowerSeries_C]
    · intro i
      show substAlgHom hs (polynomialToPowerSeries A (MvPolynomial.X i)) = polynomialToPowerSeries A (negVariablesPolynomial q A (MvPolynomial.X i))
      rw [polynomialToPowerSeries_X, coe_substAlgHom, subst_X hs]
      simp [negVariablesPolynomial, polynomialToPowerSeries_X, negVariables]
  have h := congrArg (fun φ => φ n) this
  simpa [coe_substAlgHom] using h

theorem constantCoeff_negVariablesPolynomial (n : MvPolynomial (Fin q.N) A) :
    MvPolynomial.constantCoeff (negVariablesPolynomial q A n) = MvPolynomial.constantCoeff n := by
  have : MvPolynomial.constantCoeff.comp (negVariablesPolynomial q A) = MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [negVariablesPolynomial]
    · intro i; simp [negVariablesPolynomial]
  exact congrArg (fun φ => φ n) this

noncomputable def localizedPowerSeriesSubalgebra (P : MvPolynomial (Fin q.N) A) : Subalgebra k (MvPowerSeries (Fin q.N) K) :=
  { (localizationSubring (polynomialToPowerSeries (N := q.N) A) P).toSubsemiring with
    algebraMap_mem' := fun c => ⟨MvPolynomial.C (algebraMap k A c), 0, by
      rw [pow_zero, mul_one, polynomialToPowerSeries_C, MvPowerSeries.algebraMap_apply]; simp⟩ }

theorem algebraic_of_regular_denominator (hT : q.T = 0) (hG : q.IsGroupLaw) (H : MvPolynomial (Fin q.N) A)
    (hH : IsUnit (MvPolynomial.constantCoeff H))
    (hreg : ∀ f ∈ A, ∃ (n : MvPolynomial (Fin q.N) A) (m : ℕ), q.τ f * polynomialToPowerSeries A H ^ m = polynomialToPowerSeries A n) :
    q.IsAlgebraicOn A := by
  classical
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_negVariables (K := K) (σ := Fin q.N))
  have hθH : ∀ n, presentationEval q A n ∈ localizationSubring (polynomialToPowerSeries A) H :=
    map_mem_of_C_mem_of_X_mem (presentationEval q A) (localizationSubring (polynomialToPowerSeries A) H) (fun a => by rw [presentationEval_C]; exact hreg a a.2)
      (fun i => by rw [presentationEval_X, ← polynomialToPowerSeries_X A]; exact map_mem_localizationSubring _ _ _)
  have hτn : ∀ a : A, negatedAction q a ∈ localizationSubring (polynomialToPowerSeries A) (negVariablesPolynomial q A H) := by
    intro a; obtain ⟨n, m, h⟩ := hreg a a.2
    refine ⟨negVariablesPolynomial q A n, m, ?_⟩
    have := congrArg (Desingularization.Functorial.FormalGroupActions.substAlg (k := k) hs) h
    rwa [map_mul, map_pow, Desingularization.Functorial.FormalGroupActions.substAlg_apply, Desingularization.Functorial.FormalGroupActions.substAlg_apply, Desingularization.Functorial.FormalGroupActions.substAlg_apply, subst_negVariables_polynomialToPowerSeries, subst_negVariables_polynomialToPowerSeries, ← negatedAction_apply] at this
  have hθn : ∀ n, diagonalTwist (negatedAction q) (polynomialToPowerSeries A n) ∈ localizationSubring (polynomialToPowerSeries A) (negVariablesPolynomial q A H) :=
    map_mem_of_C_mem_of_X_mem ((diagonalTwist (negatedAction q)).toRingHom.comp (polynomialToPowerSeries A)) (localizationSubring (polynomialToPowerSeries A) (negVariablesPolynomial q A H))
      (fun a => by
        show diagonalTwist (negatedAction q) (polynomialToPowerSeries A (MvPolynomial.C a)) ∈ _
        rw [polynomialToPowerSeries_C, diagonalTwist_C]; exact hτn a)
      (fun i => by
        show diagonalTwist (negatedAction q) (polynomialToPowerSeries A (MvPolynomial.X i)) ∈ _
        rw [polynomialToPowerSeries_X, diagonalTwist_X, ← polynomialToPowerSeries_X A]; exact map_mem_localizationSubring _ _ _)
  obtain ⟨Nt, M, hN⟩ := hθn H
  have hN' : polynomialToPowerSeries A H * presentationEval q A (negVariablesPolynomial q A H) ^ M = presentationEval q A Nt := by
    have := congrArg (diagonalTwist q.τ) hN
    rwa [map_mul, map_pow, diagonalTwist_comp_negated_polynomialToPowerSeries q A hT hG, diagonalTwist_polynomialToPowerSeries, diagonalTwist_polynomialToPowerSeries] at this
  have hCf : ∀ a : A, ∃ n m, C (a : K) * presentationEval q A (negVariablesPolynomial q A H) ^ m = presentationEval q A n := by
    intro a; obtain ⟨n, m, h⟩ := hτn a
    refine ⟨n, m, ?_⟩
    have := congrArg (diagonalTwist q.τ) h
    rwa [map_mul, map_pow, diagonalTwist_action_negatedAction q hT hG, diagonalTwist_polynomialToPowerSeries, diagonalTwist_polynomialToPowerSeries] at this
  obtain ⟨c, j, hc⟩ := hθH (negVariablesPolynomial q A H * Nt)
  have hccN : MvPolynomial.constantCoeff Nt =
      MvPolynomial.constantCoeff H * MvPolynomial.constantCoeff H ^ M := by
    have := congrArg constantCoeff hN'
    rw [map_mul, map_pow, constantCoeff_polynomialToPowerSeries, constantCoeff_presentationEval, constantCoeff_presentationEval, constantCoeff_negVariablesPolynomial] at this
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
    exact this.symm
  have hccc : MvPolynomial.constantCoeff c =
      (MvPolynomial.constantCoeff H * MvPolynomial.constantCoeff Nt) * MvPolynomial.constantCoeff H ^ j := by
    have := congrArg constantCoeff hc
    rw [map_mul, map_pow, constantCoeff_polynomialToPowerSeries, constantCoeff_presentationEval, constantCoeff_polynomialToPowerSeries, map_mul, constantCoeff_negVariablesPolynomial] at this
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
    exact this.symm
  have hH₂u : IsUnit (MvPolynomial.constantCoeff (H * c)) := by
    rw [map_mul, hccc, hccN]
    exact hH.mul ((hH.mul (hH.mul (hH.pow M))).mul (hH.pow j))
  have hu₂ := polynomialToPowerSeries_mul_powerSeriesInverse A (H * c) hH₂u
  have huH := polynomialToPowerSeries_mul_powerSeriesInverse A H hH
  have hιB : ∀ n, polynomialToPowerSeries A n ∈ localizedPowerSeriesSubalgebra q A (H * c) := fun n => map_mem_localizationSubring _ _ _
  have hθB : ∀ n, presentationEval q A n ∈ localizedPowerSeriesSubalgebra q A (H * c) := fun n => localizationSubring_mono _ H c (hθH n)
  have hu₂B : powerSeriesInverse A (H * c) hH₂u ∈ localizedPowerSeriesSubalgebra q A (H * c) := ⟨1, 1, by rw [pow_one, mul_comm, hu₂, map_one]⟩
  let s : MvPolynomial (Fin q.N) A →+* localizedPowerSeriesSubalgebra q A (H * c) := (polynomialToPowerSeries A).codRestrict (localizedPowerSeriesSubalgebra q A (H * c)) hιB
  let t : MvPolynomial (Fin q.N) A →+* localizedPowerSeriesSubalgebra q A (H * c) := (presentationEval q A).codRestrict (localizedPowerSeriesSubalgebra q A (H * c)) hθB
  have hsU : IsUnit (s (H * c)) :=
    IsUnit.of_mul_eq_one (⟨_, hu₂B⟩ : localizedPowerSeriesSubalgebra q A (H * c)) (Subtype.ext hu₂)
  have e2 : polynomialToPowerSeries A (H * c) = polynomialToPowerSeries A H * polynomialToPowerSeries A c := map_mul _ _ _
  have hwB : polynomialToPowerSeries A H ^ (j + 1) * powerSeriesInverse A (H * c) hH₂u ∈ localizedPowerSeriesSubalgebra q A (H * c) :=
    ⟨H ^ (j + 1), 1, by rw [pow_one, mul_assoc, mul_comm (powerSeriesInverse A (H * c) hH₂u), hu₂, mul_one, map_pow]⟩
  have hGw : presentationEval q A (negVariablesPolynomial q A H * Nt) * (polynomialToPowerSeries A H ^ (j + 1) * powerSeriesInverse A (H * c) hH₂u) = 1 := by
    rw [e2] at hu₂
    linear_combination (polynomialToPowerSeries A H * powerSeriesInverse A (H * c) hH₂u) * hc + hu₂
  have htU : IsUnit (t (negVariablesPolynomial q A H * Nt)) :=
    IsUnit.of_mul_eq_one (⟨_, hwB⟩ : localizedPowerSeriesSubalgebra q A (H * c)) (Subtype.ext hGw)
  have hιT : ∀ n, polynomialToPowerSeries A n ∈ localizationSubring (presentationEval q A) (negVariablesPolynomial q A H * Nt) :=
    map_mem_of_C_mem_of_X_mem (polynomialToPowerSeries A) _ (fun a => by
        obtain ⟨n, m, h⟩ := hCf a
        refine ⟨n * Nt ^ m, m, ?_⟩
        rw [polynomialToPowerSeries_C, map_mul, mul_pow, ← mul_assoc, h, map_mul, map_pow])
      (fun i => by rw [polynomialToPowerSeries_X, ← presentationEval_X q A]; exact map_mem_localizationSubring _ _ _)
  have e3 : powerSeriesInverse A H hH * presentationEval q A (negVariablesPolynomial q A H * Nt) = presentationEval q A (negVariablesPolynomial q A H) ^ (M + 1) := by
    rw [map_mul]
    linear_combination (presentationEval q A (negVariablesPolynomial q A H) ^ (M + 1)) * huH - (powerSeriesInverse A H hH * presentationEval q A (negVariablesPolynomial q A H)) * hN'
  have hpow : (polynomialToPowerSeries A H * powerSeriesInverse A H hH) ^ (j + 1) = 1 := by rw [huH, one_pow]
  have e4 : powerSeriesInverse A (H * c) hH₂u * presentationEval q A (negVariablesPolynomial q A H * Nt) = powerSeriesInverse A H hH ^ (j + 1) := by
    have hu₂' := hu₂
    rw [e2] at hu₂'
    linear_combination (-(powerSeriesInverse A (H * c) hH₂u * presentationEval q A (negVariablesPolynomial q A H * Nt))) * hpow +
      (powerSeriesInverse A H hH ^ (j + 1)) * hu₂' + (powerSeriesInverse A H hH ^ (j + 1) * powerSeriesInverse A (H * c) hH₂u * polynomialToPowerSeries A H) * hc
  have hu₂T : powerSeriesInverse A (H * c) hH₂u ∈ localizationSubring (presentationEval q A) (negVariablesPolynomial q A H * Nt) := by
    refine ⟨negVariablesPolynomial q A H ^ ((M + 1) * (j + 1)), j + 2, ?_⟩
    calc powerSeriesInverse A (H * c) hH₂u * presentationEval q A (negVariablesPolynomial q A H * Nt) ^ (j + 2)
        = (powerSeriesInverse A (H * c) hH₂u * presentationEval q A (negVariablesPolynomial q A H * Nt)) * presentationEval q A (negVariablesPolynomial q A H * Nt) ^ (j + 1) := by ring
      _ = (powerSeriesInverse A H hH * presentationEval q A (negVariablesPolynomial q A H * Nt)) ^ (j + 1) := by rw [e4]; ring
      _ = presentationEval q A (negVariablesPolynomial q A H ^ ((M + 1) * (j + 1))) := by rw [e3, map_pow, pow_mul]
  have hBform : ∀ b ∈ localizedPowerSeriesSubalgebra q A (H * c), ∃ n m, b = polynomialToPowerSeries A n * powerSeriesInverse A (H * c) hH₂u ^ m := by
    rintro b ⟨n, m, h⟩
    refine ⟨n, m, ?_⟩
    rw [← h, mul_assoc, ← mul_pow, hu₂, one_pow, mul_one]
  have hBt : ∀ b ∈ localizedPowerSeriesSubalgebra q A (H * c), ∃ n m, b * presentationEval q A (negVariablesPolynomial q A H * Nt) ^ m = presentationEval q A n := by
    intro b hb
    obtain ⟨n, m, rfl⟩ := hBform b hb
    exact (localizationSubring (presentationEval q A) (negVariablesPolynomial q A H * Nt)).mul_mem (hιT n)
      ((localizationSubring (presentationEval q A) (negVariablesPolynomial q A H * Nt)).pow_mem hu₂T m)
  have hs_inj : Function.Injective s := fun a b h => polynomialToPowerSeries_injective A (congrArg Subtype.val h)
  have ht_inj : Function.Injective t := fun a b h => presentationEval_injective q A hT hG (congrArg Subtype.val h)
  have hsE : s.Etale := by
    let _ := s.toAlgebra
    have : IsLocalization.Away (H * c) (localizedPowerSeriesSubalgebra q A (H * c)) := isLocalizationAway_of_injective (H * c) hs_inj hsU (fun z => by
      obtain ⟨n, m, h⟩ := z.2
      exact ⟨n, m, Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_pow]; exact h)⟩)
    exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (H * c))
  have htE : t.Etale := by
    let _ := t.toAlgebra
    have : IsLocalization.Away (negVariablesPolynomial q A H * Nt) (localizedPowerSeriesSubalgebra q A (H * c)) :=
      isLocalizationAway_of_injective (negVariablesPolynomial q A H * Nt) ht_inj htU (fun z => by
        obtain ⟨n, m, h⟩ := hBt z z.2
        exact ⟨n, m, Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_pow]; exact h)⟩)
    exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (negVariablesPolynomial q A H * Nt))
  refine ⟨hT ▸ A.zero_mem, localizedPowerSeriesSubalgebra q A (H * c), s, t, ?_, fun i => polynomialToPowerSeries_X A i, fun i => presentationEval_X q A i,
    fun a => polynomialToPowerSeries_C A a, fun a => presentationEval_C q A a, hsE, htE, ?_⟩
  · intro b hb
    obtain ⟨n, m, rfl⟩ := hBform b hb
    exact coefIn_of_hasCoeffsIn A (hasCoeffsIn_mul A (hasCoeffsIn_polynomialToPowerSeries A n) (hasCoeffsIn_pow A (hasCoeffsIn_powerSeriesInverse A _ _) m))
  · intro qq hq _ b
    refine ⟨?_, ?_⟩
    · obtain ⟨n, m, h⟩ := b.2
      refine ⟨n, (H * c) ^ m, fun hmem => hq.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (by
        rw [map_pow]; exact hsU.pow m)), ?_⟩
      have : s ((H * c) ^ m) * b - s n = 0 := Subtype.ext (by
        rw [Subalgebra.coe_sub, Subalgebra.coe_mul, ZeroMemClass.coe_zero]
        show polynomialToPowerSeries A ((H * c) ^ m) * (b : MvPowerSeries (Fin q.N) K) - polynomialToPowerSeries A n = 0
        rw [← h, map_pow]; ring)
      rw [this]; exact qq.zero_mem
    · obtain ⟨n, m, h⟩ := hBt b b.2
      refine ⟨n, (negVariablesPolynomial q A H * Nt) ^ m, fun hmem => hq.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (by
        rw [map_pow]; exact htU.pow m)), ?_⟩
      have : t ((negVariablesPolynomial q A H * Nt) ^ m) * b - t n = 0 := Subtype.ext (by
        rw [Subalgebra.coe_sub, Subalgebra.coe_mul, ZeroMemClass.coe_zero]
        show presentationEval q A ((negVariablesPolynomial q A H * Nt) ^ m) * (b : MvPowerSeries (Fin q.N) K) - presentationEval q A n = 0
        rw [← h, map_pow]; ring)
      rw [this]; exact qq.zero_mem

end

section
open Desingularization.FunctorialResolution.VectorExtensionGroup
variable {r L : ℕ}

noncomputable def evalPowerSeries {N : ℕ} (cc : Coordinate r L → MvPolynomial (Fin N) k) :
    MvPolynomial (Coordinate r L) K →+* MvPowerSeries (Fin N) K :=
  (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin N) (R := K)).comp
    (MvPolynomial.eval₂Hom MvPolynomial.C fun x => MvPolynomial.map (algebraMap k K) (cc x))

def IsRestrictionOfAction (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (q : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) (cc : Coordinate r L → MvPolynomial (Fin q.N) k) : Prop :=
  (∀ x, MvPolynomial.constantCoeff (cc x) = identityValue x) ∧
  ∀ (f : K) (P Q : MvPolynomial (Coordinate r L) K),
    α f * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) Q = algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) P →
      q.τ f * evalPowerSeries cc Q = evalPowerSeries cc P

theorem map_identityValue {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Coordinate r L) :
    φ (identityValue x) = identityValue x := by
  cases x with
  | linear a b => simp only [identityValue]; split_ifs <;> simp
  | firstTorus => simp [identityValue]
  | secondTorus => simp [identityValue]
  | translation l => simp [identityValue]

theorem eval_identity_determinant (R : Type*) [CommRing R] : MvPolynomial.eval (identityValue (r := r) (L := L)) (determinant r L R) = 1 := by
  rw [determinant, map_mul, map_mul, RingHom.map_det, MvPolynomial.eval_X, MvPolynomial.eval_X]
  have : (MvPolynomial.eval (identityValue (r := r) (L := L))).mapMatrix
      (Matrix.of fun a b : Fin r => (MvPolynomial.X (Coordinate.linear a b) : MvPolynomial (Coordinate r L) R)) = 1 := by
    ext a b; simp [identityValue, Matrix.one_apply]
  rw [this]; simp [identityValue]

theorem map_determinant {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    MvPolynomial.map φ (determinant r L R) = determinant r L S := by
  rw [determinant, determinant, map_mul, map_mul, RingHom.map_det, MvPolynomial.map_X, MvPolynomial.map_X]
  congr 3
  ext a b; simp

variable (A : Subalgebra k K)

noncomputable def polynomialToFunctionField : MvPolynomial (Coordinate r L) A →+* _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K :=
  (algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)).comp (MvPolynomial.map (algebraMap A K))

theorem polynomialToFunctionField_injective : Function.Injective (polynomialToFunctionField (r := r) (L := L) A) :=
  fun _ _ h => MvPolynomial.map_injective _ (fun _ _ hxy => Subtype.ext hxy)
    (IsFractionRing.injective (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) h)

theorem polynomialToFunctionField_determinant : polynomialToFunctionField (r := r) (L := L) A (determinant r L A) =
    algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (determinant r L K) := by
  rw [polynomialToFunctionField, RingHom.comp_apply, map_determinant]

theorem algebraMap_mem_localizationSubring (P : MvPolynomial (Coordinate r L) A) (c : k) :
    algebraMap k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) c ∈ localizationSubring (polynomialToFunctionField A) P := by
  refine ⟨MvPolynomial.C (algebraMap k A c), 0, ?_⟩
  rw [pow_zero, mul_one, polynomialToFunctionField, RingHom.comp_apply, MvPolynomial.map_C,
    IsScalarTower.algebraMap_apply k (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K), MvPolynomial.algebraMap_apply]
  rfl

noncomputable def localizationSubalgebra (P : MvPolynomial (Coordinate r L) A) : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) :=
  { (localizationSubring (polynomialToFunctionField A) P).toSubsemiring with algebraMap_mem' := algebraMap_mem_localizationSubring A P }

theorem coordinateRing_le_localizationSubalgebra : coordinateRing r L A ≤ localizationSubalgebra A (determinant r L A) := by
  refine Algebra.adjoin_le ?_
  rintro y ((⟨a, ha, rfl⟩ | ⟨x, rfl⟩) | hy)
  · exact ⟨MvPolynomial.C ⟨a, ha⟩, 0, by
      simp [polynomialToFunctionField, IsScalarTower.algebraMap_apply K (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)]⟩
  · exact ⟨MvPolynomial.X x, 0, by simp [polynomialToFunctionField]⟩
  · rw [Set.mem_singleton_iff] at hy
    subst hy
    refine ⟨1, 1, ?_⟩
    have hD : algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (determinant r L K) ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.eval (identityValue (r := r) (L := L)))
        (IsFractionRing.injective (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (h0.trans (map_zero _).symm))
      rw [eval_identity_determinant, map_zero] at this
      exact one_ne_zero this
    rw [pow_one, polynomialToFunctionField_determinant, inv_mul_cancel₀ hD, map_one]

def VanishesAtIdentity (y : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : Prop :=
  ∃ (n : MvPolynomial (Coordinate r L) A) (m : ℕ), y * polynomialToFunctionField A (determinant r L A) ^ m = polynomialToFunctionField A n ∧
    MvPolynomial.eval identityValue n = 0

theorem vanishesAtIdentity_zero : VanishesAtIdentity (r := r) (L := L) A 0 := ⟨0, 0, by simp, by simp⟩

theorem vanishesAtIdentity_add {y z : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hy : VanishesAtIdentity A y) (hz : VanishesAtIdentity A z) : VanishesAtIdentity A (y + z) := by
  obtain ⟨n, m, h, he⟩ := hy
  obtain ⟨n', m', h', he'⟩ := hz
  refine ⟨n * determinant r L A ^ m' + n' * determinant r L A ^ m, m + m', ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, ← h, ← h', pow_add]; ring
  · simp [he, he']

theorem vanishesAtIdentity_mul_of_mem_localization {y x : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hy : VanishesAtIdentity A y) (hx : x ∈ localizationSubring (polynomialToFunctionField A) (determinant r L A)) : VanishesAtIdentity A (y * x) := by
  obtain ⟨n, m, h, he⟩ := hy
  obtain ⟨n', m', h'⟩ := hx
  refine ⟨n * n', m + m', ?_, ?_⟩
  · rw [map_mul, ← h, ← h', pow_add]; ring
  · simp [he]

theorem vanishesAtIdentity_coordinate_sub (x : Coordinate r L) : VanishesAtIdentity (r := r) (L := L) A
    (algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (MvPolynomial.X x - MvPolynomial.C (identityValue x))) := by
  refine ⟨MvPolynomial.X x - MvPolynomial.C (identityValue x), 0, ?_, ?_⟩
  · rw [pow_zero, mul_one, polynomialToFunctionField, RingHom.comp_apply]
    congr 1
    rw [map_sub, MvPolynomial.map_X, MvPolynomial.map_C, map_identityValue (algebraMap A K)]
  · simp

theorem mvPowerSeries_map_coe {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (p : MvPolynomial σ R) :
    MvPowerSeries.map f (p : MvPowerSeries σ R) = ((MvPolynomial.map f p : MvPolynomial σ S) : MvPowerSeries σ S) := by
  ext d; simp [coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]

noncomputable def evalPolynomial {N : ℕ} (cc : Coordinate r L → MvPolynomial (Fin N) k) :
    MvPolynomial (Coordinate r L) A →+* MvPolynomial (Fin N) A :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun x => MvPolynomial.map (algebraMap k A) (cc x)

theorem evalPowerSeries_map {N : ℕ} (cc : Coordinate r L → MvPolynomial (Fin N) k) (P : MvPolynomial (Coordinate r L) A) :
    evalPowerSeries (K := K) cc (MvPolynomial.map (algebraMap A K) P) = polynomialToPowerSeries A (evalPolynomial A cc P) := by
  have : (evalPowerSeries (K := K) cc).comp (MvPolynomial.map (algebraMap A K)) = (polynomialToPowerSeries A).comp (evalPolynomial A cc) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [evalPowerSeries, evalPolynomial, polynomialToPowerSeries]
    · intro x
      simp only [RingHom.comp_apply, MvPolynomial.map_X, evalPowerSeries, evalPolynomial, polynomialToPowerSeries, MvPolynomial.eval₂Hom_X',
        MvPolynomial.coeToMvPowerSeries.ringHom_apply, mvPowerSeries_map_coe, MvPolynomial.map_map]
      rw [← IsScalarTower.algebraMap_eq]
  exact congrArg (fun φ => φ P) this

theorem constantCoeff_evalPolynomial {N : ℕ} (cc : Coordinate r L → MvPolynomial (Fin N) k) (hc : ∀ x, MvPolynomial.constantCoeff (cc x) = identityValue x)
    (P : MvPolynomial (Coordinate r L) A) : MvPolynomial.constantCoeff (evalPolynomial A cc P) = MvPolynomial.eval identityValue P := by
  have : MvPolynomial.constantCoeff.comp (evalPolynomial A cc) = MvPolynomial.eval identityValue := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [evalPolynomial]
    · intro x
      simp only [RingHom.comp_apply, evalPolynomial, MvPolynomial.eval₂Hom_X', MvPolynomial.constantCoeff_map, hc,
        MvPolynomial.eval_X]
      exact map_identityValue _ x
  exact congrArg (fun φ => φ P) this

theorem algebraic_of_chart_near_identity (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (q : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) (cc : Coordinate r L → MvPolynomial (Fin q.N) k)
    (hR : IsRestrictionOfAction α q cc) (hT : q.T = 0) (hG : q.IsGroupLaw) (h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (S : Finset (Coordinate r L))
    (c : Coordinate r L → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (hcO : ∀ x, c x ∈ coordinateRing r L A)
    (hh : h = 1 + ∑ x ∈ S, algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
      (MvPolynomial.X x - MvPolynomial.C (identityValue x)) * c x)
    (hact : ∀ f ∈ A, α f ∈ localizedCoordinateRing r L A h) : q.IsAlgebraicOn A := by
  classical
  have hsum : ∀ S' : Finset (Coordinate r L), VanishesAtIdentity A (∑ x ∈ S', algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
      (MvPolynomial.X x - MvPolynomial.C (identityValue x)) * c x) := by
    intro S'
    induction S' using Finset.induction_on with
    | empty => simpa using vanishesAtIdentity_zero A
    | insert x S' hx ih =>
      rw [Finset.sum_insert hx]; exact vanishesAtIdentity_add A (vanishesAtIdentity_mul_of_mem_localization A (vanishesAtIdentity_coordinate_sub A x) (coordinateRing_le_localizationSubalgebra A (hcO x))) ih
  obtain ⟨n0, J, hJ, he0⟩ := hsum S
  have hHhrep : h * polynomialToFunctionField A (determinant r L A) ^ J = polynomialToFunctionField A (determinant r L A ^ J + n0) := by
    rw [hh, add_mul, one_mul, hJ, map_add, map_pow]
  have hHhe : MvPolynomial.eval identityValue (determinant r L A ^ J + n0) = 1 := by simp [he0, eval_identity_determinant]
  have hh0 : h ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hHhrep
    have := polynomialToFunctionField_injective A (hHhrep.symm.trans (map_zero _).symm)
    rw [this, map_zero] at hHhe; exact zero_ne_one hHhe
  have hOGh : localizedCoordinateRing r L A h ≤ localizationSubalgebra A (determinant r L A * (determinant r L A ^ J + n0)) := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | hy)
    · exact localizationSubring_mono (polynomialToFunctionField A) _ _ (coordinateRing_le_localizationSubalgebra A hy)
    · rw [Set.mem_singleton_iff] at hy; subst hy
      refine ⟨determinant r L A ^ (J + 1), 1, ?_⟩
      rw [pow_one, map_mul, ← hHhrep, map_pow,
        show ∀ a b : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K, h⁻¹ * (a * (h * b)) = (h⁻¹ * h) * (a * b) from fun a b => by ring,
        inv_mul_cancel₀ hh0, one_mul, pow_succ']
  have hHu : IsUnit (MvPolynomial.constantCoeff (evalPolynomial A cc (determinant r L A * (determinant r L A ^ J + n0)))) := by
    rw [constantCoeff_evalPolynomial A cc hR.1, map_mul, eval_identity_determinant, hHhe, one_mul]; exact isUnit_one
  refine algebraic_of_regular_denominator q A hT hG _ hHu (fun f hf => ?_)
  obtain ⟨n, m, hnm⟩ := hOGh (hact f hf)
  refine ⟨evalPolynomial A cc n, m, ?_⟩
  rw [← map_pow] at hnm
  have := hR.2 f (MvPolynomial.map (algebraMap A K) n)
    (MvPolynomial.map (algebraMap A K) ((determinant r L A * (determinant r L A ^ J + n0)) ^ m)) hnm
  rwa [evalPowerSeries_map, evalPowerSeries_map, map_pow, map_pow] at this

theorem algebraic_of_isChartCover {ι Λ : Type} [Fintype Λ] (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (A : ι → Subalgebra k K) (ci cj : Λ → ι)
    (h : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (hC : IsChartCover α A ci cj h)
    (hne : ∀ i, ∃ w, ci w = i ∧ cj w = i ∧ ∃ (S : Finset (Coordinate r L)) (c : Coordinate r L → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K),
      (∀ x, c x ∈ coordinateRing r L (A i)) ∧ h w = 1 + ∑ x ∈ S, algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
        (MvPolynomial.X x - MvPolynomial.C (identityValue x)) * c x)
    (q : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) (cc : Coordinate r L → MvPolynomial (Fin q.N) k) (hR : IsRestrictionOfAction α q cc) (hT : q.T = 0) (hG : q.IsGroupLaw)
    (i : ι) : q.IsAlgebraicOn (A i) := by
  obtain ⟨w, hci, hcj, S, c, hcO, hh⟩ := hne i
  refine algebraic_of_chart_near_identity (A i) α q cc hR hT hG (h w) S c hcO hh (fun f hf => ?_)
  have := hC.action_mem w f (by rw [hcj]; exact hf)
  rwa [hci] at this

end

end Desingularization.FunctorialResolution.AlgebraicityOfCharts
