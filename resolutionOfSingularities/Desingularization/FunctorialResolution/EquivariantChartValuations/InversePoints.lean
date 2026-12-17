import Desingularization.FunctorialResolution.EquivariantChartValuations.PointEvaluation
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
open MvPolynomial

universe u

namespace Desingularization.FunctorialResolution.EquivariantChartValuations

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.EquivariantResolution Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {κ : Type u} [Field κ] [Algebra k κ] {r L : ℕ}

theorem hasRegularValue_of_eq {σ : Type} {A : Subalgebra k K} {E : MvPolynomial σ A →+* HahnRing κ}
    {F : FractionRing (MvPolynomial σ K)} {P : MvPolynomial σ A} {c : HahnRing κ} (hF : F = embedPolynomials σ A P) (hc : E P = c) :
    HasRegularValue A E F c := by
  rw [hF, ← hc]
  exact hasRegularValue_embedPolynomials P

theorem map_det_coordinates {R S : Type*} [CommRing R] [CommRing S] (φ : MvPolynomial (Coordinate r L) R →+* S) :
    φ (determinant r L R) = (Matrix.of fun a b => φ (X (Coordinate.linear a b))).det * φ (X Coordinate.firstTorus) * φ (X Coordinate.secondTorus) := by
  rw [determinant.eq_1, map_mul, map_mul, RingHom.map_det]
  rfl

theorem toRightVariables_algebraMap (p : MvPolynomial (Coordinate r L) K) :
    toSecondFactor r L K (algebraMap _ (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) p) = algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K) (rename (Sum.inr : Coordinate r L → Coordinate r L ⊕ Coordinate r L) p) := by
  unfold toSecondFactor
  exact IsLocalization.map_eq _ _

noncomputable def splitVariables (r L : ℕ) (K : Type u) [Field K] : MvPolynomial (Coordinate r L) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) →+* ProductFunctionField r L K :=
  eval₂Hom (toSecondFactor r L K) fun x => algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K) (X (Sum.inl x))

theorem sumRingEquiv_symm_C (p : MvPolynomial (Coordinate r L) K) :
    (sumRingEquiv K (Coordinate r L) (Coordinate r L)).symm (C p) = rename (Sum.inr : Coordinate r L → Coordinate r L ⊕ Coordinate r L) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [sumRingEquiv_symm_C_C]
  | add p q hp hq => rw [C_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [C_mul, map_mul, map_mul, hp, sumRingEquiv_symm_C_X, rename_X]

section
attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem exists_clear_denominators_aux {S A F : Type*} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] (P : MvPolynomial S F) :
    ∃ d : A, d ≠ 0 ∧ ∃ Q : MvPolynomial S A, MvPolynomial.map (algebraMap A F) Q = C (algebraMap A F d) * P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := A) a
    have hne : algebraMap A F d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
    refine ⟨d, nonZeroDivisors.ne_zero hd, C n, ?_⟩
    rw [map_C, ← C_mul]
    congr 1
    field_simp
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, Q₁, e₁⟩ := hp
    obtain ⟨d₂, hd₂, Q₂, e₂⟩ := hq
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, C d₂ * Q₁ + C d₁ * Q₂, ?_⟩
    simp only [map_add, map_mul, map_C, e₁, e₂, C_mul]
    ring
  | mul_X p n hp =>
    obtain ⟨d, hd, Q, e⟩ := hp
    exact ⟨d, hd, Q * X n, by rw [map_mul, e, map_X, mul_assoc]⟩

theorem splitVariables_injective : Function.Injective (splitVariables r L K) := by
  have key : (splitVariables r L K).comp (MvPolynomial.map (algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K))) =
      (algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K)).comp
        (sumRingEquiv K (Coordinate r L) (Coordinate r L)).symm.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp [splitVariables, toRightVariables_algebraMap, sumRingEquiv_symm_C]
    · intro x
      simp [splitVariables, sumRingEquiv_symm_X]
  rw [injective_iff_map_eq_zero]
  intro P hP
  obtain ⟨d, hd, Q, e⟩ := exists_clear_denominators_aux (A := MvPolynomial (Coordinate r L) K) (F := _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) P
  have hQ : algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K)
      ((sumRingEquiv K (Coordinate r L) (Coordinate r L)).symm Q) = 0 := by
    have h1 := congrArg (splitVariables r L K) e
    rw [map_mul, hP, mul_zero] at h1
    rw [← h1]
    exact (RingHom.congr_fun key Q).symm
  have hQ0 : Q = 0 := by
    have h1 := IsFractionRing.injective (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K)
      (hQ.trans (map_zero _).symm)
    exact (sumRingEquiv K (Coordinate r L) (Coordinate r L)).symm.injective (h1.trans (map_zero _).symm)
  rw [hQ0, map_zero] at e
  have hC : (C (algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) d) : MvPolynomial (Coordinate r L) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)) ≠ 0 := by
    rw [Ne, C_eq_zero]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hd)
  exact (mul_eq_zero.mp e.symm).resolve_left hC

end

theorem extendActionPolynomial_eq (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : extendAlongAction α = (splitVariables r L K).comp (MvPolynomial.map α.toRingHom) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [extendAlongAction.eq_1, splitVariables]
  · intro x
    simp [extendAlongAction.eq_1, splitVariables]

theorem extendActionPolynomial_injective (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : Function.Injective (extendAlongAction α) := by
  rw [extendActionPolynomial_eq]
  exact splitVariables_injective.comp (MvPolynomial.map_injective _ α.toRingHom.injective)

noncomputable def extendAction (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K →+* ProductFunctionField r L K :=
  IsFractionRing.lift (extendActionPolynomial_injective α)

theorem extendAction_algebraMap (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (p : MvPolynomial (Coordinate r L) K) :
    extendAction α (algebraMap _ (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) p) = extendAlongAction α p := by
  exact IsFractionRing.lift_algebraMap (extendActionPolynomial_injective α) p

theorem hasRegularValue_toRightVariables {A : Subalgebra k K} {E1 : MvPolynomial (Coordinate r L) A →+* HahnRing κ}
    {E2 : MvPolynomial (Coordinate r L ⊕ Coordinate r L) A →+* HahnRing κ} (hE : ∀ P, E2 (rename (Sum.inr : Coordinate r L → Coordinate r L ⊕ Coordinate r L) P) = E1 P)
    {F : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {c : HahnRing κ} (hF : HasRegularValue A E1 F c) : HasRegularValue A E2 (toSecondFactor r L K F) c := by
  obtain ⟨P, Q, e, hQ, hPQ⟩ := hF
  have emb : ∀ R : MvPolynomial (Coordinate r L) A, embedPolynomials (Coordinate r L ⊕ Coordinate r L) A (rename Sum.inr R) =
      toSecondFactor r L K (embedPolynomials (Coordinate r L) A R) := by
    intro R
    simp only [embedPolynomials, RingHom.comp_apply, map_rename]
    exact (toRightVariables_algebraMap _).symm
  refine ⟨rename Sum.inr P, rename Sum.inr Q, ?_, ?_, ?_⟩
  · rw [emb, emb, ← map_mul, e]
  · rwa [hE]
  · rw [hE, hE, hPQ]

noncomputable def evalAtPair {A : Subalgebra k K} (y : A →ₐ[k] HahnRing κ) (cl cr : Coordinate r L → HahnRing κ) :
    MvPolynomial (Coordinate r L ⊕ Coordinate r L) A →+* HahnRing κ :=
  eval₂Hom y.toRingHom (Sum.elim cl cr)

structure IsInversePoint (ρ : LinearRepresentationData k r L) (cl cr : Coordinate r L → HahnRing κ) : Prop where
  matrix_mul_eq_one : ∀ a b, ∑ c, cl (Coordinate.linear a c) * cr (Coordinate.linear c b) = if a = b then 1 else 0
  u_mul_eq_one : cl Coordinate.firstTorus * cr Coordinate.firstTorus = 1
  v_mul_eq_one : cl Coordinate.secondTorus * cr Coordinate.secondTorus = 1
  isUnit_det_mul : IsUnit ((Matrix.of fun a b => cl (Coordinate.linear a b)).det * cl Coordinate.firstTorus * cl Coordinate.secondTorus)
  translation_eq_zero : ∀ l, cl (Coordinate.translation l) * ((Matrix.of fun a b => cl (Coordinate.linear a b)).det * cl Coordinate.firstTorus * cl Coordinate.secondTorus) ^ ρ.determinantExponent +
    ∑ m, eval₂Hom (algebraMap k (HahnRing κ)) cl (ρ.matrix l m) * cr (Coordinate.translation m) = 0

section
variable {ρ : LinearRepresentationData k r L} {A : Subalgebra k K} (y : A →ₐ[k] HahnRing κ) {cl cr : Coordinate r L → HahnRing κ}

theorem evalAtPair_left (N : MvPolynomial (Coordinate r L) k) :
    evalAtPair y cl cr (rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (MvPolynomial.map (algebraMap k A) N)) = eval₂Hom (algebraMap k (HahnRing κ)) cl N := by
  simp [evalAtPair, eval₂_rename, eval₂_map, AlgHom.comp_algebraMap]

theorem hasRegularValue_multiplication_X (hI : IsInversePoint ρ cl cr) (x : Coordinate r L) :
    HasRegularValue A (evalAtPair y cl cr) (multiplicationMap ρ (X x)) (identityValue x) := by
  have hemb : ∀ P : MvPolynomial (Coordinate r L ⊕ Coordinate r L) A, embedPolynomials _ A P =
      algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K)
        (MvPolynomial.map A.val.toRingHom P) := fun P => rfl
  cases x with
  | linear a b =>
    refine hasRegularValue_of_eq (P := ∑ c, X (Sum.inl (Coordinate.linear a c)) * X (Sum.inr (Coordinate.linear c b))) ?_ ?_
    · rw [hemb, multiplicationMap.eq_1, eval₂Hom_X']
      simp
    · simp [evalAtPair, hI.matrix_mul_eq_one a b, identityValue]
  | firstTorus =>
    refine hasRegularValue_of_eq (P := X (Sum.inl Coordinate.firstTorus) * X (Sum.inr Coordinate.firstTorus)) ?_ ?_
    · rw [hemb, multiplicationMap.eq_1, eval₂Hom_X']
      simp
    · simp [evalAtPair, hI.u_mul_eq_one, identityValue]
  | secondTorus =>
    refine hasRegularValue_of_eq (P := X (Sum.inl Coordinate.secondTorus) * X (Sum.inr Coordinate.secondTorus)) ?_ ?_
    · rw [hemb, multiplicationMap.eq_1, eval₂Hom_X']
      simp
    · simp [evalAtPair, hI.v_mul_eq_one, identityValue]
  | translation l =>
    have hdet : MvPolynomial.map A.val.toRingHom (determinant r L A) = determinant r L K := by
      rw [map_det_coordinates, determinant.eq_1]
      simp only [map_X]
    have hXl : ∀ t, evalAtPair y cl cr (X (Sum.inl t)) = cl t := fun t => by simp [evalAtPair]
    have hXr : ∀ t, evalAtPair y cl cr (X (Sum.inr t)) = cr t := fun t => by simp [evalAtPair]
    have hED : evalAtPair y cl cr (rename Sum.inl (determinant r L A)) =
        (Matrix.of fun a b => cl (Coordinate.linear a b)).det * cl Coordinate.firstTorus * cl Coordinate.secondTorus := by
      have h := map_det_coordinates ((evalAtPair y cl cr).comp
        (rename Sum.inl : MvPolynomial (Coordinate r L) A →ₐ[A] MvPolynomial (Coordinate r L ⊕ Coordinate r L) A).toRingHom)
      simpa [hXl] using h
    have hunit : IsUnit (evalAtPair y cl cr (rename Sum.inl (determinant r L A) ^ ρ.determinantExponent)) := by
      rw [map_pow, hED]
      exact hI.isUnit_det_mul.pow _
    have hd : algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K)
        (rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (determinant r L K)) ≠ 0 := by
      intro h0
      have h1 : embedPolynomials (Coordinate r L ⊕ Coordinate r L) A (rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (determinant r L A)) = 0 := by
        rw [hemb, map_rename, hdet]
        exact h0
      have hD0 := embedPolynomials_injective (Coordinate r L ⊕ Coordinate r L) A (h1.trans (map_zero _).symm)
      have hu : IsUnit (evalAtPair y cl cr (rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (determinant r L A))) := by
        rw [hED]
        exact hI.isUnit_det_mul
      rw [hD0, map_zero] at hu
      exact not_isUnit_zero hu
    refine ⟨X (Sum.inl (Coordinate.translation l)) * rename Sum.inl (determinant r L A) ^ ρ.determinantExponent +
      ∑ m, rename Sum.inl (MvPolynomial.map (algebraMap k A) (ρ.matrix l m)) * X (Sum.inr (Coordinate.translation m)),
      rename Sum.inl (determinant r L A) ^ ρ.determinantExponent, ?_, hunit, ?_⟩
    · rw [hemb, hemb, multiplicationMap.eq_1, eval₂Hom_X']
      simp only [map_pow, map_add, map_mul, map_sum, map_rename, map_X, hdet, MvPolynomial.map_map]
      rw [show A.val.toRingHom.comp (algebraMap k A) = algebraMap k K from RingHom.ext fun c => rfl]
      rw [add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      exact div_mul_cancel₀ _ (pow_ne_zero _ hd)
    · rw [identityValue.eq_4, zero_mul, map_add, map_mul, map_pow, hED, map_sum]
      simp only [map_mul, evalAtPair_left, hXl, hXr]
      exact hI.translation_eq_zero l

theorem hasRegularValue_multiplication (hI : IsInversePoint ρ cl cr) (P : MvPolynomial (Coordinate r L) A) :
    HasRegularValue A (evalAtPair y cl cr) (multiplicationMap ρ (MvPolynomial.map A.val.toRingHom P)) (evalAtPoint r L A y P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine hasRegularValue_of_eq (P := C a) ?_ ?_
    · rw [map_C, multiplicationMap.eq_1, eval₂Hom_C, embedPolynomials, RingHom.comp_apply, map_C]
      exact IsScalarTower.algebraMap_apply K (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K) _
    · simp [evalAtPair, evalAtPoint]
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    exact hp.add hq
  | mul_X p x hp =>
    rw [map_mul, map_X, map_mul, map_mul]
    have hx := hasRegularValue_multiplication_X y hI x
    convert hp.mul hx using 2
    simp [evalAtPoint]

end

theorem hasRegularValue_extendActionPolynomial {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {Ai Aj : Subalgebra k K} (E1 : MvPolynomial (Coordinate r L) Ai →+* HahnRing κ)
    (E2' : MvPolynomial (Coordinate r L ⊕ Coordinate r L) Ai →+* HahnRing κ) (hE : ∀ P, E2' (rename (Sum.inr : Coordinate r L → Coordinate r L ⊕ Coordinate r L) P) = E1 P)
    (cl : Coordinate r L → HahnRing κ) (hinl : ∀ x, E2' (X (Sum.inl x)) = cl x) (z : Aj →ₐ[k] HahnRing κ)
    (hz : ∀ a : Aj, HasRegularValue Ai E1 (α a) (z a)) (P : MvPolynomial (Coordinate r L) Aj) :
    HasRegularValue Ai E2' (extendAlongAction α (MvPolynomial.map Aj.val.toRingHom P)) (eval₂Hom z.toRingHom cl P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, extendAlongAction.eq_1, eval₂Hom_C, eval₂Hom_C]
    exact hasRegularValue_toRightVariables hE (hz a)
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    exact hp.add hq
  | mul_X p x hp =>
    rw [map_mul, map_X, map_mul, map_mul, eval₂Hom_X']
    refine hp.mul (hasRegularValue_of_eq (P := X (Sum.inl x)) ?_ (hinl x))
    rw [extendAlongAction.eq_1, eval₂Hom_X', embedPolynomials, RingHom.comp_apply, map_X]

end Desingularization.FunctorialResolution.EquivariantChartValuations
