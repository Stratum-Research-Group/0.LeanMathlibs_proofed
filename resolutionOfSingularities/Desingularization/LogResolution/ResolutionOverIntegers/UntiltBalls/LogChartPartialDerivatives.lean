import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeLogChart
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Unramified.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RelativeLogPartialDerivative

open MvPowerSeries TrivSqZeroExt

universe u v' w

def fstRingHom (R : Type*) [CommRing R] : TrivSqZeroExt R R →+* R where
  toFun := TrivSqZeroExt.fst
  map_one' := fst_one
  map_mul' := fst_mul
  map_zero' := fst_zero
  map_add' := fst_add

theorem isNilpotent_ker_fstRingHom (R : Type*) [CommRing R] : IsNilpotent (RingHom.ker (fstRingHom R)) := by
  refine ⟨2, ?_⟩
  rw [pow_two, Ideal.zero_eq_bot, ← le_bot_iff, Ideal.mul_le]
  intro r hr s hs
  have hr' : r.fst = 0 := hr
  have hs' : s.fst = 0 := hs
  rw [Ideal.mem_bot]
  ext
  · simp [hr']
  · simp [hr', hs']

theorem coeff_single_one_mul {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
    (F K : MvPowerSeries (Fin n) R) :
    coeff (Finsupp.single i 1) (F * K) =
      constantCoeff F * coeff (Finsupp.single i 1) K +
        coeff (Finsupp.single i 1) F * constantCoeff K := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

variable {Λ : Type v'} [CommRing Λ] {n : ℕ} {S : Type w} [CommRing S]

noncomputable def coordShiftDual (C : RelativeLogChart Λ n S) (l : Fin n) : MvPolynomial (Fin n) Λ →+* TrivSqZeroExt S S :=
  MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom S S).comp C.structureMap)
    (fun m => inl (C.coord m) + inr (if m = l then (1 : S) else 0))

theorem fstRingHom_comp_coordShiftDual (C : RelativeLogChart Λ n S) (l : Fin n) : (fstRingHom S).comp (coordShiftDual C l) = C.τ := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [coordShiftDual, fstRingHom, RelativeLogChart.structureMap]
  · intro m
    simp [coordShiftDual, fstRingHom, RelativeLogChart.coord]

theorem exists_ringHom_comp_coordMap_eq_coordShiftDual (C : RelativeLogChart Λ n S) (l : Fin n) :
    ∃ η : S →+* TrivSqZeroExt S S, (∀ s, (η s).fst = s) ∧ η.comp C.τ = coordShiftDual C l := by
  let _ : Algebra (MvPolynomial (Fin n) Λ) S := C.τ.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) Λ) (TrivSqZeroExt S S) := (coordShiftDual C l).toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) Λ) S := C.etale
  let g : TrivSqZeroExt S S →ₐ[MvPolynomial (Fin n) Λ] S :=
    { fstRingHom S with
      commutes' := fun r => RingHom.congr_fun (fstRingHom_comp_coordShiftDual C l) r }
  have hg : Function.Surjective g := fun s => ⟨inl s, rfl⟩
  have hg' : IsNilpotent (RingHom.ker (g : TrivSqZeroExt S S →+* S)) := isNilpotent_ker_fstRingHom S
  let η := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id _ S) g hg hg'
  refine ⟨η.toRingHom, fun s => ?_, ?_⟩
  · exact Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id _ S) g hg hg' s
  · exact RingHom.ext fun r => η.commutes r

noncomputable def dualNumberLift (C : RelativeLogChart Λ n S) (l : Fin n) : S →+* TrivSqZeroExt S S := (exists_ringHom_comp_coordMap_eq_coordShiftDual C l).choose

noncomputable def partialDeriv (C : RelativeLogChart Λ n S) (l : Fin n) (s : S) : S := (dualNumberLift C l s).snd

theorem dualNumberLift_fst (C : RelativeLogChart Λ n S) (l : Fin n) (s : S) : (dualNumberLift C l s).fst = s :=
  (exists_ringHom_comp_coordMap_eq_coordShiftDual C l).choose_spec.1 s

theorem partialDeriv_add (C : RelativeLogChart Λ n S) (l : Fin n) (x y : S) :
    partialDeriv C l (x + y) = partialDeriv C l x + partialDeriv C l y := by
  simp [partialDeriv, map_add]

theorem partialDeriv_mul (C : RelativeLogChart Λ n S) (l : Fin n) (x y : S) :
    partialDeriv C l (x * y) = x * partialDeriv C l y + y * partialDeriv C l x := by
  simp only [partialDeriv, map_mul, snd_mul, dualNumberLift_fst, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  ring

theorem partialDeriv_one (C : RelativeLogChart Λ n S) (l : Fin n) : partialDeriv C l 1 = 0 := by
  simp [partialDeriv]

theorem partialDeriv_coord (C : RelativeLogChart Λ n S) (l m : Fin n) : partialDeriv C l (C.coord m) = if m = l then 1 else 0 := by
  have h := RingHom.congr_fun (exists_ringHom_comp_coordMap_eq_coordShiftDual C l).choose_spec.2 (MvPolynomial.X m)
  simp only [RingHom.comp_apply] at h
  change (dualNumberLift C l (C.τ (MvPolynomial.X m))).snd = _
  rw [dualNumberLift, h]
  simp [coordShiftDual]

theorem partialDeriv_structureMap (C : RelativeLogChart Λ n S) (l : Fin n) (c : Λ) : partialDeriv C l (C.structureMap c) = 0 := by
  have h := RingHom.congr_fun (exists_ringHom_comp_coordMap_eq_coordShiftDual C l).choose_spec.2 (MvPolynomial.C c)
  simp only [RingHom.comp_apply] at h
  change (dualNumberLift C l (C.τ (MvPolynomial.C c))).snd = _
  rw [dualNumberLift, h]
  simp [coordShiftDual]

noncomputable def linearTruncation {R : Type*} [CommRing R] (l : Fin n) :
    MvPowerSeries (Fin n) R →+* TrivSqZeroExt R R where
  toFun f := inl (constantCoeff f) + inr (coeff (Finsupp.single l 1) f)
  map_one' := by
    ext
    · simp
    · simp [coeff_one]
  map_mul' f g := by
    ext
    · simp
    · simp [coeff_single_one_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, mul_comm]
  map_zero' := by
    ext <;> simp
  map_add' f g := by
    ext <;> simp

noncomputable def jetMap {R : Type*} [CommRing R] (C : RelativeLogChart Λ n S) (l : Fin n) (j : S →+* R) :
    S →+* TrivSqZeroExt R R where
  toFun s := inl (j s) + inr (j (C.logCoordOrOne l * partialDeriv C l s))
  map_one' := by
    ext
    · simp
    · simp [partialDeriv_one]
  map_mul' x y := by
    ext
    · simp
    · simp [partialDeriv_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop]
      ring
  map_zero' := by
    ext
    · simp
    · have : partialDeriv C l 0 = 0 := by
        have h := partialDeriv_add C l 0 0
        simp only [add_zero] at h
        linear_combination -h
      simp [this]
  map_add' x y := by
    ext
    · simp
    · simp [partialDeriv_add, mul_add]

theorem coeff_single_eq_logCoordOrOne_mul_partialDeriv {R : Type*} [CommRing R] (C : RelativeLogChart Λ n S) (j : S →+* R)
    (J : S →+* MvPowerSeries (Fin n) R) (hJ0 : ∀ s, constantCoeff (J s) = j s)
    (hJc : ∀ c, J (C.structureMap c) = algebraMap R _ (j (C.structureMap c)))
    (hJt : ∀ i, J (C.coord i) = algebraMap R _ (j (C.coord i)) + algebraMap R _ (j (C.logCoordOrOne i)) * X i)
    (l : Fin n) (s : S) :
    coeff (Finsupp.single l 1) (J s) = j (C.logCoordOrOne l * partialDeriv C l s) := by
  classical
  let G := jetMap C l j
  have hτ : ((linearTruncation l).comp J).comp C.τ = G.comp C.τ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change linearTruncation l (J (C.structureMap r)) = G (C.structureMap r)
      rw [hJc r]
      ext
      · simp [linearTruncation, G, jetMap, ← MvPowerSeries.c_eq_algebraMap]
      · simp [linearTruncation, G, jetMap, ← MvPowerSeries.c_eq_algebraMap, coeff_C, partialDeriv_structureMap]
    · intro m
      change linearTruncation l (J (C.coord m)) = G (C.coord m)
      rw [hJt m]
      ext
      · simp [linearTruncation, G, jetMap, ← MvPowerSeries.c_eq_algebraMap]
      · by_cases hml : m = l
        · subst hml
          simp [linearTruncation, G, jetMap, ← MvPowerSeries.c_eq_algebraMap, coeff_X, partialDeriv_coord, coeff_C]
        · have h1 : Finsupp.single l 1 ≠ Finsupp.single m (1 : ℕ) := by
            intro h
            exact hml (Finsupp.single_left_injective one_ne_zero h).symm
          simp [linearTruncation, G, jetMap, ← MvPowerSeries.c_eq_algebraMap, coeff_X, partialDeriv_coord, hml, h1, coeff_C]
  let _ : Algebra (MvPolynomial (Fin n) Λ) S := C.τ.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) Λ) (TrivSqZeroExt R R) := (G.comp C.τ).toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) Λ) S := C.etale
  let g₁ : S →ₐ[MvPolynomial (Fin n) Λ] TrivSqZeroExt R R :=
    { (linearTruncation l).comp J with commutes' := fun r => RingHom.congr_fun hτ r }
  let g₂ : S →ₐ[MvPolynomial (Fin n) Λ] TrivSqZeroExt R R :=
    { G with commutes' := fun r => rfl }
  have hg : g₁ = g₂ := by
    apply Algebra.FormallyUnramified.ext' (fstRingHom R) (isNilpotent_ker_fstRingHom R)
    intro x
    change (linearTruncation l (J x)).fst = (G x).fst
    simp [linearTruncation, G, jetMap, hJ0]
  have h := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hg s)
  change (linearTruncation l (J s)).snd = (G s).snd at h
  simpa [linearTruncation, G, jetMap] using h

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RelativeLogPartialDerivative
