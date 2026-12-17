import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.NormalizedBlowupWeightIdeals
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogRegularityOfRegularLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

theorem mem_comapBase {R : Subalgebra k K''} {x : K'} : x ∈ comapBase (K := K') R ↔ algebraMap K' K'' x ∈ R := Iff.rfl

theorem isUnitIn_algebraMap_iff {R : Subalgebra k K''} {x : K'} : IsUnitIn R (algebraMap K' K'' x) ↔ IsUnitIn (comapBase (K := K') R) x := by
  unfold IsUnitIn
  rw [mem_comapBase, mem_comapBase, map_inv₀, map_ne_zero]

theorem zpow_mem_of_isUnitIn {R : Subalgebra k K''} {x : K''} (h : IsUnitIn R x) : ∀ z : ℤ, x ^ z ∈ R
  | Int.ofNat n => by rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem h.1 n
  | Int.negSucc n => by rw [zpow_negSucc, ← inv_pow]; exact pow_mem h.2.2 _

theorem isUnitIn_pow {R : Subalgebra k K''} {x : K''} (h : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) :=
  ⟨pow_mem h.1 n, pow_ne_zero _ h.2.1, by rw [← inv_pow]; exact pow_mem h.2.2 n⟩

noncomputable def baseInclusion (R : Subalgebra k K'') : comapBase (K := K') R →+* R :=
  ((algebraMap K' K'').comp (comapBase (K := K') R).val.toRingHom).codRestrict R (fun x => mem_comapBase.1 x.2)

noncomputable def polyEvalToSubalgebra (R : Subalgebra k K'') (T : K'') (hT : T ∈ R) :
    MvPolynomial (Fin 1) (comapBase (K := K') R) →+* R :=
  MvPolynomial.eval₂Hom (baseInclusion (K' := K') R) (fun _ => ⟨T, hT⟩)

noncomputable def polyEvalToField (R : Subalgebra k K'') (T : K'') : MvPolynomial (Fin 1) (comapBase (K := K') R) →+* K'' :=
  MvPolynomial.eval₂Hom ((algebraMap K' K'').comp (comapBase (K := K') R).val.toRingHom) (fun _ => T)

theorem polyEvalToField_C (R : Subalgebra k K'') (T : K'') (c : comapBase (K := K') R) :
    polyEvalToField R T (MvPolynomial.C c) = algebraMap K' K'' (c : K') := by
  simp [polyEvalToField]

theorem polyEvalToField_X (R : Subalgebra k K'') (T : K'') (i : Fin 1) : polyEvalToField (K' := K') R T (MvPolynomial.X i) = T := by
  simp [polyEvalToField]

theorem coe_polyEvalToSubalgebra (R : Subalgebra k K'') (T : K'') (hT : T ∈ R) (q : MvPolynomial (Fin 1) (comapBase (K := K') R)) :
    ((polyEvalToSubalgebra R T hT q : R) : K'') = polyEvalToField R T q := by
  have e : (R.val.toRingHom).comp (polyEvalToSubalgebra (K' := K') R T hT) = polyEvalToField R T := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [polyEvalToSubalgebra, polyEvalToField, baseInclusion]
    · intro i; simp [polyEvalToSubalgebra, polyEvalToField]
  exact congrArg (fun g : MvPolynomial (Fin 1) (comapBase (K := K') R) →+* K'' => g q) e

theorem polyEvalToField_injective (R : Subalgebra k K'') {T : K''} (htr : Transcendental K' T) :
    Function.Injective (polyEvalToField (K' := K') R T) := by
  have hai : AlgebraicIndependent K' (fun _ : Fin 1 => T) := algebraicIndependent_unique_type_iff.2 htr
  have h1 := algebraicIndependent_iff_injective_aeval.1 hai
  have h2 : Function.Injective (MvPolynomial.map (σ := Fin 1) (comapBase (K := K') R).val.toRingHom) :=
    MvPolynomial.map_injective _ Subtype.val_injective
  have e : polyEvalToField (K' := K') R T =
      (MvPolynomial.aeval (fun _ : Fin 1 => T)).toRingHom.comp (MvPolynomial.map (comapBase (K := K') R).val.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [polyEvalToField]
    · intro i; simp [polyEvalToField]
  rw [e]; exact h1.comp h2

theorem exists_polyEvalToField_eq_mul_pow {E R : Subalgebra k K''} {T : K''} (hinv : IsWeightInvariant (K' := K') T E) (hER : E ≤ R) (hT : IsUnitIn R T) :
    ∀ e ∈ E, ∃ (q : MvPolynomial (Fin 1) (comapBase (K := K') R)) (n : ℕ), polyEvalToField R T q = e * T ^ n := by
  intro e he
  have hT0 := hT.2.1
  have hs := hinv e he
  clear he
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨hxE, l, h, hxeq⟩ := hx
    have hhR : algebraMap K' K'' h ∈ R := by
      have : algebraMap K' K'' h = x * T ^ (-l) := by
        rw [hxeq, mul_assoc, ← zpow_add₀ hT0, add_neg_cancel, zpow_zero, mul_one]
      rw [this]; exact R.mul_mem (hER hxE) (zpow_mem_of_isUnitIn hT (-l))
    refine ⟨MvPolynomial.C ⟨h, hhR⟩ * MvPolynomial.X 0 ^ (l + l.natAbs).toNat, l.natAbs, ?_⟩
    have hnn : ((l + l.natAbs).toNat : ℤ) = l + l.natAbs := by
      apply Int.toNat_of_nonneg
      rcases Int.natAbs_eq l with h' | h' <;> omega
    rw [map_mul, map_pow, polyEvalToField_C, polyEvalToField_X, hxeq, mul_assoc, ← zpow_natCast T ((l + l.natAbs).toNat), hnn,
      zpow_add₀ hT0, zpow_natCast]
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨q1, n1, h1⟩ := hx
    obtain ⟨q2, n2, h2⟩ := hy
    refine ⟨q1 * MvPolynomial.X 0 ^ n2 + q2 * MvPolynomial.X 0 ^ n1, n1 + n2, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, polyEvalToField_X, h1, h2]
    ring
  | smul c x _ hx =>
    obtain ⟨q, n, h⟩ := hx
    refine ⟨MvPolynomial.C (algebraMap k (comapBase (K := K') R) c) * q, n, ?_⟩
    rw [map_mul, h, polyEvalToField_C, Algebra.smul_def, mul_assoc]
    congr 1
    rw [IsScalarTower.algebraMap_apply k K' K'' c]
    rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogRegularityOfRegularLocalRing
