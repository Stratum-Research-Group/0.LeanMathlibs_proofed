import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuedFieldExtensions.AlgClosedCountableValued
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationFiberCriteria
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedChartWindows
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.CoordinateDecomposition
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SeparableLinearDerivation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ComparisonSubstitution

section
variable {k : Type u} [Field k] {p : ℕ}

lemma adjoin_bot_union {L : Type u} [Field L] [Algebra k L] (S : Set L) :
    IntermediateField.adjoin k (((⊥ : IntermediateField k L) : Set L) ∪ S) =
      IntermediateField.adjoin k S := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | hx)
    · exact (bot_le : (⊥ : IntermediateField k L) ≤ _) hx
    · exact IntermediateField.subset_adjoin k S hx
  · exact IntermediateField.adjoin.mono k _ _ Set.subset_union_right

lemma exists_separableBasis_of_relativelySeparable_bot {L : Type u} [Field L] [Algebra k L] {n : ℕ} {y : Fin n → L}
    (h : IsRelativelySeparating (⊥ : IntermediateField k L) y) : IsSeparatingBasis k y := by
  refine ⟨h.1.restrictScalars (RingHom.injective _), fun g => ?_⟩
  have := FiberBaseChange.isSeparable_restrict (⊥ : IntermediateField k L) (Set.range y) g (h.2 g)
  rwa [adjoin_bot_union] at this

lemma relativelySeparable_reindex {L : Type u} [Field L] [Algebra k L] {n : ℕ} (F : basisSet n 0 ⊕ valuationVector n 0 → L)
    (hF : IsRelativelySeparating (⊥ : IntermediateField k L) F) :
    ∃ y : Fin n → L, IsSeparatingBasis k y ∧ IsRelativelySeparating (⊥ : IntermediateField k L) y := by
  let f : Fin n → basisSet n 0 ⊕ valuationVector n 0 := fun i => Sum.inr ⟨i, Nat.zero_le _⟩
  have hf : Function.Injective f := fun i j hij => by
    simp only [f, Sum.inr.injEq, Subtype.mk.injEq] at hij
    exact hij
  have hfs : Function.Surjective f := by
    rintro (m | m)
    · exact absurd m.2 (Nat.not_lt_zero _)
    · exact ⟨m.1, rfl⟩
  have hR : IsRelativelySeparating (⊥ : IntermediateField k L) (F ∘ f) :=
    ⟨hF.1.comp f hf, fun g => by rw [hfs.range_comp]; exact hF.2 g⟩
  exact ⟨F ∘ f, exists_separableBasis_of_relativelySeparable_bot hR, hR⟩

theorem separableBasis_subset (hSep : SeparableIntermediate k p) {K : Type u} [Field K] [Algebra k K] {n : ℕ}
    (t : Fin n → K) (ht : IsSeparatingBasis k t) (hEssFiniteType : Algebra.EssFiniteType k K)
    (M : IntermediateField k K) (a : ℕ) (hpow : ∀ g : K, g ^ p ^ a ∈ M) :
    Algebra.EssFiniteType k M ∧
      ∃ y : Fin n → M, IsSeparatingBasis k y ∧ IsRelativelySeparating (⊥ : IntermediateField k M) y := by
  obtain ⟨hM, y0, hR, -⟩ :=
    hSep K n 0 a t M (fun m => absurd m.2 (Nat.not_lt_zero _)) ht hEssFiniteType hpow
  exact ⟨hM, relativelySeparable_reindex _ hR⟩

noncomputable def constantHom {F P : Type u} [Field F] [Algebra k F] [NormedField P] [Algebra k P]
    (η : F →ₐ[k] P) (σ : Type) : F →ₐ[k] MvPowerSeries σ P :=
  { (C : P →+* MvPowerSeries σ P).comp η.toRingHom with
    commutes' := fun c => by simp [MvPowerSeries.algebraMap_apply] }

lemma constHom_apply {F P : Type u} [Field F] [Algebra k F] [NormedField P] [Algebra k P]
    (η : F →ₐ[k] P) (σ : Type) (h : F) : constantHom η σ h = C (η h) := rfl

lemma isCompatible_const {F P : Type u} [Field F] [Algebra k F] [NormedField P] [Algebra k P]
    (η : F →ₐ[k] P) (n : ℕ) : IsValuationCompatible 0 η (constantHom η (Fin n)) where
  const h := by simp [constHom_apply]
  contr h I := by
    classical
    rw [constHom_apply, coeff_C]
    split_ifs <;> simp
  gen N m c _ := by
    refine ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, fun I hI => ?_⟩
    rcases N with _ | N
    · have hI0 : I = 0 := by
        ext m'
        have := hI m'
        simp only [pow_zero, Nat.lt_one_iff] at this
        simp [this]
      subst hI0
      simp [coeff_zero_X]
    · exact absurd (hI m) (by simp)

end

theorem fiber_of_isCompatible {k : Type u} [Field k] {p : ℕ} (hSep : Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SeparableIntermediate k p) (hVC : Desingularization.SemistableReduction.RegularModels.HullDynamics.valuationCompatibleFiber k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (η : K →ₐ[k] P) {n : ℕ} (t : Fin n → K) (ht : IsSeparatingBasis k t) (hEssFiniteType : Algebra.EssFiniteType k K)
    (M : IntermediateField k K) (a : ℕ) (hpow : ∀ g : K, g ^ p ^ a ∈ M)
    (Φ : M →ₐ[k] MvPowerSeries (Fin n) P) (hΦ : IsValuationCompatible p (η.comp M.val) Φ) :
    ∃ y : Fin n → M, IsSeparatingBasis k y ∧ Desingularization.SemistableReduction.RegularModels.HullDynamics.IsRelativelySeparating (⊥ : IntermediateField k M) y ∧
      Desingularization.SemistableReduction.RegularModels.HullDynamics.IsFibration ⊥ y (η.comp M.val) Φ := by
  obtain ⟨-, y, hy, hR⟩ := separableBasis_subset hSep t ht hEssFiniteType M a hpow
  exact ⟨y, hy, hR, (hVC M P n (η.comp M.val) Φ hΦ).1 y hy⟩

theorem isCompatible_of_subset {k : Type u} [Field k] {p : ℕ} (hSep : Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SeparableIntermediate k p) (hTh : ThickSubset k p)
    (hD0 : InitialDatum k p) {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (hValuedFunctionField : Desingularization.SemistableReduction.RegularModels.IsValuedFunctionFieldOverGround k v) (hThick : IsBroad k v)
    (hη : ∀ g, ‖η g‖ = v g) (hBig : LargeAction k P) {n : ℕ} (t : Fin n → K) (ht : IsSeparatingBasis k t)
    (M : IntermediateField k K) (a : ℕ) (hpow : ∀ g : K, g ^ p ^ a ∈ M) :
    ∃ Φ0 : M →ₐ[k] MvPowerSeries (Fin n) P, IsValuationCompatible p (η.comp M.val) Φ0 := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨_, isCompatible_const (η.comp M.val) n⟩
  obtain ⟨hM, y, hy, -⟩ := separableBasis_subset hSep t ht hValuedFunctionField.1 M a hpow
  set w : Valuation M ℝ≥0 := v.comap (algebraMap M K) with hwdef
  have hw : ∀ g : M, w g = v (g : K) := fun g => rfl
  have hVFF' : Desingularization.SemistableReduction.RegularModels.IsValuedFunctionFieldOverGround k w := by
    refine ⟨hM, ?_, ?_⟩
    · exact Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension.isAlgClosedNontrivialCountableValued_comap (algebraMap M K)
        (fun c => (IsScalarTower.algebraMap_apply k M K c).symm) v hValuedFunctionField.2.1
    · obtain ⟨x, hx0, hx1⟩ := hValuedFunctionField.2.2
      refine ⟨⟨x ^ p ^ a, hpow x⟩, ?_, ?_⟩
      · show v (x ^ p ^ a) ≠ 0
        rw [map_pow]; exact pow_ne_zero _ hx0
      · show v (x ^ p ^ a) ≠ 1
        rw [map_pow]
        intro h
        exact hx1 ((pow_eq_one_iff_of_nonneg zero_le (pow_ne_zero a hp)).1 h)
  have hThick' : IsBroad k w := hTh K v hValuedFunctionField.1 hThick M a hpow
  have hη' : ∀ g : M, ‖(η.comp M.val) g‖ = w g := fun g => hη g
  exact (hD0 M w hVFF' hThick' n y hy P hBig (η.comp M.val) hη').1

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ComparisonSubstitution
