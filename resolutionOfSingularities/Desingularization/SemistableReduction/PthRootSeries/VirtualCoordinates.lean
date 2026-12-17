import Desingularization.SemistableReduction.PthRootSeries.RadicialFiberPredicates
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.VirtualCoordinateDefs
import Desingularization.SemistableReduction.PthRootSeries.RemainderDecomposition
import Desingularization.SemistableReduction.TaylorPolydiscs.TangentDerivation
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseFiberDescent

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

lemma isSeparatingTranscendenceBasis_of_over_bot {L : Type u} [Field L] [Algebra k L] {n : ℕ} {y : Fin n → L}
    (h : IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k L) y) : IsSeparatingTranscendenceBasis k y := by
  refine ⟨h.1.restrictScalars (RingHom.injective _), fun g => ?_⟩
  have := UniversalPolydiscFibers.isSeparable_adjoin_union_of_isSeparable_adjoin (⊥ : IntermediateField k L) (Set.range y) g (h.2 g)
  rwa [adjoin_bot_union] at this

lemma exists_isSeparatingTranscendenceBasisOver_bot_of_sum {L : Type u} [Field L] [Algebra k L] {n : ℕ} (F : Desingularization.NonarchimedeanAnalysis.FinBelow n 0 ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n 0 → L)
    (hF : IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k L) F) :
    ∃ y : Fin n → L, IsSeparatingTranscendenceBasis k y ∧ IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k L) y := by
  let f : Fin n → Desingularization.NonarchimedeanAnalysis.FinBelow n 0 ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n 0 := fun i => Sum.inr ⟨i, Nat.zero_le _⟩
  have hf : Function.Injective f := fun i j hij => by
    simp only [f, Sum.inr.injEq, Subtype.mk.injEq] at hij
    exact hij
  have hfs : Function.Surjective f := by
    rintro (m | m)
    · exact absurd m.2 (Nat.not_lt_zero _)
    · exact ⟨m.1, rfl⟩
  have hR : IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k L) (F ∘ f) :=
    ⟨hF.1.comp f hf, fun g => by rw [hfs.range_comp]; exact hF.2 g⟩
  exact ⟨F ∘ f, isSeparatingTranscendenceBasis_of_over_bot hR, hR⟩

theorem essFiniteType_and_exists_separatingBasis_of_pow_mem (hSep : ExistsSeparatingBasisOfIntermediate k p) {K : Type u} [Field K] [Algebra k K] {n : ℕ}
    (t : Fin n → K) (ht : IsSeparatingTranscendenceBasis k t) (hEssFiniteType : Algebra.EssFiniteType k K)
    (M : IntermediateField k K) (a : ℕ) (hpow : ∀ g : K, g ^ p ^ a ∈ M) :
    Algebra.EssFiniteType k M ∧
      ∃ y : Fin n → M, IsSeparatingTranscendenceBasis k y ∧ IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k M) y := by
  obtain ⟨hM, y0, hR, -⟩ :=
    hSep K n 0 a t M (fun m => absurd m.2 (Nat.not_lt_zero _)) ht hEssFiniteType hpow
  exact ⟨hM, exists_isSeparatingTranscendenceBasisOver_bot_of_sum _ hR⟩

noncomputable def constAlgHom {F P : Type u} [Field F] [Algebra k F] [NormedField P] [Algebra k P]
    (η : F →ₐ[k] P) (σ : Type) : F →ₐ[k] MvPowerSeries σ P :=
  { (C : P →+* MvPowerSeries σ P).comp η.toRingHom with
    commutes' := fun c => by simp [MvPowerSeries.algebraMap_apply] }

lemma constAlgHom_apply {F P : Type u} [Field F] [Algebra k F] [NormedField P] [Algebra k P]
    (η : F →ₐ[k] P) (σ : Type) (h : F) : constAlgHom η σ h = C (η h) := rfl

lemma isVirtualCoordinates_constAlgHom {F P : Type u} [Field F] [Algebra k F] [NormedField P] [Algebra k P]
    (η : F →ₐ[k] P) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates 0 η (constAlgHom η (Fin n)) where
  const h := by simp [constAlgHom_apply]
  contr h I := by
    classical
    rw [constAlgHom_apply, coeff_C]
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

theorem exists_separatingBasis_isFiberSystem_of_isVirtualCoordinates {k : Type u} [Field k] {p : ℕ} (hSep : Desingularization.SemistableReduction.ArtinSchreierDiscs.ExistsSeparatingBasisOfIntermediate k p) (hVC : Desingularization.SemistableReduction.UniversalPolydiscs.VirtualCoordinatesAreUniversalPolydiscFibers k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (η : K →ₐ[k] P) {n : ℕ} (t : Fin n → K) (ht : IsSeparatingTranscendenceBasis k t) (hEssFiniteType : Algebra.EssFiniteType k K)
    (M : IntermediateField k K) (a : ℕ) (hpow : ∀ g : K, g ^ p ^ a ∈ M)
    (Φ : M →ₐ[k] MvPowerSeries (Fin n) P) (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (η.comp M.val) Φ) :
    ∃ y : Fin n → M, IsSeparatingTranscendenceBasis k y ∧ Desingularization.SemistableReduction.UniversalPolydiscs.IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k M) y ∧
      Desingularization.SemistableReduction.UniversalPolydiscs.IsUniversalPolydiscFiber ⊥ y (η.comp M.val) Φ := by
  obtain ⟨-, y, hy, hR⟩ := essFiniteType_and_exists_separatingBasis_of_pow_mem hSep t ht hEssFiniteType M a hpow
  exact ⟨y, hy, hR, (hVC M P n (η.comp M.val) Φ hΦ).1 y hy⟩

theorem exists_virtualCoordinates_of_pow_mem {k : Type u} [Field k] {p : ℕ} (hSep : Desingularization.SemistableReduction.ArtinSchreierDiscs.ExistsSeparatingBasisOfIntermediate k p) (hTh : ThickOfRadicialSubfield k p)
    (hD0 : ExistsVirtualCoordinates k p) {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (hRankOneValuation : Desingularization.IsRankOneFunctionFieldValuation k v) (hThick : HasBoundedDerivations k v)
    (hη : ∀ g, ‖η g‖ = v g) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {n : ℕ} (t : Fin n → K) (ht : IsSeparatingTranscendenceBasis k t)
    (M : IntermediateField k K) (a : ℕ) (hpow : ∀ g : K, g ^ p ^ a ∈ M) :
    ∃ Φ0 : M →ₐ[k] MvPowerSeries (Fin n) P, Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (η.comp M.val) Φ0 := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨_, isVirtualCoordinates_constAlgHom (η.comp M.val) n⟩
  obtain ⟨hM, y, hy, -⟩ := essFiniteType_and_exists_separatingBasis_of_pow_mem hSep t ht hRankOneValuation.1 M a hpow
  set w : Valuation M ℝ≥0 := v.comap (algebraMap M K) with hwdef
  have hw : ∀ g : M, w g = v (g : K) := fun g => rfl
  have hRankOneValuationComap : Desingularization.IsRankOneFunctionFieldValuation k w := by
    refine ⟨hM, fun c hc => ?_, ?_⟩
    · rw [hw, IntermediateField.coe_algebraMap_apply]
      exact hRankOneValuation.2.1 c hc
    · obtain ⟨x, hx0, hx1⟩ := hRankOneValuation.2.2
      refine ⟨⟨x ^ p ^ a, hpow x⟩, ?_, ?_⟩
      · show v (x ^ p ^ a) ≠ 0
        rw [map_pow]; exact pow_ne_zero _ hx0
      · show v (x ^ p ^ a) ≠ 1
        rw [map_pow]
        intro h
        exact hx1 ((pow_eq_one_iff_of_nonneg zero_le (pow_ne_zero a hp)).1 h)
  have hThick' : HasBoundedDerivations k w := hTh K v hRankOneValuation.1 hThick M a hpow
  have hη' : ∀ g : M, ‖(η.comp M.val) g‖ = w g := fun g => hη g
  exact (hD0 M w hRankOneValuationComap hThick' n y hy P hBig (η.comp M.val) hη').1

end Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseFiberDescent
