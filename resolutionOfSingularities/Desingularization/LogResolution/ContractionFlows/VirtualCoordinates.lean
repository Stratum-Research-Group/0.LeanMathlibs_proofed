import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
import Desingularization.LogResolution.UniformizationStates.NormComparisonWindow
import Desingularization.LogResolution.ContractionFlows.RemainderMonomialDecomposition
import Desingularization.LogResolution.IsometricExtensions.SeparableLinearDerivation
import Desingularization.LogResolution.PolydiscSubstitutions.RelativePBasis
import Desingularization.LogResolution.ContractionFlows.FinitePBasisDimension
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel

section
variable {k : Type u} [Field k] {p : ℕ}

lemma isSeparatingBasis_of_isRelativePBasis_bot [PerfectField k] {L : Type u} [Field L] [Algebra k L] {n : ℕ} {y : Fin n → L}
    (h : IsRelativePBasis (⊥ : IntermediateField k L) y) : IsSeparatingBasis k y :=
  Desingularization.LogResolution.ArtinSchreierFlows.RelativePBasisEquiv.isPBasis_of_isRelativePBasis_bot h

lemma exists_fin_isRelativePBasis_of_isRelativePBasis_sum [PerfectField k] {L : Type u} [Field L] [Algebra k L] {n : ℕ} (F : Desingularization.NonarchimedeanAnalysis.FinBelow n 0 ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n 0 → L)
    (hF : IsRelativePBasis (⊥ : IntermediateField k L) F) :
    ∃ y : Fin n → L, IsSeparatingBasis k y ∧ IsRelativePBasis (⊥ : IntermediateField k L) y := by
  let f : Fin n → Desingularization.NonarchimedeanAnalysis.FinBelow n 0 ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n 0 := fun i => Sum.inr ⟨i, Nat.zero_le _⟩
  have hf : Function.Injective f := fun i j hij => by
    simp only [f, Sum.inr.injEq, Subtype.mk.injEq] at hij
    exact hij
  have hfs : Function.Surjective f := by
    rintro (m | m)
    · exact absurd m.2 (Nat.not_lt_zero _)
    · exact ⟨m.1, rfl⟩
  have hR : IsRelativePBasis (⊥ : IntermediateField k L) (F ∘ f) :=
    Desingularization.LogResolution.ArtinSchreierFlows.RelativePBasisEquiv.isRelativePBasis_comp_equiv ⊥ (Equiv.ofBijective f ⟨hf, hfs⟩) hF
  exact ⟨F ∘ f, isSeparatingBasis_of_isRelativePBasis_bot hR, hR⟩

theorem hasFinitePBasis_and_exists_isRelativePBasis_of_pow_mem [PerfectField k] (hSep : IntermediateFieldHasRelativePBasis k p) {K : Type u} [Field K] [Algebra k K] {n : ℕ}
    (t : Fin n → K) (ht : IsSeparatingBasis k t)
    (M : IntermediateField k K) (a : ℕ) (hpow : ∀ g : K, g ^ p ^ a ∈ M) :
    HasFinitePBasis M ∧
      ∃ y : Fin n → M, IsSeparatingBasis k y ∧ IsRelativePBasis (⊥ : IntermediateField k M) y := by
  obtain ⟨hM, y0, hR, -⟩ :=
    hSep K n 0 a t M (fun m => absurd m.2 (Nat.not_lt_zero _)) ht hpow
  exact ⟨hM, exists_fin_isRelativePBasis_of_isRelativePBasis_sum _ hR⟩

noncomputable def constAlgHom {F P : Type u} [Field F] [Algebra k F] [NormedField P] [Algebra k P]
    (η : F →ₐ[k] P) (σ : Type) : F →ₐ[k] MvPowerSeries σ P :=
  { (C : P →+* MvPowerSeries σ P).comp η.toRingHom with
    commutes' := fun c => by simp [MvPowerSeries.algebraMap_apply] }

lemma constAlgHom_apply {F P : Type u} [Field F] [Algebra k F] [NormedField P] [Algebra k P]
    (η : F →ₐ[k] P) (σ : Type) (h : F) : constAlgHom η σ h = C (η h) := rfl

lemma constAlgHom_isVirtualCoordinates_zero {F P : Type u} [Field F] [Algebra k F] [NormedField P] [Algebra k P]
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

theorem exists_isFiberSystem_of_isVirtualCoordinates {k : Type u} [Field k] [PerfectField k] {p : ℕ} (hSep : Desingularization.LogResolution.ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p) (hVC : Desingularization.LogResolution.FiberSystems.VirtualCoordinatesIsFiberSystem k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (η : K →ₐ[k] P) (hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) {n : ℕ} (t : Fin n → K) (ht : IsSeparatingBasis k t)
    (M : IntermediateField k K) (a : ℕ) (hpow : ∀ g : K, g ^ p ^ a ∈ M)
    (Φ : M →ₐ[k] MvPowerSeries (Fin n) P) (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (η.comp M.val) Φ) :
    ∃ y : Fin n → M, IsSeparatingBasis k y ∧ Desingularization.LogResolution.FiberSystems.IsRelativePBasis (⊥ : IntermediateField k M) y ∧
      Desingularization.LogResolution.FiberSystems.IsFiberSystem ⊥ y (η.comp M.val) Φ := by
  obtain ⟨-, y, hy, hR⟩ := hasFinitePBasis_and_exists_isRelativePBasis_of_pow_mem hSep t ht M a hpow
  exact ⟨y, hy, hR, (hVC M P n (η.comp M.val) Φ hΦ (FinitePBasisDimension.cardLtResidueField_range_comp η M.val hSm)).1 y hy⟩

theorem exists_isVirtualCoordinates_of_pow_mem {k : Type u} [Field k] [PerfectField k] {p : ℕ} (hSep : Desingularization.LogResolution.ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p) (hTh : ThickOfPowMem k p)
    (hD0 : ExistsVirtualCoordinatesPolydisc k p) {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (hRankOneValuation : IsPFiniteValued k v) (hThick : HasBoundedDerivations k v)
    (hη : ∀ g, ‖η g‖ = v g) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {n : ℕ} (t : Fin n → K) (ht : IsSeparatingBasis k t)
    (M : IntermediateField k K) (a : ℕ) (hpow : ∀ g : K, g ^ p ^ a ∈ M) :
    ∃ Φ0 : M →ₐ[k] MvPowerSeries (Fin n) P, Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (η.comp M.val) Φ0 := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨_, constAlgHom_isVirtualCoordinates_zero (η.comp M.val) n⟩
  obtain ⟨hM, y, hy, -⟩ := hasFinitePBasis_and_exists_isRelativePBasis_of_pow_mem hSep t ht M a hpow
  set w : Valuation M ℝ≥0 := v.comap (algebraMap M K) with hwdef
  have hw : ∀ g : M, w g = v (g : K) := fun g => rfl
  have hRankOneValuationComap : IsPFiniteValued k w := by
    refine ⟨fun c hc => ?_, hM, ?_⟩
    · rw [hw, IntermediateField.coe_algebraMap_apply]
      exact hRankOneValuation.1 c hc
    · obtain ⟨x, hx0, hx1⟩ := hRankOneValuation.2.2
      refine ⟨⟨x ^ p ^ a, hpow x⟩, ?_, ?_⟩
      · show v (x ^ p ^ a) ≠ 0
        rw [map_pow]; exact pow_ne_zero _ hx0
      · show v (x ^ p ^ a) ≠ 1
        rw [map_pow]
        intro h
        exact hx1 ((pow_eq_one_iff_of_nonneg zero_le (pow_ne_zero a hp)).1 h)
  have hThick' : HasBoundedDerivations k w := hTh K v hRankOneValuation.2.1 hThick M a hpow
  have hη' : ∀ g : M, ‖(η.comp M.val) g‖ = w g := fun g => hη g
  exact (hD0 M w hRankOneValuationComap hThick' n y hy P hBig (η.comp M.val) hη').1

end Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel
