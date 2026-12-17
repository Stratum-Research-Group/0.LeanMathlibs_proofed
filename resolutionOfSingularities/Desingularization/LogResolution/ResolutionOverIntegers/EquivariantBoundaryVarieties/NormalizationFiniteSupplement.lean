import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFiniteness.FrobeniusDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ExpCharPowerSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationFinite
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationFiniteSupplement
section
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFiniteness.exists_finset_integral_span_of_perfectField [PerfectField k] {A : Subalgebra k K} (hA : A.FG) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField A) :
    ∃ Y : Finset K, (∀ y ∈ Y, IsIntegral A y) ∧
      ∀ x : K, IsIntegral A x → x ∈ Submodule.span A (Y : Set K) := by
  classical
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA
  obtain ⟨s, g, ginj, gfin⟩ := exists_finite_inj_algHom_of_fg k A
  let ι : MvPolynomial (Fin s) k →ₐ[k] K := A.val.comp g
  let _ : Algebra (MvPolynomial (Fin s) k) K := ι.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) K :=
    IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  have : IsScalarTower (MvPolynomial (Fin s) k) A K := IsScalarTower.of_algebraMap_eq fun p => rfl
  have : Module.Finite (MvPolynomial (Fin s) k) A := gfin
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := inferInstance
  have : FaithfulSMul (MvPolynomial (Fin s) k) K :=
    (faithfulSMul_iff_algebraMap_injective _ K).2 (Subtype.val_injective.comp ginj)
  have hPA : ∀ x : K, IsIntegral A x ↔ IsIntegral (MvPolynomial (Fin s) k) x :=
    fun x => ⟨fun h => isIntegral_trans x h, fun h => h.tower_top⟩
  obtain ⟨T, hT⟩ := hA
  have : ExpChar K (ringExpChar k) :=
    expChar_of_injective_algebraMap (algebraMap k K).injective (ringExpChar k)
  have hTA : ∀ z ∈ T, z ∈ A := fun z hz => hT ▸ Algebra.subset_adjoin hz
  have hZ : ∀ z ∈ T, IsIntegral (MvPolynomial (Fin s) k) z := fun z hz =>
    (hPA z).1 (isIntegral_algebraMap (R := A) (x := (⟨z, hTA z hz⟩ : A)))
  have hAle : A ≤ (Algebra.adjoin (MvPolynomial (Fin s) k) (T : Set K)).restrictScalars k :=
    hT ▸ Algebra.adjoin_le Algebra.subset_adjoin
  have hfr : ∀ x : K, ∃ a ∈ Algebra.adjoin (MvPolynomial (Fin s) k) (T : Set K),
      ∃ b ∈ Algebra.adjoin (MvPolynomial (Fin s) k) (T : Set K), x = a / b := fun x => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hF x
    exact ⟨a, hAle ha, b, hAle hb, rfl⟩
  obtain ⟨n, G, hG⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFiniteness.exists_pow_expChar_pow_mem_span (P := MvPolynomial (Fin s) k) (ringExpChar k) T hZ hfr
  obtain ⟨Y, hYN, hNY⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFiniteness.frobenius_descent (k := k) s (ringExpChar k) n G
    (integralClosure (MvPolynomial (Fin s) k) K).toSubmodule (fun x hx => hG x hx)
  refine ⟨Y, fun y hy => (hPA y).2 (hYN hy), fun x hx => ?_⟩
  exact Submodule.span_le_restrictScalars (MvPolynomial (Fin s) k) A _ (hNY ((hPA x).1 hx))

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizationFinite_of_perfectField (k : Type u) [Field k] [PerfectField k] : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k := by
  classical
  intro K _ _ _ A hA hF
  obtain ⟨Y, hYi, hY⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFiniteness.exists_finset_integral_span_of_perfectField hA hF
  have hAN : A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A := fun a ha =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFiniteness.mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := (⟨a, ha⟩ : A)))
  have hset : (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A : Set K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A (Y : Set K) := by
    ext x
    show x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ↔ x ∈ Submodule.span A (Y : Set K)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFiniteness.mem_normalization_iff]
    refine ⟨hY x, fun hx => ?_⟩
    have hle : Submodule.span A (Y : Set K) ≤ (integralClosure A K).toSubmodule :=
      Submodule.span_le.2 (fun y hy => hYi y hy)
    exact hle hx
  obtain ⟨T, hT⟩ := hA
  refine ⟨⟨⟨T ∪ Y, ?_⟩, ?_, ?_⟩, Y, Y.finite_toSet, hset⟩
  · apply le_antisymm
    · rw [Finset.coe_union, Algebra.adjoin_le_iff]
      rintro z (hz | hz)
      · exact hAN (hT ▸ Algebra.subset_adjoin hz)
      · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFiniteness.mem_normalization_iff.2 (hYi z hz)
    · intro x hx
      have hx' : x ∈ Submodule.span A (Y : Set K) :=
        (show x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A (Y : Set K) from hset ▸ hx)
      clear hx
      induction hx' using Submodule.span_induction with
      | mem z hz => exact Algebra.subset_adjoin (by simp [hz])
      | zero => exact Subalgebra.zero_mem _
      | add z z' _ _ h h' => exact Subalgebra.add_mem _ h h'
      | smul a z _ h =>
        have ha : (a : K) ∈ Algebra.adjoin k ((T ∪ Y : Finset K) : Set K) := by
          have : (a : K) ∈ Algebra.adjoin k (T : Set K) := hT.symm ▸ a.2
          exact Algebra.adjoin_mono (by simp) this
        rw [Algebra.smul_def]
        exact Subalgebra.mul_mem _ ha h
  · intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF x
    exact ⟨a, hAN ha, b, hAN hb, hb0, rfl⟩
  · intro x hx
    let _ : Algebra A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) := (Subalgebra.inclusion hAN).toAlgebra
    have : IsScalarTower A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) K := IsScalarTower.of_algebraMap_eq fun a => rfl
    have : Algebra.IsIntegral A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) := ⟨fun y => by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) K)
        Subtype.val_injective]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFiniteness.mem_normalization_iff.1 y.2⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFiniteness.mem_normalization_iff.2 (isIntegral_trans x hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizationFinite_uLift_zmod (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite (ULift.{u} (ZMod p)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizationFinite_of_perfectField (ULift.{u} (ZMod p))

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationFiniteSupplement
