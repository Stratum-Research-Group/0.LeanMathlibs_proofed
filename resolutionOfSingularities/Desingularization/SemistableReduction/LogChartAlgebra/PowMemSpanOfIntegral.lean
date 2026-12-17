import Desingularization.SemistableReduction.LogChartAlgebra.FiniteOverAdjoinPow
namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite
universe u

theorem exists_pow_mem_span_of_isIntegral {P K : Type u} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [IsNoetherianRing P]
    [Field K] [Algebra P K] [FaithfulSMul P K] (q : ℕ) [ExpChar K q]
    (Z : Finset K) (hZ : ∀ z ∈ Z, IsIntegral P z)
    (hfr : ∀ x : K, ∃ a ∈ Algebra.adjoin P (Z : Set K), ∃ b ∈ Algebra.adjoin P (Z : Set K), x = a / b) :
    ∃ n : ℕ, ∃ G : Finset K, ∀ x : K, IsIntegral P x → x ^ q ^ n ∈ Submodule.span P (G : Set K) := by
  classical
  let _ : Algebra (FractionRing P) K := FractionRing.liftAlgebra P K
  have hE : IntermediateField.adjoin (FractionRing P) (Z : Set K) = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨a, ha, b, hb, rfl⟩ := hfr x
    have hle : Algebra.adjoin P (Z : Set K) ≤
        ((IntermediateField.adjoin (FractionRing P) (Z : Set K)).toSubalgebra.restrictScalars P) :=
      Algebra.adjoin_le (IntermediateField.subset_adjoin _ _)
    exact div_mem (hle ha) (hle hb)
  have : FiniteDimensional (FractionRing P) K := by
    have : FiniteDimensional (FractionRing P) (IntermediateField.adjoin (FractionRing P) (Z : Set K)) :=
      IntermediateField.finiteDimensional_adjoin (fun z hz => (hZ z hz).tower_top)
    rw [hE] at this
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  let L := separableClosure (FractionRing P) K
  have : ExpChar L q := (algebraMap L K).expChar (algebraMap L K).injective q
  obtain ⟨e, he⟩ := (IsPurelyInseparable.hasExponent_iff' L K q).1 inferInstance
  have : Module.Finite P (integralClosure P L) :=
    IsIntegralClosure.finite P (FractionRing P) L (integralClosure P L)
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := P) (M := integralClosure P L)
  have : IsScalarTower P L K := IsScalarTower.of_algebraMap_eq fun p => rfl
  let φ : integralClosure P L →ₗ[P] K :=
    (IsScalarTower.toAlgHom P L K).toLinearMap ∘ₗ (integralClosure P L).val.toLinearMap
  refine ⟨e, S.image φ, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := he x
  have hyint : IsIntegral P y := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom P L K) (algebraMap L K).injective]
    rw [IsScalarTower.coe_toAlgHom', hy]
    exact hx.pow _
  let c : integralClosure P L := ⟨y, hyint⟩
  have hc : c ∈ Submodule.span P (S : Set (integralClosure P L)) := hS ▸ trivial
  have h2 := Submodule.mem_map_of_mem (f := φ) hc
  rw [Submodule.map_span] at h2
  have h3 : φ c = x ^ q ^ e := hy
  rw [Finset.coe_image, ← h3]
  exact h2

end Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite
