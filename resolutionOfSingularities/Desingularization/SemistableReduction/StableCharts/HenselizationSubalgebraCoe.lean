import Desingularization.SemistableReduction.StableCharts.ProductChartRingMembership
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.CompatibleFamilyGroupLaw
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {M : ℕ}

theorem nonempty_henselizationSubalgebra_adjoin (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (C : MonomialChart (normValuation Ω) K) {b : Fin M → Ω}
    (hgb : IsGaussTuple (normValuation Ω) K.val b 1) : Nonempty (LocalHenselizationToricRefinement.HenselizationSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin k (range b))) := by
  obtain ⟨C', hC'R, -⟩ := hP1 K C M b hgb
  exact LocalHenselizationToricRefinement.nonempty_henselizationSubalgebra hLF C' hC'R

theorem coe_henselizationSubalgebra_eq_localHenselization {C : MonomialChart (normValuation Ω) K} {b : Fin M → Ω} (H : LocalHenselizationToricRefinement.HenselizationSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin k (range b))) :
    (H.S : Set Ω) = localHenselization (normValuation Ω) (productChartRing C b) := by
  rw [H.coe, productChartRing, LocalHenselizationToricRefinement.localHenselization_centerSubalgebra]

noncomputable def imageInFieldRange (Y : PushedEmbedding X) (x : K) : Y.Q.fieldRange := ⟨restrictQ Y x, AlgHom.mem_fieldRange.2 ⟨_, rfl⟩⟩

theorem toAlgEquiv_restrictQ_eq_of_isCompatibleFamily (Y : PushedEmbedding X) {t : Fin n} {Φ₁ : IsometricFamily Y.Q.fieldRange (Fin.append a Y.c)} (hC : IsCompatibleFamily Y t Φ₁)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a)) (π : S →ₐ[k] Ω) (hπ : IsPointOfHenselization Y S π)
    (z : K) (z' : S) (hz : (z' : Ω) = (FF t).g z) : Φ₁.g (restrictQ Y z) = π z' := by
  obtain ⟨B, hBaff, hRB⟩ := X.C₁.aff
  obtain ⟨n₀, hn, d₀, hd, hzd⟩ := (hBaff.2.2 (z : Ω)).1 z.2
  have hcen : ∀ y ∈ B, y ∈ X.C₁.R := fun y hy => by
    rw [← SetLike.mem_coe, hRB]; exact ⟨y, hy, 1, B.one_mem, by simp, by simp⟩
  have hn1 := hcen n₀ hn
  have hd1 := hcen d₀ hd
  have hSm : ∀ y ∈ X.C₁.R, (FF t).g y ∈ S := fun y hy => by
    rw [← SetLike.mem_coe, hS]; exact (X.g_mem t y hy).1
  have key : ∀ (y : K) (hy : (y : Ω) ∈ X.C₁.R), Φ₁.g (restrictQ Y y) = π ⟨(FF t).g y, hSm _ hy⟩ := fun y hy =>
    (hC.2.1 S hS π hπ.1 hπ.2.1 hπ.2.2 (IntermediateField.inclusion le_sup_left y) hy ⟨(FF t).g y, hSm _ hy⟩).1 rfl
  by_cases hd0 : d₀ = 0
  · have hz0 : z = 0 := Subtype.ext (by rw [hzd, hd0, div_zero]; rfl)
    have hz0' : z' = 0 := Subtype.ext (by rw [hz, hz0]; simp)
    simp [hz0, hz0']
  · let nK : K := ⟨n₀, mem_of_mem_localRing X.C₁ hn1⟩
    let dK : K := ⟨d₀, mem_of_mem_localRing X.C₁ hd1⟩
    have hzK : z * dK = nK := Subtype.ext (by simp [nK, dK, hzd, div_mul_cancel₀ _ hd0])
    have hdK : dK ≠ 0 := fun h => hd0 (congrArg Subtype.val h)
    have e1 : z' * ⟨(FF t).g d₀, hSm _ hd1⟩ = ⟨(FF t).g n₀, hSm _ hn1⟩ := Subtype.ext (by
      simp only [Subalgebra.coe_mul]; rw [hz, ← map_mul]; congr 1; exact congrArg Subtype.val hzK)
    have a1 := congrArg π e1
    rw [map_mul] at a1
    have kn := key nK hn1
    have kd := key dK hd1
    have hne : Φ₁.g (restrictQ Y dK) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ Φ₁.g.injective]
      exact fun h => hdK ((map_eq_zero_iff (restrictQ Y) (RingHom.injective (restrictQ Y : K →+* Ω))).1 h)
    have : Φ₁.g (restrictQ Y z) * Φ₁.g (restrictQ Y dK) = π z' * Φ₁.g (restrictQ Y dK) := by
      rw [← map_mul, ← map_mul, hzK, kn, kd]; exact a1.symm
    exact mul_right_cancel₀ hne this

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.CompatibleFamilyGroupLaw
