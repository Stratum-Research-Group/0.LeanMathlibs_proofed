import Desingularization.LogResolution.StableChartRefinement.CenteredPointsInLocalHenselization
import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraAdjoinTuple
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {M : ℕ}

theorem nonempty_henselizationSubalgebra_centerRing_sup_adjoin (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (C : ValuationChart (normValuation Ω) K) (hG : C.IsCenterOfFiniteType κg) {b : Fin M → Ω}
    (hgb : IsGaussTuple (normValuation Ω) K.val b 1) : Nonempty (LocalHenselization.HenselizationSubalgebra κg (normValuation Ω) (C.R ⊔ Algebra.adjoin k (range b))) := by
  obtain ⟨C', hC'R, -, hG', -⟩ := hP1 K C M b hgb
  exact LocalHenselization.nonempty_henselizationSubalgebra hLF C' (hG' _ hG) hC'R

theorem coe_subalgebra_eq_localHenselization {C : ValuationChart (normValuation Ω) K} {b : Fin M → Ω} (H : LocalHenselization.HenselizationSubalgebra κg (normValuation Ω) (C.R ⊔ Algebra.adjoin k (range b))) :
    (H.S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C b) := by
  rw [H.coe, centerSubalgebraSupAdjoin, LocalHenselization.localHenselization_centerSubalgebra]

noncomputable def imageInField (Y : PushedValuation X) (x : K) : Y.Q.fieldRange := ⟨imageOnBase Y x, AlgHom.mem_fieldRange.2 ⟨_, rfl⟩⟩

theorem toAlgEquiv_imageOnBase_eq_of_isPointOfImage (Y : PushedValuation X) {t : Fin n} {Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c)} (hC : FixesParameterAndMatchesPoints Y t Φ₁)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π)
    (z : K) (z' : S) (hz : (z' : Ω) = (FF t).g z) : Φ₁.g (imageOnBase Y z) = π z' := by
  obtain ⟨_, B, hBaff, hRB⟩ := X.C₁.aff
  obtain ⟨n₀, hn, d₀, hd, hzd⟩ := (hBaff.2.2 (z : Ω)).1 z.2
  have hcen : ∀ y ∈ B, y ∈ X.C₁.R := fun y hy => by
    rw [← SetLike.mem_coe, hRB]; exact ⟨y, hy, 1, B.one_mem, by simp, by simp⟩
  have hn1 := hcen n₀ hn
  have hd1 := hcen d₀ hd
  have hSm : ∀ y ∈ X.C₁.R, (FF t).g y ∈ S := fun y hy => by
    rw [← SetLike.mem_coe, hS]; exact (X.g_mem t y hy).1
  have key : ∀ (y : K) (hy : (y : Ω) ∈ X.C₁.R), Φ₁.g (imageOnBase Y y) = π ⟨(FF t).g y, hSm _ hy⟩ := fun y hy =>
    (hC.2.1 S hS π hπ.1 hπ.2.1 hπ.2.2 (IntermediateField.inclusion le_sup_left y) hy ⟨(FF t).g y, hSm _ hy⟩).1 rfl
  by_cases hd0 : d₀ = 0
  · have hz0 : z = 0 := Subtype.ext (by rw [hzd, hd0, div_zero]; rfl)
    have hz0' : z' = 0 := Subtype.ext (by rw [hz, hz0]; simp)
    simp [hz0, hz0']
  · let nK : K := ⟨n₀, mem_of_mem_centerRing X.C₁ hn1⟩
    let dK : K := ⟨d₀, mem_of_mem_centerRing X.C₁ hd1⟩
    have hzK : z * dK = nK := Subtype.ext (by simp [nK, dK, hzd, div_mul_cancel₀ _ hd0])
    have hdK : dK ≠ 0 := fun h => hd0 (congrArg Subtype.val h)
    have e1 : z' * ⟨(FF t).g d₀, hSm _ hd1⟩ = ⟨(FF t).g n₀, hSm _ hn1⟩ := Subtype.ext (by
      simp only [Subalgebra.coe_mul]; rw [hz, ← map_mul]; congr 1; exact congrArg Subtype.val hzK)
    have a1 := congrArg π e1
    rw [map_mul] at a1
    have kn := key nK hn1
    have kd := key dK hd1
    have hne : Φ₁.g (imageOnBase Y dK) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ Φ₁.g.injective]
      exact fun h => hdK ((map_eq_zero_iff (imageOnBase Y) (RingHom.injective (imageOnBase Y : K →+* Ω))).1 h)
    have : Φ₁.g (imageOnBase Y z) * Φ₁.g (imageOnBase Y dK) = π z' * Φ₁.g (imageOnBase Y dK) := by
      rw [← map_mul, ← map_mul, hzK, kn, kd]; exact a1.symm
    exact mul_right_cancel₀ hne this

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
