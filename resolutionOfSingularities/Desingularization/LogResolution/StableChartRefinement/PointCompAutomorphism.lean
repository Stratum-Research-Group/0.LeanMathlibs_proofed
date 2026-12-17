import Desingularization.LogResolution.StableChartRefinement.UniquePointOfImage
import Desingularization.LogResolution.StableChartRefinement.InjectiveAlgHomExtension
import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraAdjoinTuple
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

def AutomorphismPreservesGaussNorm (Y : PushedValuation X) : Prop := ∀ (t : Fin n) (S : Subalgebra k Ω), (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) →
  ∀ π, IsPointOfImage Y S π → ∀ (q : MvPolynomial (Fin N) K), (∀ d, ((q.coeff d : K) : Ω) ∈ X.C₁.R) → ∀ f' : S,
    (f' : Ω) = (FF t).g (eval₂ (K.val : K →+* Ω) a q) → ‖π f'‖ = ‖eval₂ (imageOnBase Y : K →+* Ω) a q‖

abbrev firstChartRingAdjoin (X : ChartTower p K a FF ℓA) : Subalgebra k Ω := X.C₁.R ⊔ Algebra.adjoin k (range a)

theorem mem_centerSubalgebraAdjoin_secondChart (X : ChartTower p K a FF ℓA) (i : Fin N) : a i ∈ centerSubalgebraSupAdjoin X.C₂ a :=
  ⟨a i, (le_sup_right : Algebra.adjoin k (range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩), 1, Subalgebra.one_mem _,
    by simp, by simp⟩

theorem toAlgEquiv_mem_of_mem_firstChartRingAdjoin (X : ChartTower p K a FF ℓA) (t : Fin n) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) :
    ∀ z ∈ firstChartRingAdjoin X, (FF t).g z ∈ S := by
  have hRS : ∀ z ∈ centerSubalgebraSupAdjoin X.C₂ a, z ∈ S := fun z hz => by rw [← SetLike.mem_coe, hS]; exact mem_localHenselization_of_mem_centerSubalgebraAdjoin X hz
  have h1 : X.C₁.R ≤ S.comap ((FF t).g : Ω →ₐ[k] Ω) := fun z hz => by
    show (FF t).g z ∈ S
    rw [← SetLike.mem_coe, hS]; exact (X.g_mem t z hz).1
  have h2 : Algebra.adjoin k (range a) ≤ S.comap ((FF t).g : Ω →ₐ[k] Ω) := by
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩
    show (FF t).g (a i) ∈ S
    rw [(FF t).apply_param_eq i]; exact hRS _ (mem_centerSubalgebraAdjoin_secondChart X i)
  exact fun z hz => sup_le h1 h2 hz

noncomputable def pointCompAutomorphism (X : ChartTower p K a FF ℓA) (t : Fin n) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (π : S →ₐ[k] Ω) : firstChartRingAdjoin X →ₐ[k] Ω :=
  π.comp ((((FF t).g : Ω →ₐ[k] Ω).comp (firstChartRingAdjoin X).val).codRestrict S fun z => toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z z.2)

theorem pointCompAutomorphism_apply (X : ChartTower p K a FF ℓA) (t : Fin n) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (π : S →ₐ[k] Ω) (z : firstChartRingAdjoin X) :
    pointCompAutomorphism X t S hS π z = π ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z z.2⟩ := rfl

theorem exists_eq_div_of_mem_firstChartRingAdjoin (X : ChartTower p K a FF ℓA) :
    ∀ x ∈ adjoinTuple K a, ∃ y ∈ firstChartRingAdjoin X, ∃ z ∈ firstChartRingAdjoin X, z ≠ 0 ∧ x = y / z := by
  classical
  let F' : IntermediateField k Ω :=
    { carrier := {x | ∃ y ∈ firstChartRingAdjoin X, ∃ z ∈ firstChartRingAdjoin X, z ≠ 0 ∧ x = y / z}
      mul_mem' := by
        rintro _ _ ⟨y, hy, z, hz, hz0, rfl⟩ ⟨y', hy', z', hz', hz0', rfl⟩
        exact ⟨y * y', mul_mem hy hy', z * z', mul_mem hz hz', mul_ne_zero hz0 hz0', by rw [div_mul_div_comm]⟩
      one_mem' := ⟨1, one_mem _, 1, one_mem _, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨y, hy, z, hz, hz0, rfl⟩ ⟨y', hy', z', hz', hz0', rfl⟩
        exact ⟨y * z' + z * y', add_mem (mul_mem hy hz') (mul_mem hz hy'), z * z', mul_mem hz hz',
          mul_ne_zero hz0 hz0', by rw [div_add_div _ _ hz0 hz0']⟩
      zero_mem' := ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c => ⟨algebraMap k Ω c, Subalgebra.algebraMap_mem _ c, 1, one_mem _, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨y, hy, z, hz, hz0, rfl⟩
        by_cases hy0 : y = 0
        · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [hy0]⟩
        · exact ⟨z, hz, y, hy, hy0, by rw [inv_div]⟩ }
  have hK : K ≤ F' := by
    intro x hx
    obtain ⟨_, B, hB, hR⟩ := X.C₁.aff
    obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 x).1 hx
    have hBR : ∀ y ∈ B, y ∈ firstChartRingAdjoin X := fun y hy => (le_sup_left : X.C₁.R ≤ firstChartRingAdjoin X) (by
      rw [← SetLike.mem_coe, hR]; exact ⟨y, hy, 1, B.one_mem, by simp, by simp⟩)
    by_cases h0 : h = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [h0]⟩
    · exact ⟨g, hBR g hg, h, hBR h hh, h0, rfl⟩
  have ha : adjoin k (range a) ≤ F' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨a i, (le_sup_right : Algebra.adjoin k (range a) ≤ firstChartRingAdjoin X) (Algebra.subset_adjoin ⟨i, rfl⟩), 1, one_mem _,
      one_ne_zero, by simp⟩
  intro x hx
  exact sup_le hK ha hx

end
end Desingularization.LogResolution.PushedBall.PushedFamilies
