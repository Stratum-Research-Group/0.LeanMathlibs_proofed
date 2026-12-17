import Desingularization.LogResolution.StableChartRefinement.CenteredPointOnSecondChart
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization Desingularization.LogResolution.PushedBall.NormValuationBounds
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def secondChartToField (X : ChartTower p K a FF ℓA) : X.C₂.R →ₐ[k] K where
  toFun f := ⟨f, mem_of_mem_centerRing X.C₂ f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def secondChartToAdjoinRing (Z : GaussExtension Y) : X.C₂.R →ₐ[k] centerSubalgebraSupAdjoin Z.R₁ a :=
  ((Y.Q.comp (IntermediateField.inclusion le_sup_left)).comp (secondChartToField X)).codRestrict (centerSubalgebraSupAdjoin Z.R₁ a)
    (fun f => centerRing_le_centerSubalgebraAdjoin Z (embedding_mem_centerRing_of_mem_thirdChart Z _ (secondChart_subset_thirdChart X f.2)))

theorem coe_secondChartToAdjoinRing (Z : GaussExtension Y) (f : X.C₂.R) :
    ((secondChartToAdjoinRing Z f : centerSubalgebraSupAdjoin Z.R₁ a) : Ω) = Y.Q (inclusion le_sup_left (⟨f, mem_of_mem_centerRing X.C₂ f.2⟩ : K)) := rfl

theorem exists_isCentredPoint_under_of_isInUnitBallOf (Z : GaussExtension Y) [CompleteSpace Ω] [IsAlgClosed Ω]
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (ρ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hρ : IsInUnitBallOf Z.R₁.x (centerSubalgebraSupAdjoin Z.R₁ a).val ρ) :
    ∃ ph : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω, IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x ph ∧ (∀ i (f : centerSubalgebraSupAdjoin X.C₂ a), (f : Ω) = a i → ph f = a i) ∧
      ∀ (b : centerSubring X.C₂) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f₁ : Ω) = Y.Q (inclusion le_sup_left (b : K)) →
        restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) ph b = ρ f₁ := by
  let φ : X.C₂.R →ₐ[k] Ω := ρ.comp (secondChartToAdjoinRing Z)
  have hρ1 : ∀ f : centerSubalgebraSupAdjoin Z.R₁ a, ‖ρ f - f‖ < 1 := fun f => by
    obtain ⟨θ, h1, h2⟩ := hρ.1
    simpa using (h2 f).trans_lt h1
  have hφ : ∀ f : X.C₂.R, ‖φ f - f‖ < 1 := fun f => by
    have h1 := hρ1 (secondChartToAdjoinRing Z f)
    have h2 := norm_embedding_sub_lt_one (Y := Y) (⟨⟨f, mem_of_mem_centerRing X.C₂ f.2⟩, secondChart_subset_thirdChart X f.2⟩ : centerSubring X.C₃)
    rw [coe_secondChartToAdjoinRing] at h1
    have e : φ f - f = (ρ (secondChartToAdjoinRing Z f) - Y.Q (inclusion le_sup_left (⟨f, mem_of_mem_centerRing X.C₂ f.2⟩ : K))) +
        (Y.Q (inclusion le_sup_left (⟨f, mem_of_mem_centerRing X.C₂ f.2⟩ : K)) - f) := by
      rw [AlgHom.comp_apply]; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)
  obtain ⟨ph, hP, hnear⟩ := exists_extension_centerSubalgebra_sup_adjoin (mem_adjoinTuple_of_mem_secondChart Z) (norm_le_one_of_mem_centerRing X.C₂) hGa φ hφ
  have hphB : ∀ (f : centerSubalgebraSupAdjoin X.C₂ a) (g : X.C₂.R), (f : Ω) = g → ph f = ρ (secondChartToAdjoinRing Z g) := fun f g hf => by
    rw [extension_apply_eq_of_coe_eq φ ph hP f g hf, AlgHom.comp_apply]
  refine ⟨ph, isCenteredPoint_of_norm_sub_lt_one (norm_eq_one_of_isGaussTuple_adjoinTuple Z hGa) ph hnear (fun i f hf => ?_), fun i f hf => extension_apply_eq_tuple_of_coe_eq φ ph hP f i hf,
    fun b f₁ hf₁ => ?_⟩
  · have hxR : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
    rw [hphB f ⟨_, hxR⟩ hf]
    let bK : K := ⟨X.C₂.x i, mem_of_mem_centerRing X.C₂ hxR⟩
    obtain ⟨f', hf', hq⟩ := exists_extendedPoint_eq_embedding Z bK
    have hab := Z.above f' (by rw [hf']; exact secondChart_subset_thirdChart X hxR)
    have hmono : Z.R₁.IsMonomial (Y.Q (inclusion le_sup_left bK)) := by
      rw [← hq]; exact hab.2.2 (by rw [hf']; exact (X.h₃ true).le.2 i)
    have hmem : Y.Q (inclusion le_sup_left bK) ∈ Z.R₁.R := by rw [← hq]; exact hab.1
    have hx : ∀ j, ‖ρ ⟨Z.R₁.x j, centerRing_le_centerSubalgebraAdjoin Z (Z.R₁.x_mem j).1⟩ - Z.R₁.x j‖ < ‖Z.R₁.x j‖ := fun j => by
      have := hρ.2 j ⟨Z.R₁.x j, centerRing_le_centerSubalgebraAdjoin Z (Z.R₁.x_mem j).1⟩ rfl
      simpa using this
    have hm := norm_apply_eq_of_isMonomial Z.R₁ (centerSubalgebraSupAdjoin Z.R₁ a) (centerRing_le_centerSubalgebraAdjoin Z) ρ hρ1 hx hmono hmem
    have hqm := norm_embedding_eq_of_isMonomial (Y := Y) (⟨bK, secondChart_subset_thirdChart X hxR⟩ : centerSubring X.C₃) ((X.h₃ true).le.2 i)
    exact hm.trans hqm
  · show ph ⟨((b : K) : Ω), secondChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ = ρ f₁
    rw [hphB _ ⟨_, coe_mem_centerRing b⟩ rfl]
    exact congrArg ρ (Subtype.ext (by rw [coe_secondChartToAdjoinRing, hf₁]))

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
