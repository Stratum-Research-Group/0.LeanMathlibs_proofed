import Desingularization.LogResolution.HahnFieldEmbeddings.SecondChartRestrictionOfNear
import Desingularization.LogResolution.HahnFieldEmbeddings.CenterSubalgebraExtension
import Desingularization.LogResolution.HahnFieldEmbeddings.ExtendedPointGaussVariable
import Desingularization.LogResolution.HahnFieldEmbeddings.FirstChartAgreement
import Desingularization.LogResolution.HahnFieldEmbeddings.SecondChartNearExtension
open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.AdditiveWords.SecondChartExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem eq_on_secondChart_of_eq_on_firstChart (Z : GaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω)
    (π₀ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω)
    (hπ₀ϑ : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ →
      π₀ (Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X) f₀) = ϑ f)
    (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₂ : centerSubalgebraSupAdjoin X.C₂ a) (hf : (f : Ω) ∈ X.C₂.R) (e : (f : Ω) = f₂) :
    π₀ f₂ = ϑ f := by
  obtain ⟨b, hb, hbm, hfb⟩ := (X.h₂ true).le.1.2 _ hf
  have hbK : b ∈ K := MonomialElements.mem_of_mem_centerRing X.C₁ hb
  let bL : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨b, LocalHenselizationCharts.le_adjoinTuple_gaussVars Z hbK⟩
  let fbL : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := f * bL
  have h1 := hπ₀ϑ bL ⟨b, MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a hb⟩ hb rfl
  have h2 := hπ₀ϑ fbL ⟨(f : Ω) * b, MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a hfb⟩ hfb rfl
  have h3 : π₀ f₂ * π₀ (Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X) ⟨b, MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a hb⟩) =
      π₀ (Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X) ⟨(f : Ω) * b, MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a hfb⟩) := by
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    show (f₂ : Ω) * b = (f : Ω) * b
    rw [e]
  rw [h1, h2, map_mul] at h3
  have hb0 : ϑ bL ≠ 0 := by
    intro h0
    have : bL = 0 := ϑ.toRingHom.injective (by rw [map_zero]; exact h0)
    exact LocalHenselizationCharts.ne_zero_of_isMonomial X.C₂ hbm (congrArg Subtype.val this)
  exact mul_right_cancel₀ hb0 h3

theorem isRestrictionSecondChart_of_near_on_affineModel (hG : IsGaussTuple (normValuation Ω) K.val a 1) (Z : GaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω)
    (π₀ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₀ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₀)
    (hπ₀ϑ : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ →
      π₀ (Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X) f₀) = ϑ f)
    (hπ₀a : ∀ i (f : centerSubalgebraSupAdjoin X.C₂ a), (f : Ω) = a i → π₀ f = a i)
    (A₂ : Subalgebra k Ω) (hA₂K : A₂ ≤ K.toSubalgebra) (hA₂ : (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂)
    (T : Subalgebra k Ω) (Γ : T →ₐ[k] Ω) (hΓ1 : ∀ t, ‖Γ t‖ ≤ 1)
    (hA₂T : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ A₂ → Z.Qb f ∈ T)
    (hΓA₂ : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ T), (f : Ω) ∈ A₂ → ‖Γ ⟨_, hf⟩ - ϑ f‖ < 1)
    (hx : ∀ i, ∃ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ T), (f : Ω) = X.C₂.x i ∧
      ‖Γ ⟨_, hf⟩ - ϑ f‖ < ‖ϑ f‖)
    (P₁ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hP₁le : ∀ f, ‖P₁ f‖ ≤ 1)
    (hA₁T : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ → Z.Qb f ∈ T)
    (hP₁ : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ T) (f₀ : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) ∈ Z.A₁ →
      (f : Ω) = f₀ → P₁ f₀ = Γ ⟨_, hf⟩)
    (hPa : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → ‖P₁ f - a i‖ < 1) : SecondChartExtension.IsRestrictionSecondChart X P₁ := by
  have h2 := eq_on_secondChart_of_eq_on_firstChart Z ϑ π₀ hπ₀ϑ
  obtain ⟨Λ, hΛc, hΛΓ⟩ := exists_secondChart_algHom_near_extending Z ϑ π₀ hπ₀ h2 A₂ hA₂K hA₂ T Γ hΓ1 hA₂T hΓA₂
  have hΛle : ∀ f, ‖Λ f‖ ≤ 1 := fun f => by
    have e : Λ f = (Λ f - π₀ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) f)) +
        π₀ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) f) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hΛc f).le (hπ₀.1 _).1)
  have hΛx : ∀ i, ‖Λ ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩‖ = ‖X.C₂.x i‖ := by
    intro i
    obtain ⟨f, hf, hfx, hrel⟩ := hx i
    have hR : (f : Ω) ∈ X.C₂.R := hfx ▸ (X.C₂.x_mem i).1
    have e1 : (⟨X.C₂.x i, (X.C₂.x_mem i).1⟩ : X.C₂.R) = ⟨f, hR⟩ := Subtype.ext hfx.symm
    rw [e1, hΛΓ f hf hR]
    have hn : ‖Γ ⟨_, hf⟩‖ = ‖ϑ f‖ := by
      have e : Γ ⟨_, hf⟩ = (Γ ⟨_, hf⟩ - ϑ f) + ϑ f := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrel.ne).trans (max_eq_right hrel.le)
    rw [hn, ← h2 f ⟨_, MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a hR⟩ hR rfl]
    exact hπ₀.2 i _ hfx
  have haR : ∀ i, a i ∈ centerSubalgebraSupAdjoin X.C₁ a := fun i =>
    MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
  let v : Fin N → Ω := fun i => P₁ ⟨a i, haR i⟩
  have hv : ∀ i (f : centerSubalgebraSupAdjoin X.C₂ a), (f : Ω) = a i → ‖v i - π₀ f‖ < 1 := fun i f hf => by
    rw [hπ₀a i f hf]; exact hPa i _ rfl
  have hPa' : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P₁ f = v i := fun i f hf => by
    show P₁ f = P₁ ⟨a i, haR i⟩
    congr 1; exact Subtype.ext hf
  have hP₁' : ∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (hf : (f : Ω) ∈ X.C₁.R), P₁ f = Λ ⟨f, (X.h₂ true).le.1.1 hf⟩ := by
    refine eq_on_firstChart_of_eq_on_affineModel Z P₁ hP₁le Λ hΛle ?_
    intro f₀ hA hR
    have hK : (f₀ : Ω) ∈ K := (Z.hA₁.1.2.2 _).2 ⟨f₀, hA, 1, one_mem _, by simp⟩
    let fL : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨f₀, LocalHenselizationCharts.le_adjoinTuple_gaussVars Z hK⟩
    rw [hP₁ fL (hA₁T fL hA) f₀ hA rfl]
    exact (hΛΓ fL (hA₁T fL hA) hR).symm
  exact Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne.isRestrictionSecondChart_of_near X hG π₀ hπ₀ Λ hΛc hΛx v hv P₁ hP₁' hPa'

end
end Desingularization.LogResolution.AdditiveWords.SecondChartExtension
