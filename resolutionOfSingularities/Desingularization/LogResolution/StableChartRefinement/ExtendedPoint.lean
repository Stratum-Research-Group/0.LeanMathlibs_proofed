import Desingularization.LogResolution.StableChartRefinement.ScaledParameters
import Desingularization.HenselianFunctions.TranslationDisc
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.NormValuationBounds
import Desingularization.LogResolution.StableChartRefinement.GaussTupleHeadTail
import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension
import Desingularization.LogResolution.StableChartRefinement.HenselianIdentityPrinciple
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem gaussVariable_mem_adjoinTuple : Y.u ∈ adjoinTuple K ![Y.u] :=
  (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ _) (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)

theorem variables_mem_adjoinTuple (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : allGaussVars Z i ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (le_sup_left : adjoinTuple K ![Y.u] ≤ _) gaussVariable_mem_adjoinTuple
  · exact (le_sup_right : adjoin k (Set.range Z.b) ≤ _) (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)

theorem extendedPoint_variables (Z : GaussExtension Y) (i : Fin (Z.m + 1)) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) = allGaussVars Z i) :
    Z.Qb f = allGaussVars Z i := by
  revert f
  refine Fin.cases ?_ (fun j => ?_) i
  · intro f hf
    rw [Z.Qb_Q ⟨Y.u, gaussVariable_mem_adjoinTuple⟩ f hf.symm, Y.Q_u _ rfl]; rfl
  · intro f hf
    exact Z.Qb_b j f hf

theorem eq_val_of_liesOver (Z : GaussExtension Y) (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (P : Point Z) (h : LiesOver Z π P)
    (h' : LiesOver Z (centerSubalgebraSupAdjoin Z.R₁ a).val P) : π = (centerSubalgebraSupAdjoin Z.R₁ a).val := by
  let E : Subalgebra k Ω := (AlgHom.equalizer π (centerSubalgebraSupAdjoin Z.R₁ a).val).map (centerSubalgebraSupAdjoin Z.R₁ a).val
  have hE : ∀ g (hg : g ∈ centerSubalgebraSupAdjoin Z.R₁ a), g ∈ E → π ⟨g, hg⟩ = g := by
    rintro g hg ⟨y, hy, rfl⟩; exact hy
  have hden : ∀ z : adjoinTuple (adjoinTuple K ![Y.u]) Z.b,
      (z : Ω) ∈ Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) → Z.Qb z ∈ Z.R₁.R :=
    fun z hz => Z.den.1 ⟨z, hz, rfl⟩
  let G : Subalgebra k Ω := (E.comap Z.Qb).map (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val
  have hAG : Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) ≤ G := by
    refine sup_le (fun y hy => ?_) (Algebra.adjoin_le fun y hy => ?_)
    · have hyK : y ∈ K := (Z.hA₁.1.2.2 y).2 ⟨y, hy, 1, one_mem _, by simp⟩
      have hyC : y ∈ X.C₁.R := by
        have : y ∈ centerLocalization (normValuation Ω) Z.A₁ := le_centerSubalgebra Z.A₁ hy
        rw [← Z.hA₁.2] at this; exact this
      let z : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨y, mem_adjoinTuple_of_mem Z hyK⟩
      have hzR : Z.Qb z ∈ centerSubalgebraSupAdjoin Z.R₁ a := centerRing_le_centerSubalgebraAdjoin Z (hden z ((le_sup_left : Z.A₁ ≤ _) hy))
      refine ⟨z, ?_, rfl⟩
      show Z.Qb z ∈ E
      refine ⟨⟨Z.Qb z, hzR⟩, ?_, rfl⟩
      have e1 := h.1.1 z ⟨y, firstChart_le_centerSubalgebraAdjoin X hyC⟩ ⟨Z.Qb z, hzR⟩ hyC rfl rfl
      have e2 := h'.1.1 z ⟨y, firstChart_le_centerSubalgebraAdjoin X hyC⟩ ⟨Z.Qb z, hzR⟩ hyC rfl rfl
      exact e1.symm.trans e2
    · obtain ⟨i, rfl⟩ := exists_variables_eq_of_mem Z hy
      let z : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨allGaussVars Z i, variables_mem_adjoinTuple Z i⟩
      have hq : Z.Qb z = allGaussVars Z i := extendedPoint_variables Z i z rfl
      refine ⟨z, ?_, rfl⟩
      show Z.Qb z ∈ E
      rw [hq]
      refine ⟨⟨allGaussVars Z i, centerRing_le_centerSubalgebraAdjoin Z (variables_mem_centerRing Z i)⟩, ?_, rfl⟩
      exact (h.2 i _ rfl).trans (h'.2 i _ rfl).symm
  have hA : ∀ z : adjoinTuple (adjoinTuple K ![Y.u]) Z.b,
      (z : Ω) ∈ Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) → Z.Qb z ∈ E := by
    intro z hz
    obtain ⟨z', hz', he⟩ := hAG hz
    have : z' = z := Subtype.ext he
    rw [← this]; exact hz'
  have hR : ∀ f (hf : f ∈ Z.R₁.R), π ⟨f, centerRing_le_centerSubalgebraAdjoin Z hf⟩ = f := by
    intro f hf
    obtain ⟨b, ⟨zb, hzb, rfl⟩, hbM, ⟨zfb, hzfb, hfb0⟩⟩ := Z.den.2 f hf
    have hfb : Z.Qb zfb = f * Z.Qb zb := hfb0
    have hbM' : Z.R₁.IsMonomial (Z.Qb zb) := hbM
    have hbT : Z.Qb zb ∈ centerSubalgebraSupAdjoin Z.R₁ a := centerRing_le_centerSubalgebraAdjoin Z (hden zb hzb)
    have hfbT : f * Z.Qb zb ∈ centerSubalgebraSupAdjoin Z.R₁ a := by rw [← hfb]; exact centerRing_le_centerSubalgebraAdjoin Z (hden zfb hzfb)
    have eb := hE _ hbT (hA zb hzb)
    have efb := hE _ hfbT (by rw [← hfb]; exact hA zfb hzfb)
    have m : (⟨f, centerRing_le_centerSubalgebraAdjoin Z hf⟩ : centerSubalgebraSupAdjoin Z.R₁ a) * ⟨Z.Qb zb, hbT⟩ = ⟨f * Z.Qb zb, hfbT⟩ := rfl
    have := congrArg π m
    rw [map_mul, eb, efb] at this
    exact mul_right_cancel₀ (ne_zero_of_isMonomial Z.R₁ hbM') this
  refine algHom_ext_centerSubalgebra_sup_adjoin π (centerSubalgebraSupAdjoin Z.R₁ a).val (fun f hf => (hR f hf).trans rfl) (fun f hf => ?_)
  obtain ⟨i, rfl⟩ := hf
  have hai : a i ∈ centerSubalgebraSupAdjoin X.C₁ a := le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _)
    (Algebra.subset_adjoin ⟨i, rfl⟩))
  exact (h.1.2 i ⟨a i, hai⟩ _ rfl rfl).symm.trans (h'.1.2 i ⟨a i, hai⟩ _ rfl rfl)

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
