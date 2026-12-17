import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallNormsMonomialNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable (w : Valuation Ω ℝ≥0)
theorem localHenselization_mono {B B' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} (h : B ≤ B') : localHenselization w B ⊆ localHenselization w B' := by
  rintro g ⟨G, θ₀, θ, hm, hco, h0, he, hd, hθ, hg⟩
  exact ⟨G, θ₀, θ, hm, fun i => localizationAtCenter_mono w h (hco i), localizationAtCenter_mono w h h0, he, hd, hθ,
    localizationAtCenter_mono w (sup_le_sup_right h _) hg⟩

theorem localizationAtCenter_subset_localHenselization (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) : localizationAtCenter w B ⊆ localHenselization w B := by
  intro g hg
  refine ⟨Polynomial.X, 0, 0, Polynomial.monic_X, fun _ => ?_, ⟨0, zero_mem _, 1, one_mem _, map_one w, by simp⟩,
    by simp, by simp, by simp, localizationAtCenter_mono w le_sup_left hg⟩
  rw [Polynomial.coeff_X]
  split_ifs
  · exact ⟨1, one_mem _, 1, one_mem _, map_one w, by simp⟩
  · exact ⟨0, zero_mem _, 1, one_mem _, map_one w, by simp⟩

theorem mem_localHenselization_of_mem (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) : ∀ f ∈ B, f ∈ localHenselization w B :=
  fun f hf => localizationAtCenter_subset_localHenselization w B (le_centerSubalgebra w B hf)
end

theorem symm_eq_parameterFamily_aut_symm {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (Φ : ParameterFamily K a) (h : Ω ≃ₐ[k] Ω)
    (hh : ∀ z, ‖h z‖ = ‖z‖) (hhg : ∀ f ∈ adjoinParams K a, h f = Φ.g f) : ∀ f ∈ K, h.symm f = Φ.g.symm f := by
  intro f hf
  have hK : f ∈ adjoinParams K a := (le_sup_left : K ≤ adjoinParams K a) hf
  have hfH : f ∈ henselization (normValuation Ω) (adjoinParams K a) := mem_henselization_of_mem _ f hK
  have hy : Φ.g.symm f ∈ henselization (normValuation Ω) (adjoinParams K a) := by
    have : f ∈ Φ.g '' henselization (normValuation Ω) (adjoinParams K a) := by rw [Φ.hens_eq]; exact hfH
    obtain ⟨y, hy, rfl⟩ := this; simpa using hy
  have e := eq_on_henselization_of_isometry h Φ.g hh Φ.iso (adjoinParams K a) hhg _ hy
  rw [AlgEquiv.symm_apply_eq, e, AlgEquiv.apply_symm_apply]

theorem normValuation_one_add_eq_one_of_isGaussTuple {K' : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (hGa : IsGaussTuple (normValuation Ω) K'.val a 1)
    (l : Fin N) : normValuation Ω (1 + a l) = 1 := by
  have h1 : normValuation Ω (a l) = 1 := by simpa using hGa.1 l
  refine le_antisymm ((Valuation.map_add _ _ _).trans (by rw [map_one, h1, max_self])) ?_
  have := hGa.2 (MvPolynomial.C 1 + MvPolynomial.X l) 0
  simpa [MvPolynomial.coeff_X] using this

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem map_mem_of_map_generators_mem (Z : LaterGaussExtension Y) (A₀ S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hA₀ : A₀ ≤ X.C₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (BallDynamics.allVars Z))) (h : Ω ≃ₐ[k] Ω)
    (hC : ∀ f ∈ X.C₁.R, h f ∈ S) (hv : ∀ i, h (BallDynamics.allVars Z i) ∈ S) : ∀ f ∈ A₀, h f ∈ S := by
  have hle : X.C₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (BallDynamics.allVars Z)) ≤ S.comap ((h : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) := by
    refine sup_le (fun f hf => hC f hf) ?_
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact hv i
  intro f hf; exact hle (hA₀ hf)

theorem map_mem_and_symm_map_mem_of_parameterFamily (Z : LaterGaussExtension Y) (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) (R₀.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)))
    (hA₀ : A₀ ≤ X.C₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (BallDynamics.allVars Z))) (hC2 : (X.C₂.R : Set Ω) ⊆ R₀.R)
    (hV : ∀ i, BallDynamics.allVars Z i ∈ S) (t : Fin n) (g : Ω ≃ₐ[k] Ω) (hi : ∀ y, ‖g y‖ = ‖y‖)
    (hg : ∀ f ∈ adjoinParams K a, g f = (FF t).g f) (hu : g Y.u = Y.u) (hb : ∀ i, g (Z.b i) = Z.b i) :
    (∀ f ∈ A₀, g f ∈ S) ∧ ∀ f ∈ A₀, g.symm f ∈ S := by
  have hL : localHenselization (normValuation Ω) (productChartRing X.C₂ a) ⊆ S := by
    rw [localHenselization_centerSubalgebra, hS]; exact localHenselization_mono _ (sup_le_sup_right (fun f hf => hC2 hf) _)
  have fixv : ∀ i, g (BallDynamics.allVars Z i) = BallDynamics.allVars Z i := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · simpa [BallDynamics.allVars] using hu
    · simpa [BallDynamics.allVars] using hb j
  have hK : ∀ f ∈ X.C₁.R, f ∈ K := mem_of_mem_valuationChart_ring X.C₁
  refine ⟨map_mem_of_map_generators_mem Z A₀ S hA₀ g (fun f hf => ?_) (fun i => by rw [fixv]; exact hV i),
    map_mem_of_map_generators_mem Z A₀ S hA₀ g.symm (fun f hf => ?_) (fun i => ?_)⟩
  · rw [hg f ((le_sup_left : K ≤ adjoinParams K a) (hK f hf))]; exact hL (X.g_mem t f hf).1
  · rw [symm_eq_parameterFamily_aut_symm (FF t) g hi hg f (hK f hf)]; exact hL (X.g_mem t f hf).2
  · rw [(AlgEquiv.symm_apply_eq _).mpr (fixv i).symm]; exact hV i

theorem map_mem_and_symm_map_mem_of_torusAction (Z : LaterGaussExtension Y) (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) (R₀.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)))
    (hA₀ : A₀ ≤ X.C₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (BallDynamics.allVars Z))) (hC2 : (X.C₂.R : Set Ω) ⊆ R₀.R)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1)
    (hV : ∀ i, BallDynamics.allVars Z i ∈ S) (g : Ω ≃ₐ[k] Ω) (hg : IsNormPreservingTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g) :
    (∀ f ∈ A₀, g f ∈ S) ∧ ∀ f ∈ A₀, g.symm f ∈ S := by
  have inS : ∀ f ∈ R₀.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a), f ∈ S := fun f hf => by
    rw [← SetLike.mem_coe, hS]; exact mem_localHenselization_of_mem _ _ f hf
  have hR : ∀ f ∈ R₀.R, f ∈ S := fun f hf => inS f (le_sup_left (a := R₀.R) hf)
  have ha : ∀ l, 1 + a l ∈ S := fun l =>
    inS _ (add_mem (one_mem _) ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨l, rfl⟩)))
  have hai : ∀ l, (1 + a l)⁻¹ ∈ S := by
    intro l; rw [← SetLike.mem_coe, hS]
    refine localizationAtCenter_subset_localHenselization _ _ ⟨1, one_mem _, 1 + a l, ?_, normValuation_one_add_eq_one_of_isGaussTuple hGa l, by simp⟩
    exact add_mem (one_mem _) ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨l, rfl⟩))
  have h0 : ∀ l, 1 + a l ≠ 0 := fun l h => by have := normValuation_one_add_eq_one_of_isGaussTuple hGa l; rw [h, map_zero] at this; exact zero_ne_one this
  have hK : ∀ f ∈ X.C₁.R, f ∈ K := mem_of_mem_valuationChart_ring X.C₁
  have hC12 : ∀ f ∈ X.C₁.R, f ∈ S := fun f hf => hR f (hC2 ((X.h₂ true).le.1.1 hf))
  have hmem : ∀ i, BallDynamics.allVars Z i ∈ insert Y.u (Set.range Z.b) := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · exact Set.mem_insert _ _
    · simp only [BallDynamics.allVars, Fin.cons_succ]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩
  refine ⟨map_mem_of_map_generators_mem Z A₀ S hA₀ g (fun f hf => by rw [hg.2.2.1 f (hK f hf)]; exact hC12 f hf) (fun i => ?_),
    map_mem_of_map_generators_mem Z A₀ S hA₀ g.symm
      (fun f hf => by rw [(AlgEquiv.symm_apply_eq _).mpr (hg.2.2.1 f (hK f hf)).symm]; exact hC12 f hf) (fun i => ?_)⟩
  · rcases hg.2.2.2 _ (hmem i) with e | ⟨l, e⟩
    · rw [e]; exact hV i
    · rw [e]; exact mul_mem (hV i) (ha l)
  · rcases hg.2.2.2 _ (hmem i) with e | ⟨l, e⟩
    · rw [(AlgEquiv.symm_apply_eq _).mpr e.symm]; exact hV i
    · have : g.symm (BallDynamics.allVars Z i) = BallDynamics.allVars Z i * (1 + a l)⁻¹ := by
        rw [AlgEquiv.symm_apply_eq, map_mul, map_inv₀, e, map_add, map_one, hg.2.1 l, mul_assoc,
          mul_inv_cancel₀ (h0 l), mul_one]
      rw [this]; exact mul_mem (hV i) (hai l)

end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
