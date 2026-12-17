import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.WeightedGaussValuation.SemistableSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
open scoped NNReal
open Polynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.WeightedGaussValuation
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem localizationAtCenter_subset_of_isAffineModel {K : IntermediateField k Ω} {B : Subalgebra (groundValuationRing k w) Ω} (hB : IsAffineModel w K B) :
    localizationAtCenter w B ⊆ (K : Set Ω) := by
  rintro f ⟨g, hg, h, hh, -, rfl⟩
  exact (hB.2.2 _).mpr ⟨g, hg, h, hh, rfl⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2400000 in
theorem algebraicIndependentChartCoord_of_allChartsHaveStandardForm (hP : ChartDescent.AllChartsHaveStandardForm k Ω w) : AlgebraicIndependentChartCoord k Ω w := by
  intro K S
  obtain ⟨θ, G, hmon, hcoef, hev, -, hRc⟩ := hP K S
  obtain ⟨B, hB, hRB⟩ := S.aff
  have hRK : (S.R : Set Ω) ⊆ K := by rw [hRB]; exact localizationAtCenter_subset_of_isAffineModel hB
  have htK : ∀ i, S.coord i ∈ K := by
    rintro (i | i | i)
    · exact hRK (S.x_mem i).1
    · exact hRK (S.y_mem i).1
    · exact hRK (S.W_mem i)
  let tK : S.CoordinateIndex → K := fun i => ⟨S.coord i, htK i⟩
  let A₀ : Subalgebra k K := Algebra.adjoin k (Set.range tK)
  letI : Algebra A₀ K := A₀.toAlgebra
  let Al : Subalgebra A₀ K := Subalgebra.algebraicClosure A₀ K
  letI : CommRing Al := Al.toCommRing
  letI : Algebra A₀ Al := Al.algebra
  letI : Algebra Al K := Al.toAlgebra
  have hA0 : ∀ a : K, a ∈ A₀ → a ∈ Al := fun a h => Al.algebraMap_mem (⟨a, h⟩ : A₀)
  have hof : ∀ u (hu : u ∈ K) v (hv : v ∈ K), v ≠ 0 → (⟨v, hv⟩ : K) ∈ Al →
      (⟨v * u, K.mul_mem hv hu⟩ : K) ∈ Al → (⟨u, hu⟩ : K) ∈ Al := fun u hu v hv h0 h1 h2 =>
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero fun h => h0 (congrArg Subtype.val h)) h1 h2
  let T : Subalgebra (groundValuationRing k w) Ω :=
    { carrier := {u | ∃ hu : u ∈ K, (⟨u, hu⟩ : K) ∈ Al}
      mul_mem' := fun {a b} ha hb => ⟨K.mul_mem ha.1 hb.1, Al.mul_mem ha.2 hb.2⟩
      add_mem' := fun {a b} ha hb => ⟨K.add_mem ha.1 hb.1, Al.add_mem ha.2 hb.2⟩
      algebraMap_mem' := fun γ => ⟨K.algebraMap_mem (γ : k), hA0 _ (A₀.algebraMap_mem (γ : k))⟩ }
  have htT : ∀ i, S.coord i ∈ T := fun i => ⟨htK i, hA0 _ (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have hxp : ∏ i, S.x i ≠ 0 := by
    intro h0
    have h := S.prod_eq
    rw [h0, mul_zero] at h
    exact S.pi_ne ((map_eq_zero _).mp h.symm)
  have hx0T : S.x0 ∈ T := by
    have hx0K : S.x0 ∈ K := hRK S.x0_mem.1
    have hpK : ∏ i, S.x i ∈ K := K.prod_mem fun i _ => htK (Sum.inl i)
    refine ⟨hx0K, hof _ hx0K _ hpK hxp ?_ ?_⟩
    · have : (⟨∏ i, S.x i, hpK⟩ : K) = ∏ i, tK (Sum.inl i) := Subtype.ext (by simp [tK, ValuationChart.coord])
      rw [this]
      exact Al.prod_mem fun i _ => hA0 _ (Algebra.subset_adjoin ⟨Sum.inl i, rfl⟩)
    · have : (⟨(∏ i, S.x i) * S.x0, K.mul_mem hpK hx0K⟩ : K) = algebraMap k K S.π :=
        Subtype.ext (by show (∏ i, S.x i) * S.x0 = algebraMap k Ω S.π; rw [mul_comm]; exact S.prod_eq)
      rw [this]
      exact hA0 _ (A₀.algebraMap_mem _)
  have hB0T : ChartDescent.coordSubalgebra S ≤ T := by
    refine Algebra.adjoin_le ?_
    rintro u (((hu | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨l, rfl⟩)
    · rw [Set.mem_singleton_iff] at hu; subst hu; exact hx0T
    · exact htT (Sum.inl i)
    · exact htT (Sum.inr (Sum.inl j))
    · exact htT (Sum.inr (Sum.inr l))
  have hθR : θ ∈ (S.R : Set Ω) := by
    rw [hRc]
    exact ⟨θ, (le_sup_right : Algebra.adjoin (groundValuationRing k w) {θ} ≤ ChartDescent.coordSubalgebra S ⊔ Algebra.adjoin (groundValuationRing k w) {θ})
      (Algebra.subset_adjoin rfl), 1, Subalgebra.one_mem _, map_one w, (div_one θ).symm⟩
  have hθK : θ ∈ K := hRK hθR
  have hθT : θ ∈ T := by
    refine ⟨hθK, ?_⟩
    let f : Al →+* Ω := (IntermediateField.val K).toRingHom.comp (algebraMap Al K)
    have hl : G ∈ Polynomial.lifts f := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      obtain ⟨hu, hu'⟩ := hB0T (hcoef n)
      exact ⟨⟨⟨_, hu⟩, hu'⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hmon
    have he : q.eval₂ f θ = 0 := by rw [← eval_map, hq, hev]
    have hθAl : IsAlgebraic Al (⟨θ, hθK⟩ : K) := by
      refine ⟨q, hqm.ne_zero_of_ne fun h => zero_ne_one (congrArg Subtype.val h : (0 : K) = 1),
        Subtype.val_injective ?_⟩
      have h := Polynomial.hom_eval₂ q (algebraMap Al K) (IntermediateField.val K).toRingHom ⟨θ, hθK⟩
      rw [aeval_def]
      exact h.trans he
    haveI : NoZeroDivisors Al :=
      Function.Injective.noZeroDivisors (fun a : Al => (a : K)) Subtype.val_injective rfl fun _ _ => rfl
    exact hθAl.restrictScalars A₀
  have hDT : ChartDescent.coordSubalgebra S ⊔ Algebra.adjoin (groundValuationRing k w) {θ} ≤ T :=
    sup_le hB0T (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hθT))
  have hBaseSubset : ∀ u ∈ (S.R : Set Ω), u ∈ T := by
    intro u hu
    rw [hRc] at hu
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hu
    have hh0 : h ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1
    obtain ⟨hgK, hgA⟩ := hDT hg
    obtain ⟨hhK, hhA⟩ := hDT hh
    have hqK : g / h ∈ K := K.div_mem hgK hhK
    refine ⟨hqK, hof _ hqK _ hhK hh0 hhA ?_⟩
    have : (⟨h * (g / h), K.mul_mem hhK hqK⟩ : K) = ⟨g, hgK⟩ := Subtype.ext (mul_div_cancel₀ g hh0)
    rw [this]; exact hgA
  have hBR : ∀ b ∈ B, b ∈ (S.R : Set Ω) := fun b hb => by
    rw [hRB]; exact ⟨b, hb, 1, B.one_mem, map_one w, (div_one b).symm⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range tK)) K := by
    refine ⟨fun f => ?_⟩
    obtain ⟨g, hg, h, hh, hf⟩ := (hB.2.2 f).mp f.2
    by_cases hh0 : h = 0
    · have : f = 0 := Subtype.ext (by rw [hf, hh0, div_zero]; rfl)
      rw [this]; exact isAlgebraic_zero
    · obtain ⟨hgK, hgA⟩ := hBaseSubset g (hBR g hg)
      obtain ⟨hhK, hhA⟩ := hBaseSubset h (hBR h hh)
      have hfK : (f : Ω) ∈ K := f.2
      have := hof _ hfK _ hhK hh0 hhA (by
        have e : (⟨h * f, K.mul_mem hhK hfK⟩ : K) = ⟨g, hgK⟩ :=
          Subtype.ext (by show h * (f : Ω) = g; rw [hf]; exact mul_div_cancel₀ g hh0)
        rw [e]; exact hgA)
      exact this
  have hbasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k tK
    (le_of_eq (by rw [← S.dim_eq]; simp [add_assoc]))
  exact hbasis.1.map' (f := IntermediateField.val K) Subtype.val_injective

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.WeightedGaussValuation
