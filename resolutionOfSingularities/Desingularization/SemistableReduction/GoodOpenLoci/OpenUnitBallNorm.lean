import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.StableCharts.HenselianIdentityPrinciple
import Mathlib.Algebra.MvPolynomial.Funext
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.OneParameterFlows.UnitBallValuation
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.HenselEtaleLift

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem openUnitBall_isPrime : (openUnitBall F).IsPrime := by
  refine ⟨fun ht => one_notMem_openUnitBall (ht ▸ Submodule.mem_top), fun {x y} hxy => ?_⟩
  by_contra hn
  have hx : ‖(x : F)‖ = 1 :=
    le_antisymm (mem_closedUnitBall_iff_norm_le_one.1 x.2) (not_lt.1 fun h => hn (Or.inl (mem_openUnitBall_iff_norm_lt_one.2 h)))
  have hy : ‖(y : F)‖ = 1 :=
    le_antisymm (mem_closedUnitBall_iff_norm_le_one.1 y.2) (not_lt.1 fun h => hn (Or.inr (mem_openUnitBall_iff_norm_lt_one.2 h)))
  have : ‖((x * y : closedUnitBall F) : F)‖ < 1 := mem_openUnitBall_iff_norm_lt_one.1 hxy
  rw [Subring.coe_mul, norm_mul, hx, hy, one_mul] at this
  exact lt_irrefl _ this

theorem exists_mem_norm_eval_eq_one_of_infinite_separated {e : ℕ} {ι : Type*} (S : Finset ι)
    (q : ι → MvPolynomial (Fin e) F) (hq : ∀ j ∈ S, ∀ d, ‖(q j).coeff d‖ ≤ 1)
    (hq1 : ∀ j ∈ S, ∃ d, ‖(q j).coeff d‖ = 1) (Λ : Set F) (hΛ : ∀ l ∈ Λ, ‖l‖ ≤ 1)
    (hΛd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l ≠ l' → ‖l - l'‖ = 1) (hΛi : Λ.Infinite) :
    ∃ c : Fin e → F, (∀ i, c i ∈ Λ) ∧ ∀ j ∈ S, ‖eval c (q j)‖ = 1 := by
  classical
  have := openUnitBall_isPrime (F := F)
  have : Infinite Λ := hΛi.to_subtype
  let a : Λ → closedUnitBall F := fun l => ⟨l, mem_closedUnitBall_iff_norm_le_one.2 (hΛ l l.2)⟩
  have hlift : ∀ j, j ∈ S → ∃ q' : MvPolynomial (Fin e) (closedUnitBall F), map (closedUnitBall F).subtype q' = q j := by
    intro j hj
    have : q j ∈ Set.range (map (closedUnitBall F).subtype : MvPolynomial (Fin e) (closedUnitBall F) →+* _) := by
      rw [mem_range_map_iff_coeffs_subset]
      intro x hx
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨⟨_, mem_closedUnitBall_iff_norm_le_one.2 (hq j hj d)⟩, rfl⟩
    obtain ⟨q', hq'⟩ := this
    exact ⟨q', hq'⟩
  choose! q' hq' using hlift
  let mk := Ideal.Quotient.mk (openUnitBall F)
  have hfac : ∀ j ∈ S, map mk (q' j) ≠ 0 := by
    intro j hj h0
    obtain ⟨d, hd⟩ := hq1 j hj
    have h1 := congrArg (coeff d) h0
    rw [coeff_map, MvPolynomial.coeff_zero_apply, Ideal.Quotient.eq_zero_iff_mem, mem_openUnitBall_iff_norm_lt_one] at h1
    have h2 : ((coeff d (q' j) : closedUnitBall F) : F) = (q j).coeff d := by
      rw [← hq' j hj, coeff_map]; rfl
    rw [h2, hd] at h1
    exact lt_irrefl _ h1
  have hP : (∏ j ∈ S, map mk (q' j)) ≠ 0 := Finset.prod_ne_zero_iff.2 hfac
  have hinj : Function.Injective fun l : Λ => mk (a l) := by
    intro l l' h
    have h1 : a l - a l' ∈ openUnitBall F := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h
    rw [mem_openUnitBall_iff_norm_lt_one] at h1
    by_contra hne
    have h2 : ((a l - a l' : closedUnitBall F) : F) = (l : F) - l' := rfl
    rw [h2, hΛd l l.2 l' l'.2 (fun h => hne (Subtype.ext h))] at h1
    exact lt_irrefl _ h1
  have hs : ∀ i : Fin e, (Set.range fun l : Λ => mk (a l)).Infinite := fun _ =>
    Set.infinite_range_of_injective hinj
  obtain ⟨x, hx, hne⟩ : ∃ x ∈ Set.pi Set.univ (fun _ : Fin e => Set.range fun l : Λ => mk (a l)),
      eval x (∏ j ∈ S, map mk (q' j)) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hP (funext_set (fun _ => Set.range fun l : Λ => mk (a l)) hs (q := 0) fun x hx => by
      rw [hall x hx, map_zero])
  have hx' : ∀ i, ∃ l : Λ, mk (a l) = x i := fun i => hx i (Set.mem_univ _)
  choose c hc using hx'
  refine ⟨fun i => (c i : F), fun i => (c i).2, fun j hj => ?_⟩
  rw [map_prod] at hne
  have hj0 := Finset.prod_ne_zero_iff.1 hne j hj
  have e1 : eval x (map mk (q' j)) = mk (eval (fun i => a (c i)) (q' j)) := by
    rw [eval_map]
    show eval₂ mk x (q' j) = mk (eval₂ (RingHom.id _) (fun i => a (c i)) (q' j))
    rw [eval₂_comp_left, RingHom.comp_id]
    congr 1
    funext i; simp [hc]
  have e2 : ((eval (fun i => a (c i)) (q' j) : closedUnitBall F) : F) = eval (fun i => (c i : F)) (q j) := by
    rw [← hq' j hj, eval_map]
    show (closedUnitBall F).subtype (eval₂ (RingHom.id _) (fun i => a (c i)) (q' j)) = _
    rw [eval₂_comp_left, RingHom.comp_id]
    rfl
  rw [e1, Ne, Ideal.Quotient.eq_zero_iff_mem, mem_openUnitBall_iff_norm_lt_one, not_lt, e2] at hj0
  refine le_antisymm ?_ hj0
  rw [← e2]; exact mem_closedUnitBall_iff_norm_le_one.1 (eval (fun i => a (c i)) (q' j)).2

theorem exists_polynomial_norm_eval_aeval_eq_one {k : Type*} [Field k] [Algebra k F] {ω : F}
    (hω : ∀ g : Polynomial k, g ≠ 0 → ‖Polynomial.aeval ω g‖ = 1) {e : ℕ} {ι : Type*} (S : Finset ι)
    (q : ι → MvPolynomial (Fin e) F) (hq : ∀ j ∈ S, ∀ d, ‖(q j).coeff d‖ ≤ 1)
    (hq1 : ∀ j ∈ S, ∃ d, ‖(q j).coeff d‖ = 1) :
    ∃ c : Fin e → Polynomial k, ∀ j ∈ S, ‖eval (fun i => Polynomial.aeval ω (c i)) (q j)‖ = 1 := by
  classical
  have hinj : Function.Injective fun g : Polynomial k => Polynomial.aeval ω g := by
    intro g g' h
    by_contra hne
    have := hω (g - g') (sub_ne_zero.2 hne)
    rw [map_sub, show Polynomial.aeval ω g = Polynomial.aeval ω g' from h, sub_self,
      norm_zero] at this
    exact zero_ne_one this
  obtain ⟨c, hc, hS⟩ := exists_mem_norm_eval_eq_one_of_infinite_separated S q hq hq1
    (Set.range fun g : Polynomial k => Polynomial.aeval ω g)
    (by
      rintro _ ⟨g, rfl⟩
      by_cases hg : g = 0
      · simp [hg]
      · exact (hω g hg).le)
    (by
      rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩ hne
      rw [← map_sub]
      exact hω _ (sub_ne_zero.2 fun h => hne (by rw [h])))
    (Set.infinite_range_of_injective hinj)
  choose g hg using hc
  refine ⟨g, fun j hj => ?_⟩
  have : (fun i => Polynomial.aeval ω (g i)) = c := funext hg
  rw [this]; exact hS j hj

theorem norm_algebraMap_le_one {k : Type*} [Field k] [Algebra k F]
    (htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k F c‖ = 1) (c : k) : ‖algebraMap k F c‖ ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (htriv c hc).le

theorem norm_aeval_le_one {k : Type*} [Field k] [Algebra k F] {ω : F} (hω : ‖ω‖ ≤ 1)
    (htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k F c‖ = 1) (g : Polynomial k) :
    ‖Polynomial.aeval ω g‖ ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [Algebra.smul_def, norm_mul, norm_pow]
  exact mul_le_one₀ (norm_algebraMap_le_one htriv _) (by positivity) (pow_le_one₀ (norm_nonneg _) hω)

theorem norm_aeval_sub_aeval_le {k : Type*} [Field k] [Algebra k F] {ω ω' : F} (hω : ‖ω‖ ≤ 1)
    (hω' : ‖ω'‖ ≤ 1) (htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k F c‖ = 1) (g : Polynomial k) :
    ‖Polynomial.aeval ω g - Polynomial.aeval ω' g‖ ≤ ‖ω - ω'‖ := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_sub, ← (Commute.all ω ω').mul_geom_sum₂ i,
    norm_mul, norm_mul]
  have hgeom : ‖∑ m ∈ Finset.range i, ω ^ m * ω' ^ (i - 1 - m)‖ ≤ 1 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun m _ => ?_
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hω) (by positivity)
      (pow_le_one₀ (norm_nonneg _) hω')
  calc ‖algebraMap k F (g.coeff i)‖ * (‖ω - ω'‖ * ‖∑ m ∈ Finset.range i, ω ^ m * ω' ^ (i - 1 - m)‖)
      ≤ 1 * (‖ω - ω'‖ * 1) := by
        gcongr
        · exact norm_algebraMap_le_one htriv _
    _ = ‖ω - ω'‖ := by ring

end Desingularization.SemistableReduction.OneParameterFlows.UnitBallValuation
