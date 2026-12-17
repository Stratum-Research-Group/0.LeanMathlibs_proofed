import Desingularization.LogResolution.StableChartRefinement.SameChartBall
import Desingularization.LogResolution.StableChartRefinement.GenericDynamics
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem norm_map_eq_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {B : Subalgebra k Ω} (hRB : C.R ≤ B)
    (hinv : ∀ e ∈ C.R, ‖e‖ = 1 → e⁻¹ ∈ B) (π : B →ₐ[k] Ω) (hle : ∀ f : B, ‖π f‖ ≤ 1)
    (hπx : ∀ i (f : B), (f : Ω) = C.x i → ‖π f‖ = ‖C.x i‖) (f : B) (hf : C.IsMonomial (f : Ω)) :
    ‖π f‖ = ‖(f : Ω)‖ := by
  obtain ⟨e, heR, he1, α, hfe⟩ := hf
  have hx0 := C.monomialCoords_ne_zero
  let Xb : Fin C.r → B := fun i => ⟨C.x i, hRB (C.x_mem i).1⟩
  let U : B := ∏ i, Xb i ^ (α i).toNat
  let V : B := ∏ i, Xb i ^ (-α i).toNat
  let E : B := ⟨e, hRB heR⟩
  have he1' : ‖e‖ = 1 := by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) he1; simpa [normValuation_apply] using this
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at he1'; exact zero_ne_one he1'
  have hE : ‖π E‖ = 1 := by
    have hi := hinv e heR he1'
    have hm : E * ⟨_, hi⟩ = 1 := Subtype.ext (by simp [E, he0])
    have h1 := congrArg (fun z => ‖π z‖) hm
    simp only [map_mul, norm_mul, map_one, norm_one] at h1
    have a1 := hle E
    have a2 := hle ⟨_, hi⟩
    by_contra hne
    have hlt : ‖π E‖ < 1 := lt_of_le_of_ne a1 hne
    have : ‖π E‖ * ‖π ⟨_, hi⟩‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) a2) hlt
    exact absurd h1 (ne_of_lt this)
  have hXn : ∀ i, ‖π (Xb i)‖ = ‖C.x i‖ := fun i => hπx i (Xb i) rfl
  have hU : ‖π U‖ = ‖(U : Ω)‖ := by
    simp only [U, map_prod, map_pow, norm_prod, norm_pow, hXn, SubmonoidClass.coe_finsetProd,
      SubmonoidClass.coe_pow, Xb]
  have hV : ‖π V‖ = ‖(V : Ω)‖ := by
    simp only [V, map_prod, map_pow, norm_prod, norm_pow, hXn, SubmonoidClass.coe_finsetProd,
      SubmonoidClass.coe_pow, Xb]
  have hV0 : (V : Ω) ≠ 0 := by
    simp only [V, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, Xb]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx0 i)
  have key : f * V = E * U := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, U, V, E, Xb, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    rw [hfe, LaurentMonomial.prod_zpow_eq_div _ hx0 α]
    rw [mul_assoc, div_mul_cancel₀]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx0 i)
  have k1 := congrArg (fun z => ‖π z‖) key
  have k2 := congrArg (fun z : B => ‖(z : Ω)‖) key
  simp only [map_mul, norm_mul, Subalgebra.coe_mul] at k1 k2
  rw [hE, hU, hV, one_mul] at k1
  rw [show ‖((E : B) : Ω)‖ = 1 from he1', one_mul] at k2
  have hVn : 0 < ‖(V : Ω)‖ := norm_pos_iff.2 hV0
  have := k1.trans k2.symm
  exact mul_right_cancel₀ hVn.ne' this

theorem variables_mem_centerSubalgebraAdjoin (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : allGaussVars Z i ∈ centerSubalgebraSupAdjoin Z.R₁ a := by
  refine centerRing_chart_le_centerSubalgebraAdjoin Z (Z.den.1 ?_)
  rcases variables_eq_gaussVariable_or_gaussVars Z i with h | ⟨l, h⟩
  · rw [h]
    refine ⟨⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩, ?_, extendedPoint_gaussVariable Z⟩
    exact (le_sup_right (a := Z.A₁) (b := Algebra.adjoin k (insert Y.u (Set.range Z.b))))
      (Algebra.subset_adjoin (Set.mem_insert _ _))
  · rw [h]
    refine ⟨⟨Z.b l, gaussVars_mem_adjoinTuple Z l⟩, ?_, Z.Qb_b l _ rfl⟩
    exact (le_sup_right (a := Z.A₁) (b := Algebra.adjoin k (insert Y.u (Set.range Z.b))))
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨l, rfl⟩))

theorem variables_isMonomial (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : Z.R₁.IsMonomial (allGaussVars Z i) := by
  rcases variables_eq_gaussVariable_or_gaussVars Z i with h | ⟨l, h⟩
  · rw [h]; exact Z.mono.1
  · rw [h]; exact Z.mono.2 l

theorem norm_point_snd_eq_norm_variables (Z : GaussExtension Y) (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π) (P : Point Z)
    (h : LiesOver Z π P) (i : Fin (Z.m + 1)) : ‖P.2 i‖ = ‖allGaussVars Z i‖ := by
  rw [← h.2 i ⟨allGaussVars Z i, variables_mem_centerSubalgebraAdjoin Z i⟩ rfl]
  exact norm_map_eq_of_isMonomial Z.R₁ (centerRing_chart_le_centerSubalgebraAdjoin Z) (inv_mem_centerSubalgebraAdjoin Z.R₁) π (fun f => (hπ.1 f).1) hπ.2 _ (variables_isMonomial Z i)

theorem mem_levelSet_six_of_sameChartBall (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) (hL : UnderPointMemLevelSix Z) (Q Q' : Point Z) (hQ : IsConjugateOverChartPoint Z Q)
    (h : SameChartBall Z Q Q') : Q' ∈ levelSet Z 6 := by
  have : ∃ π, IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π ∧ LiesOver Z π Q' := by
    rcases h with rfl | ⟨π, π', hπ, -, ho', hs⟩
    · exact exists_isCentredPoint_liesOver_of_isConjugateOverChartPoint hB Z Q hQ
    · exact ⟨π', isCentredPoint_of_isInUnitBallOf hπ hs, ho'⟩
  obtain ⟨π, hπ, ho⟩ := this
  exact ⟨hL π Q'.1 hπ ho.1, norm_point_snd_eq_norm_variables Z π hπ Q' ho⟩
