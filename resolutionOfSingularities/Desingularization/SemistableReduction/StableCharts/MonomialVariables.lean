import Desingularization.SemistableReduction.StableCharts.SameUnitBall
import Desingularization.SemistableReduction.StableCharts.GenericDynamicsAxioms
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem norm_apply_eq_of_isMonomial {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {B : Subalgebra k Ω} (hRB : C.R ≤ B)
    (hinv : ∀ e ∈ C.R, ‖e‖ = 1 → e⁻¹ ∈ B) (π : B →ₐ[k] Ω) (hle : ∀ f : B, ‖π f‖ ≤ 1)
    (hπx : ∀ i (f : B), (f : Ω) = C.x i → ‖π f‖ = ‖C.x i‖) (f : B) (hf : C.IsMonomial (f : Ω)) :
    ‖π f‖ = ‖(f : Ω)‖ := by
  obtain ⟨e, heR, he1, α, hfe⟩ := hf
  have hx0 := C.monomialCoordinates_ne_zero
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
    rw [hfe, ToricPointFractions.prod_zpow_eq_div _ hx0 α]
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

theorem variables_mem_productChartRing (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : parameterAndGaussVariables Z i ∈ productChartRing Z.R₁ a := by
  refine chart_le_productChartRing Z (Z.den.1 ?_)
  rcases variables_eq_parameter_or_gaussVariables Z i with h | ⟨l, h⟩
  · rw [h]
    refine ⟨⟨Y.u, parameter_mem_adjoinTuple Z⟩, ?_, extendedEmbedding_parameter Z⟩
    exact (le_sup_right (a := Z.A₁) (b := Algebra.adjoin k (insert Y.u (Set.range Z.b))))
      (Algebra.subset_adjoin (Set.mem_insert _ _))
  · rw [h]
    refine ⟨⟨Z.b l, gaussVariables_mem_adjoinTuple Z l⟩, ?_, Z.Qb_b l _ rfl⟩
    exact (le_sup_right (a := Z.A₁) (b := Algebra.adjoin k (insert Y.u (Set.range Z.b))))
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨l, rfl⟩))

theorem isMonomial_variables (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : Z.R₁.IsMonomial (parameterAndGaussVariables Z i) := by
  rcases variables_eq_parameter_or_gaussVariables Z i with h | ⟨l, h⟩
  · rw [h]; exact Z.mono.1
  · rw [h]; exact Z.mono.2 l

theorem norm_variables_of_liesOver (Z : LaterGaussExtension Y) (π : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π) (P : Point Z)
    (h : LiesOver Z π P) (i : Fin (Z.m + 1)) : ‖P.2 i‖ = ‖parameterAndGaussVariables Z i‖ := by
  rw [← h.2 i ⟨parameterAndGaussVariables Z i, variables_mem_productChartRing Z i⟩ rfl]
  exact norm_apply_eq_of_isMonomial Z.R₁ (chart_le_productChartRing Z) (inv_mem_productChartRing Z.R₁) π (fun f => (hπ.1 f).1) hπ.2 _ (isMonomial_variables Z i)

theorem mem_levelSet_six_of_sameUnitBall (hB : LargeField k Ω) (Z : LaterGaussExtension Y) (hL : UnderPointInLevelSix Z) (Q Q' : Point Z) (hQ : IsConjugateOfLaterIdentity Z Q)
    (h : SameUnitBall Z Q Q') : Q' ∈ levelSet Z 6 := by
  have : ∃ π, IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π ∧ LiesOver Z π Q' := by
    rcases h with rfl | ⟨π, π', hπ, -, ho', hs⟩
    · exact exists_isCentredPoint_liesOver_of_isConjugateOfIdentity hB Z Q hQ
    · exact ⟨π', isCentredPoint_of_inUnitBallOf hπ hs, ho'⟩
  obtain ⟨π, hπ, ho⟩ := this
  exact ⟨hL π Q'.1 hπ ho.1, norm_variables_of_liesOver Z π hπ Q' ho⟩

end
end GenericShiftDynamics
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
