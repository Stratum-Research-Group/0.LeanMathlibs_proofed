import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SameUnitBallEquivalence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericPushProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem exists_mul_eq_groundValuationRing {γ : k} (hγ : γ ≠ 0) :
    ∃ c₁ c₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω), (c₁ : k) ≠ 0 ∧ (c₁ : k) * γ = c₂ := by
  by_cases h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω γ) ≤ 1
  · exact ⟨1, ⟨γ, h⟩, one_ne_zero, one_mul γ⟩
  · refine ⟨⟨γ⁻¹, ?_⟩, 1, inv_ne_zero hγ, inv_mul_cancel₀ hγ⟩
    show Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω γ⁻¹) ≤ 1
    rw [map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))

theorem coe_algebraMap_groundValuationRing {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) :
    ((algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) B c : B) : Ω) = algebraMap k Ω (c : k) := rfl

theorem map_algebraMap_groundValuationRing {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (π : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) : π (algebraMap _ B c) = algebraMap k Ω (c : k) := by
  rw [π.commutes]; rfl

theorem norm_map_eq_of_isMonomial {L : IntermediateField k Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (hRB : C.R ≤ B)
    (hinv : ∀ e ∈ C.R, ‖e‖ = 1 → e⁻¹ ∈ B) (π : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hle : ∀ f : B, ‖π f‖ ≤ 1)
    (hπx : ∀ i (f : B), (f : Ω) = C.x i → ‖π f‖ = ‖C.x i‖) (f : B) (hf : C.IsMonomial (f : Ω)) :
    ‖π f‖ = ‖(f : Ω)‖ := by
  obtain ⟨γ, hγ, e, heR, he1, α, hfe⟩ := hf
  obtain ⟨c₁, c₂, hc₁, hc⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.exists_mul_eq_groundValuationRing (Ω := Ω) hγ
  let G₁ : B := algebraMap _ B c₁
  let G₂ : B := algebraMap _ B c₂
  have hx0 := C.boundaryCoord_ne_zero
  let Xb : Fin C.r → B := fun i => ⟨C.x i, hRB (C.x_mem i).1⟩
  let U : B := ∏ i, Xb i ^ (α i).toNat
  let V : B := ∏ i, Xb i ^ (-α i).toNat
  let E : B := ⟨e, hRB heR⟩
  have he1' : ‖e‖ = 1 := by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) he1; simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply] using this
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
  have key : G₁ * f * V = G₂ * E * U := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, U, V, E, Xb, G₁, G₂, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.coe_algebraMap_groundValuationRing, SubmonoidClass.coe_finsetProd,
      SubmonoidClass.coe_pow]
    rw [hfe, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ToricSubalgebra.prod_zpow_eq_div _ hx0 α, ← hc, map_mul]
    have hV0' : ∏ i, C.x i ^ (-α i).toNat ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx0 i)
    field_simp
  have k1 := congrArg (fun z => ‖π z‖) key
  have k2 := congrArg (fun z : B => ‖(z : Ω)‖) key
  simp only [map_mul, norm_mul, Subalgebra.coe_mul] at k1 k2
  rw [hE, hU, hV, mul_one, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.map_algebraMap_groundValuationRing, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.map_algebraMap_groundValuationRing] at k1
  rw [show ‖((E : B) : Ω)‖ = 1 from he1', mul_one] at k2
  simp only [G₁, G₂, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.coe_algebraMap_groundValuationRing] at k2
  have hVn : 0 < ‖(V : Ω)‖ := norm_pos_iff.2 hV0
  have hG : 0 < ‖algebraMap k Ω (c₁ : k)‖ :=
    norm_pos_iff.2 ((map_ne_zero_iff _ (algebraMap k Ω).injective).2 hc₁)
  have := k1.trans k2.symm
  exact mul_left_cancel₀ hG.ne' (mul_right_cancel₀ hVn.ne' this)

theorem variables_mem_productChartRing (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (i : Fin (Z.m + 1)) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a := by
  refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z (Z.den.1 ?_)
  rcases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_eq_distinguishedVar_or_gaussVar Z i with h | ⟨l, h⟩
  · rw [h]
    refine ⟨⟨Y.u, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.distinguishedVar_mem_adjoinParams_gaussVar Z⟩, ?_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extensionEmbedding_distinguishedVar Z⟩
    exact (le_sup_right (a := Z.A₁) (b := Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (insert Y.u (Set.range Z.b))))
      (Algebra.subset_adjoin (Set.mem_insert _ _))
  · rw [h]
    refine ⟨⟨Z.b l, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.gaussVar_mem_adjoinParams Z l⟩, ?_, Z.Qb_b l _ rfl⟩
    exact (le_sup_right (a := Z.A₁) (b := Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (insert Y.u (Set.range Z.b))))
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨l, rfl⟩))

theorem isMonomial_variables (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (i : Fin (Z.m + 1)) : Z.R₁.IsMonomial (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i) := by
  rcases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_eq_distinguishedVar_or_gaussVar Z i with h | ⟨l, h⟩
  · rw [h]; exact Z.mono.1
  · rw [h]; exact Z.mono.2 l

theorem norm_variables_of_liesOver (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (π : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x π) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z)
    (h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z π P) (i : Fin (Z.m + 1)) : ‖P.2 i‖ = ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i‖ := by
  rw [← h.2 i ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z i⟩ rfl]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_map_eq_of_isMonomial Z.R₁ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.inv_mem_productChartRing_of_norm_eq_one Z.R₁) π (fun f => (hπ.1 f).1) hπ.2 _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isMonomial_variables Z i)

theorem mem_monomialVariablesLevel_of_sameUnitBall (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (hL : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.PointUnderLiesInLevelSix Z) (Q Q' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (hQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsConjugateOverGenericPoint Z Q)
    (h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.SameUnitBall Z Q Q') : Q' ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.level Z 6 := by
  have : ∃ π, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x π ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z π Q' := by
    rcases h with rfl | ⟨π, π', hπ, -, ho', hs⟩
    · exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.exists_isCenteredPoint_liesOver hB Z Q hQ
    · exact ⟨π', Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isCentredPoint_of_inSameUnitBall hπ hs, ho'⟩
  obtain ⟨π, hπ, ho⟩ := this
  exact ⟨hL π Q'.1 hπ ho.1, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_variables_of_liesOver Z π hπ Q' ho⟩
