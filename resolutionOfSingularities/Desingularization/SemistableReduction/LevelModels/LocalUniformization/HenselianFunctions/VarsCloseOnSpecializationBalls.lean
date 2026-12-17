import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.VarsCloseOnGenericBalls
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushMapsBall
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem exists_map_mem_localizationAtCenter_of_mem_ring (Z : LaterGaussExtension Y) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))))
    (y : Ω) (hy : y ∈ Z.R₁.R) : ∃ g B' : adjoinParams (adjoinParams K ![Y.u]) Z.b, Z.Qb g = y ∧ ‖Z.Qb B'‖ = 1 ∧
      ∀ ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω, ‖ϑ B'‖ = 1 →
        ϑ g ∈ localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _))) := by
  have hy' : y ∈ localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))) := by
    rw [← hH₀]; exact hy
  obtain ⟨A, hA, B, hB, wB, rfl⟩ := hy'
  have hmap : ∀ φ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω,
      Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => φ f) '' (H₀ : Set _)) = (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set _)).map (φ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) :=
    fun φ => (AlgHom.map_adjoin (φ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) _).symm
  rw [hmap] at hA hB
  obtain ⟨A', hA', rfl⟩ := Subalgebra.mem_map.mp hA
  obtain ⟨B', hB', rfl⟩ := Subalgebra.mem_map.mp hB
  have nB : ‖Z.Qb B'‖ = 1 := by
    change ‖Z.Qb B'‖₊ = 1 at wB; have := congrArg (fun x : ℝ≥0 => (x : ℝ)) wB; simpa using this
  refine ⟨A' / B', B', by rw [map_div₀]; rfl, nB, fun ϑ hϑ => ?_⟩
  rw [map_div₀]
  refine ⟨ϑ A', ?_, ϑ B', ?_, ?_, rfl⟩
  · rw [hmap]; exact Subalgebra.mem_map.mpr ⟨A', hA', rfl⟩
  · rw [hmap]; exact Subalgebra.mem_map.mpr ⟨B', hB', rfl⟩
  · change ‖ϑ B'‖₊ = 1; exact NNReal.eq (by simpa using hϑ)

theorem variables_mem_adjoinParams (Z : LaterGaussExtension Y) (l : Fin (Z.m + 1)) : allVars Z l ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b := by
  refine Fin.cases ?_ (fun j => ?_) l
  · exact (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b)
      ((le_sup_right : IntermediateField.adjoin k _ ≤ adjoinParams K ![Y.u]) (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩))
  · exact (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b)
      (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)

theorem extensionEmbedding_variables (Z : LaterGaussExtension Y) (l : Fin (Z.m + 1)) : Z.Qb ⟨allVars Z l, variables_mem_adjoinParams Z l⟩ = allVars Z l := by
  refine Fin.cases ?_ (fun j => ?_) l
  · have hu : Y.u ∈ adjoinParams K ![Y.u] :=
      (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinParams K ![Y.u]) (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
    rw [Z.Qb_Q ⟨Y.u, hu⟩ _ rfl, Y.Q_u _ rfl]; rfl
  · exact Z.Qb_b j _ rfl

theorem norm_ballPoints_sub_variables_lt (Z : LaterGaussExtension Y) (j : Fin Z.m) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))))
    (l : Fin (Z.m + 1)) (hIF : Z.R₁.IsGroundMaximalIdealMultiple (allVars Z l)) :
    EventuallyForSpecializations Z j H₀ fun _ _ C' S => ∀ Q ∈ ballPoints Z C' S, ‖Q.2 l - allVars Z l‖ < ‖allVars Z l‖ := by
  have huR : allVars Z l ∈ Z.R₁.R := mem_ring_of_isGroundMaximalIdealMultiple Z.R₁ _ hIF
  obtain ⟨γ, hγ, e, he, we, cc, hcu⟩ := isMonomial_variables Z l
  obtain ⟨gu, Bu, hgu, nBu, tu⟩ := exists_map_mem_localizationAtCenter_of_mem_ring Z H₀ hH₀ _ huR
  obtain ⟨ge, Be, hge, nBe, te⟩ := exists_map_mem_localizationAtCenter_of_mem_ring Z H₀ hH₀ _ he
  classical
  refine ⟨{Bu, Be, ge}, fun c ϑ C' S hG hn Q hQ => ?_⟩
  obtain ⟨hTh, hCR, ⟨hr, hx⟩, -, -, -, -, hS⟩ := hG
  have nB : ∀ h ∈ ({Bu, Be, ge} : Finset _), ‖ϑ h‖ = ‖Z.Qb h‖ := hn
  have inj : Function.Injective Z.Qb := Z.Qb.toRingHom.injective
  have gu_eq : gu = ⟨allVars Z l, variables_mem_adjoinParams Z l⟩ := inj (by rw [hgu, extensionEmbedding_variables])
  have ϑu : ϑ ⟨allVars Z l, variables_mem_adjoinParams Z l⟩ = allVars Z l := hTh.2.2.2 l _ rfl
  have hCRs : ∀ f, f ∈ localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _))) → f ∈ C'.R := by
    intro f hf; rw [← SetLike.mem_coe, hCR]; exact hf
  have uC : allVars Z l ∈ C'.R := by
    have := tu ϑ (by rw [nB Bu (by simp), nBu]); rw [gu_eq, ϑu] at this; exact hCRs _ this
  have eC : ϑ ge ∈ C'.R := hCRs _ (te ϑ (by rw [nB Be (by simp), nBe]))
  have eN : ‖ϑ ge‖ = 1 := by
    rw [nB ge (by simp), hge]; change ‖e‖₊ = 1 at we; have := congrArg (fun x : ℝ≥0 => (x : ℝ)) we; simpa using this
  choose fx hfx using hx
  have hprod : ∀ φ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω, φ (algebraMap k _ γ * ge * ∏ i, fx i ^ cc (Fin.cast hr i)) =
      algebraMap k Ω γ * φ ge * ∏ i, φ (fx i) ^ cc (Fin.cast hr i) := by
    intro φ; rw [map_mul, map_mul, AlgHom.commutes, map_prod]; simp only [map_zpow₀]
  have hrel : ⟨allVars Z l, variables_mem_adjoinParams Z l⟩ = algebraMap k _ γ * ge * ∏ i, fx i ^ cc (Fin.cast hr i) := by
    apply inj
    rw [extensionEmbedding_variables, hprod, hge]
    refine hcu.trans ?_
    congr 1
    rw [← (finCongr hr).prod_comp fun j => Z.R₁.x j ^ cc j]
    exact Finset.prod_congr rfl fun i _ => by rw [(hfx i).1]; rfl
  have umono : C'.IsMonomial (allVars Z l) := by
    refine ⟨γ, hγ, ϑ ge, eC, by change ‖ϑ ge‖₊ = 1; exact NNReal.eq (by simpa using eN), fun i => cc (Fin.cast hr i), ?_⟩
    calc allVars Z l = ϑ ⟨allVars Z l, variables_mem_adjoinParams Z l⟩ := ϑu.symm
      _ = ϑ (algebraMap k _ γ * ge * ∏ i, fx i ^ cc (Fin.cast hr i)) := by rw [hrel]
      _ = algebraMap k Ω γ * ϑ ge * ∏ i, C'.x i ^ cc (Fin.cast hr i) := by
        rw [hprod]; congr 1; exact Finset.prod_congr rfl fun i _ => by rw [(hfx i).2]
  obtain ⟨π, hπ, -, -, hv⟩ := hQ
  have hRS : C'.R ≤ S := fun f hf => by rw [← SetLike.mem_coe, hS]; exact BallNormStability.mem_localHenselization_of_mem _ _ f hf
  let z : S := ⟨allVars Z l, hRS uC⟩
  rw [hv l z rfl]
  have := norm_map_sub_lt_of_isMonomial C' S hRS S.val π (fun f _ h1 => by
      have := hπ.1 f; simp only [Subalgebra.coe_val]; rw [h1]
      change ‖π f - f‖₊ < 1 at this; exact_mod_cast this)
    (fun i f hf => by
      have := hπ.2 i f hf; simp only [Subalgebra.coe_val]; rw [← hf] at this
      change ‖π f - f‖₊ < ‖(f : Ω)‖₊ at this; exact_mod_cast this) z umono
  simpa [z] using this

theorem varsCloseOnSpecializationBalls : VarsCloseOnSpecializationBalls (X := X) (Y := Y) := by
  intro Z j _ D H₀ hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hIF, -, -, -, hH₀⟩ := hc
  classical
  choose H hH using fun l => norm_ballPoints_sub_variables_lt Z j H₀ hH₀ l (hIF l)
  refine ⟨Finset.univ.biUnion H, fun c ϑ C' S hG hn Q hQ l => ?_⟩
  exact hH l c ϑ C' S hG (fun h hh => hn h (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hh⟩)) Q hQ

end PushMapsBall
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
