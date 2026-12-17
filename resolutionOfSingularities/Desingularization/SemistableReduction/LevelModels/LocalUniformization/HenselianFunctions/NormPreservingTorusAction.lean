import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartPointConjugation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IsometryPermutingGaussTuple
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParamsFieldRange
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleStability
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace PointsUnderAutomorphisms
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace NormPreservingTorusAction

theorem essFiniteType_adjoinParams {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) {N : ℕ} (a : Fin N → Ω) :
    Algebra.EssFiniteType k (adjoinParams K a) :=
  essFiniteType_iff.2 (fg_sup (essFiniteType_iff.1 hK) (fg_adjoin_of_finite (Set.finite_range a)))

theorem isGaussTuple_of_mapsTo {M : IntermediateField k Ω} {N : ℕ} {b : Fin N → Ω} {r : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) M.val b r) (φ : M →ₐ[k] Ω) (hφ : ∀ x : M, φ x ∈ M) : IsGaussTuple (normValuation Ω) φ b r := by
  refine ⟨hG.1, fun p d => ?_⟩
  let φ' : M →+* M := (φ : M →+* Ω).codRestrict M hφ
  have h := hG.2 (MvPolynomial.map φ' p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h
  have e : ((M.val : M →+* Ω).comp φ') = (φ : M →+* Ω) := RingHom.ext fun _ => rfl
  rw [e] at h
  exact h

theorem exists_norm_one_mul_of_isNormPreservingTorusAction {K K' : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (hGa : IsGaussTuple (normValuation Ω) K'.val a 1)
    {g : Ω ≃ₐ[k] Ω} {z : Set Ω} (hg : IsNormPreservingTorusAction (K : Set Ω) z a g) {y : Ω} (hy : y ∈ z) :
    ∃ w ∈ adjoinParams K a, ‖w‖ = 1 ∧ g y = y * w := by
  rcases hg.2.2.2 y hy with h | ⟨l, h⟩
  · exact ⟨1, one_mem _, norm_one, by rw [h, mul_one]⟩
  · refine ⟨1 + a l, add_mem (one_mem _) (LiftedCoordinateAction.mem_adjoinParams K a l), ?_, h⟩
    have h1 : normValuation Ω (1 + a l) = 1 := by
      have ha : normValuation Ω (a l) = 1 := by simpa using hGa.1 l
      refine le_antisymm ((Valuation.map_add _ _ _).trans (by rw [map_one, ha, max_self])) ?_
      have := hGa.2 (MvPolynomial.C 1 + MvPolynomial.X l) 0
      simpa [MvPolynomial.coeff_X] using this
    change ‖1 + a l‖₊ = 1 at h1
    rw [← coe_nnnorm, h1, NNReal.coe_one]

end NormPreservingTorusAction

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem exists_normPreserving_eq_on_variables (hB : IsLargeExtension k Ω) (Z : LaterGaussExtension Y) (hGa : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1)
    (g : Ω ≃ₐ[k] Ω) (hg : IsNormPreservingTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g) :
    ∃ g' : Ω ≃ₐ[k] Ω, (∀ z, ‖g' z‖ = ‖z‖) ∧ (∀ f ∈ K, g' f = f) ∧ (∀ i, g' (a i) = a i) ∧
      (∀ i, g' (BallDynamics.allVars Z i) = g (BallDynamics.allVars Z i)) ∧ ∀ i, g' (Y.s' i / Y.u) = Y.s' i / Y.u := by
  have hK : Algebra.EssFiniteType k K := X.C₁.essFiniteType
  have hEL := NormPreservingTorusAction.essFiniteType_adjoinParams hK a
  obtain ⟨w₀, hw₀L, hw₀n, hgu⟩ := NormPreservingTorusAction.exists_norm_one_mul_of_isNormPreservingTorusAction hGa hg (Set.mem_insert Y.u _)
  choose w hwL hwn hgb using fun j => NormPreservingTorusAction.exists_norm_one_mul_of_isNormPreservingTorusAction hGa hg (Set.mem_insert_of_mem Y.u ⟨j, rfl⟩)
  set t : Fin (1 + (X.e + X.e)) → Ω := Fin.append ![Y.u] (Fin.append Y.s' Y.c) with ht
  have hEM := NormPreservingTorusAction.essFiniteType_adjoinParams hEL t
  let w0' : adjoinParams K a := ⟨w₀, hw₀L⟩
  let μ : Fin (1 + (X.e + X.e)) → adjoinParams K a := Fin.append ![w0'] (Fin.append (fun _ => w0') (fun _ => 1))
  have hμ : ∀ i, ‖(μ i : Ω)‖ = 1 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i) i
    · simp [μ, w0', hw₀n, Fin.fin_one_eq_zero i]
    · simp [μ, w0', hw₀n]
    · simp only [μ, Fin.append_right]; simp
  have hr : ∀ i, 0 < (Fin.append ![Y.ru] 1 : Fin (1 + (X.e + X.e)) → ℝ≥0) i := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [Fin.fin_one_eq_zero i, Y.ru_pos]
    · simp
  obtain ⟨ψ₁, h1a, h1b, h1c⟩ := AbsorbingWords.StartingAction.exists_isometric_extension_of_isGaussTuple (le_sup_left : adjoinParams K a ≤ adjoinParams (adjoinParams K a) t)
    (LiftedCoordinateAction.mem_adjoinParams (adjoinParams K a) t) le_rfl hr Y.gauss (φ := (adjoinParams K a).val) (fun x => rfl)
    (AbsorbingWords.AppendedGaussTuple.isGaussTuple_mul_norm_one Y.gauss μ hμ)
  obtain ⟨j₁, hj₁, hj₁ψ⟩ := hB.ext _ (AbsorbingWords.ExtendedAction.trdeg_adjoinParams_lt_countable_cardinal (adjoinParams K a) t hEL) ψ₁ h1c
  have jL : ∀ x ∈ adjoinParams K a, j₁ x = x := fun x hx => by
    have := hj₁ψ (inclusion le_sup_left ⟨x, hx⟩); rw [h1a] at this; exact this
  have jt : ∀ i, j₁ (t i) = t i * μ i := fun i => by
    have := hj₁ψ ⟨t i, LiftedCoordinateAction.mem_adjoinParams _ t i⟩; rw [h1b] at this; exact this
  set M₁ := adjoinParams (adjoinParams K a) t with hM₁
  have hLM : adjoinParams K a ≤ M₁ := le_sup_left
  have hM : ∀ x ∈ M₁, j₁ x ∈ M₁ := by
    have : M₁ ≤ M₁.comap (j₁ : Ω →ₐ[k] Ω) := by
      refine sup_le (fun x hx => ?_) (adjoin_le_iff.2 ?_)
      · show j₁ x ∈ M₁
        rw [jL x hx]; exact hLM hx
      · rintro _ ⟨i, rfl⟩
        show j₁ (t i) ∈ M₁
        rw [jt i]; exact mul_mem (LiftedCoordinateAction.mem_adjoinParams _ t i) (hLM (μ i).2)
    exact fun x hx => this hx
  have hGb : IsGaussTuple (normValuation Ω) M₁.val Z.b Z.r := MonomialElements.isGaussTuple_of_le le_sup_left Z.gauss
  have hGb' := AbsorbingWords.AppendedGaussTuple.isGaussTuple_mul_norm_one hGb (fun j => (⟨w j, hLM (hwL j)⟩ : M₁)) hwn
  have hGb2 := NormPreservingTorusAction.isGaussTuple_of_mapsTo hGb' ((j₁ : Ω →ₐ[k] Ω).comp M₁.val) (fun x => hM x x.2)
  obtain ⟨ψ₂, h2a, h2b, h2c⟩ := AbsorbingWords.StartingAction.exists_isometric_extension_of_isGaussTuple (le_sup_left : M₁ ≤ adjoinParams M₁ Z.b)
    (LiftedCoordinateAction.mem_adjoinParams M₁ Z.b) le_rfl (fun j => (Z.r_mem j).1) hGb
    (φ := (j₁ : Ω →ₐ[k] Ω).comp M₁.val) (fun x => hj₁ x) hGb2
  obtain ⟨g', hg', hg'ψ⟩ := hB.ext _ (AbsorbingWords.ExtendedAction.trdeg_adjoinParams_lt_countable_cardinal M₁ Z.b hEM) ψ₂ h2c
  have gM : ∀ x ∈ M₁, g' x = j₁ x := fun x hx => by
    have := hg'ψ (inclusion le_sup_left ⟨x, hx⟩); rw [h2a] at this; exact this
  have gb : ∀ j, g' (Z.b j) = g (Z.b j) := fun j => by
    have := hg'ψ ⟨Z.b j, LiftedCoordinateAction.mem_adjoinParams _ _ j⟩; rw [h2b] at this; exact this.trans (hgb j).symm
  have gL : ∀ x ∈ adjoinParams K a, g' x = x := fun x hx => by rw [gM x (hLM hx), jL x hx]
  have gt : ∀ i, g' (t i) = t i * μ i := fun i => by rw [gM _ (LiftedCoordinateAction.mem_adjoinParams _ t i), jt i]
  have gu : g' Y.u = Y.u * w₀ := by
    have h := gt (Fin.castAdd (X.e + X.e) 0); simpa [t, μ, w0'] using h
  have gs : ∀ i, g' (Y.s' i) = Y.s' i * w₀ := fun i => by
    have h := gt (Fin.natAdd 1 (Fin.castAdd X.e i)); simpa [t, μ, w0'] using h
  have hw0 : w₀ ≠ 0 := by
    rintro rfl; rw [norm_zero] at hw₀n; exact zero_ne_one hw₀n
  refine ⟨g', hg', fun f hf => gL f ((le_sup_left : K ≤ adjoinParams K a) hf), fun i => gL _ (LiftedCoordinateAction.mem_adjoinParams K a i),
    fun i => ?_, fun i => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [BallDynamics.allVars, Fin.cons_zero]; rw [gu, hgu]
    · simp only [BallDynamics.allVars, Fin.cons_succ]; exact gb j
  · rw [map_div₀, gs i, gu, mul_div_mul_right _ _ hw0]

end
end PointsUnderAutomorphisms
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
