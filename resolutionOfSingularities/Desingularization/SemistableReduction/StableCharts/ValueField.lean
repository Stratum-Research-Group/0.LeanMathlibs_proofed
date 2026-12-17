import Desingularization.SemistableReduction.StableCharts.CoefficientNormBounds
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions.GenericShiftDynamics.ValueRingClosure
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isGaussTuple_of_norm_coeff_le {L : IntermediateField k Ω} (σ : L →ₐ[k] Ω) {e : ℕ} (x : Fin e → Ω) (R0 : Subring Ω)
    (h : ∀ q : MvPolynomial (Fin e) Ω, (∀ d, q.coeff d ∈ R0) → ∀ d, ‖q.coeff d‖ ≤ ‖eval x q‖)
    (hle : ∀ i, ‖x i‖ ≤ 1) (hσ : ∀ f : L, σ f ∈ Subfield.closure (R0 : Set Ω)) :
    IsGaussTuple (normValuation Ω) σ x 1 := by
  refine ⟨fun i => ?_, fun p d => ?_⟩
  · rw [normValuation_apply]; ext; simp [norm_eq_one_of_norm_coeff_le R0 x h hle i]
  · simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, normValuation_apply]
    rw [eval₂_eq_eval_map]
    have := norm_coeff_le_norm_eval_of_mem_closure R0 x h (map (σ : L →+* Ω) p) (fun d => by rw [coeff_map]; exact hσ _) d
    rw [coeff_map] at this
    exact_mod_cast this

theorem apply_mem_of_le_map_comap {M : IntermediateField k Ω} (ψ : M →ₐ[k] Ω) (E : IntermediateField k Ω)
    (hM : M ≤ (E.comap ψ).map M.val) (f : M) : ψ f ∈ E := by
  obtain ⟨y, hy, hyf⟩ := hM f.2
  have : y = f := Subtype.ext hyf
  subst this; exact hy

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

abbrev valueRing (Z : LaterGaussExtension Y) (P : Point Z) : Subring Ω := (eval₂Hom (P.1 : productChartRing X.C₁ a →+* Ω) P.2).range

theorem point_fst_mem_closure_valueRing (Z : LaterGaussExtension Y) (P : Point Z) (f : productChartRing X.C₁ a) : P.1 f ∈ Subfield.closure (valueRing Z P : Set Ω) :=
  Subfield.subset_closure ⟨C f, by simp⟩

theorem point_snd_mem_closure_valueRing (Z : LaterGaussExtension Y) (P : Point Z) (i : Fin (Z.m + 1)) : P.2 i ∈ Subfield.closure (valueRing Z P : Set Ω) :=
  Subfield.subset_closure ⟨MvPolynomial.X i, by simp⟩

def valueField (Z : LaterGaussExtension Y) (P : Point Z) : IntermediateField k Ω :=
  (Subfield.closure (valueRing Z P : Set Ω)).toIntermediateField fun r => by
    have := point_fst_mem_closure_valueRing Z P (algebraMap k (productChartRing X.C₁ a) r)
    rwa [AlgHom.commutes] at this

theorem norm_coeff_le_norm_eval_of_isGenericParameter (Z : LaterGaussExtension Y) (P : Point Z) (s : Fin X.e → Ω) (hgen : IsGenericParameter Z P s) :
    ∀ q : MvPolynomial (Fin X.e) Ω, (∀ d, q.coeff d ∈ valueRing Z P) → ∀ d,
      ‖q.coeff d‖ ≤ ‖eval (fun i => s i * P.2 0) q‖ :=
  norm_coeff_le_norm_eval_of_mem_range _ _ fun q d => hgen.2.2 q d

theorem mem_firstChart_of_mem_affineModel (Z : LaterGaussExtension Y) {g : Ω} (hg : g ∈ Z.A₁) : g ∈ X.C₁.R := by
  show g ∈ (X.C₁.R : Set Ω); rw [Z.hA₁.2]
  exact ⟨g, hg, 1, one_mem _, by simp, by simp⟩

theorem le_of_forall_affineModel_mem (Z : LaterGaussExtension Y) {T : IntermediateField k Ω} (hA : ∀ g ∈ Z.A₁, g ∈ T) : K ≤ T := by
  intro z hz
  obtain ⟨g, hg, h, hh, rfl⟩ := (Z.hA₁.1.2.2 z).1 hz
  exact div_mem (hA g hg) (hA h hh)

end
end TowerExtensions.GenericShiftDynamics.ValueRingClosure
end Desingularization.SemistableReduction.FormalFlows
