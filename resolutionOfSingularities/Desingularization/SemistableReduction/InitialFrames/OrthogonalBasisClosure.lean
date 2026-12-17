import Desingularization.SemistableReduction.OrthonormalFrames.TateAlgebraMembership
import Desingularization.SemistableReduction.OrthonormalFrames.TateClosure
import Desingularization.SemistableReduction.InitialFrames.FieldClosureDenominators
import Desingularization.SemistableReduction.InitialFrames.ClosureSumExpansion
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem exists_orthogonal_basis_closure_of_stabilityOverMaximal {p : ℕ} [Fact p.Prime] (hStabilityOverMaximal : StabilityOverMaximal.{u} p) {E : Type u} [NormedField E]
    [IsUltrametricDist E] [CompleteSpace E] [IsAlgClosed E] [CharP E p]
    (K' : Subfield E) {j m : ℕ} (u : Fin j → K') (w : Fin m → E) (hsph : Desingularization.AbsorbingWords.SphericallyComplete K')
    (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r ∧ ∀ e : ℕ, ∃ y ∈ K', y ^ p ^ e = x)
    (hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hG : IsGaussVariables K' w)
    (S : Subring E) (hK'S : ∀ c ∈ K', c ∈ S) (hwS : ∀ i, w i ∈ S)
    {D : ℕ} (θ : Fin D → E)
    (hθ : ∀ z ∈ Subfield.closure (S : Set E), z ∈ Submodule.span (adjoinSubfield K' w) (Set.range θ))
    (Kc : Subfield E) (hKc : (Kc : Set E) = closure (adjoinSubfield K' w : Set E)) :
    ∃ (d : ℕ) (e : Fin d → E), (∀ i, e i ∈ S ∧ ‖e i‖ ≤ 1) ∧
      (∀ c : Fin d → E, (∀ i, c i ∈ Kc) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * e i'‖) ∧
      ∀ y ∈ closure (S : Set E), y ∈ Submodule.span Kc (Set.range e) := by
  have hMemClosure : ∀ x ∈ S, x ∈ Subfield.closure (S : Set E) :=
    fun x hx => Subfield.subset_closure hx
  have hRF := adjoinSubfield_le_fieldClosure K' w S hK'S hwS
  have hK'R : K' ≤ adjoinSubfield K' w := by unfold adjoinSubfield; exact le_sup_left
  obtain ⟨d, e₀, he₀, ho₀, happ₀⟩ :=
    hStabilityOverMaximal E K' (Subfield.closure (S : Set E)) j m u w hsph hval hopb hG hRF ⟨D, θ, hθ⟩
  have hden : ∀ i, ∃ t, t ∈ adjoinSubfield K' w ∧ ‖t‖ = 1 ∧ t * e₀ i ∈ S := by
    intro i
    obtain ⟨q, hqR, hq0, hq⟩ := exists_adjoinSubfield_mul_mem_of_mem_fieldClosure K' w S hK'S hwS θ hθ (he₀ i).1
    obtain ⟨lam, hlamK, hlam, -⟩ := hval ‖q‖⁻¹ (inv_nonneg.mpr (norm_nonneg _))
    refine ⟨lam * q, (adjoinSubfield K' w).mul_mem (hK'R hlamK) hqR, ?_, ?_⟩
    · rw [norm_mul, hlam, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq0)]
    · rw [mul_assoc]; exact S.mul_mem (hK'S _ hlamK) hq
  choose t htR ht1 htS using hden
  have ht0 : ∀ i, t i ≠ 0 := fun i h => by simpa [h] using ht1 i
  have ho : ∀ c : Fin d → E, (∀ i, c i ∈ adjoinSubfield K' w) →
      ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * (t i' * e₀ i')‖ := by
    intro c hc i
    have h := ho₀ (fun i => c i * t i) (fun i => (adjoinSubfield K' w).mul_mem (hc i) (htR i)) i
    simp only [norm_mul, ht1, mul_one] at h
    simpa only [mul_assoc] using h
  have happ : ∀ z ∈ (S : Set E), ∀ ε : ℝ, 0 < ε → ∃ c : Fin d → E, (∀ i, c i ∈ adjoinSubfield K' w) ∧
      ‖z - ∑ i, c i * (t i * e₀ i)‖ < ε := by
    intro z hz ε hε
    obtain ⟨c, hcR, hc⟩ := happ₀ z (hMemClosure z hz) ε hε
    refine ⟨fun i => c i * (t i)⁻¹,
      fun i => (adjoinSubfield K' w).mul_mem (hcR i) ((adjoinSubfield K' w).inv_mem (htR i)), ?_⟩
    have : ∀ i, c i * (t i)⁻¹ * (t i * e₀ i) = c i * e₀ i := fun i => by field_simp [ht0 i]
    simpa only [this] using hc
  refine ⟨d, fun i => t i * e₀ i, fun i => ⟨htS i, ?_⟩, norm_coeff_le_norm_sum_of_mem_closure _ Kc hKc _ ho, ?_⟩
  · rw [norm_mul, ht1, one_mul]; exact (he₀ i).2
  · intro y hy
    obtain ⟨l, hl, rfl⟩ := exists_eq_sum_of_mem_closure_of_approx _ Kc hKc _ ho _ happ hy
    refine Submodule.sum_mem _ fun i _ => ?_
    have : l i * (t i * e₀ i) = (⟨l i, hl i⟩ : Kc) • (t i * e₀ i) := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
