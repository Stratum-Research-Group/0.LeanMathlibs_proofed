import Desingularization.LogResolution.PurelyInseparableApproximation.FrobeniusDecompositionIndependence
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

lemma exists_mul_memTateAlgebra_of_mem_closure {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    {K' : Subfield E} {m : ℕ} {w : Fin m → E} (hw : ∀ k, ‖w k‖ ≤ 1) {ι : Type*} [Fintype ι]
    (x : ι → E) (hx : ∀ i, x i ∈ Subfield.closure (tateSubring (K' := K') hw : Set E)) :
    ∃ r, MemTateAlgebra K' w r ∧ r ≠ 0 ∧ ∀ i, MemTateAlgebra K' w (r * x i) := by
  classical
  choose y z hy hz hz0 hxe using fun i => exists_div_of_mem_closure_tateSubring hw (hx i)
  refine ⟨∏ i, z i, memTateAlgebra_prod hw _ _ fun i _ => hz i, Finset.prod_ne_zero_iff.2 fun i _ => hz0 i,
    fun i => ?_⟩
  have key : (∏ i, z i) * x i = y i * ∏ γ ∈ Finset.univ.erase i, z γ := by
    rw [hxe i, ← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i)]
    field_simp [hz0 i]
  rw [key]
  exact memTateAlgebra_mul hw (hy i) (memTateAlgebra_prod hw _ _ fun γ _ => hz γ)

end Desingularization.LogResolution.DeckTransformations.TateSubring

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.TateSubring

theorem tateSpanOfFiniteReduction_of_prime {p : ℕ} [Fact p.Prime] : TateSpanOfFiniteReduction.{u} p := by
  intro E _ _ _ _ K' Kc A j u hO m d s w e b hK hfull hG hKc hA hKA hwA he hb horth hspanKc hminT
    hred y hy
  classical
  have hw : ∀ k, ‖w k‖ ≤ 1 := hG.1
  have hKcl : IsClosed (Kc : Set E) := by rw [hKc]; exact isClosed_closure
  have hKKc : ∀ x ∈ K', x ∈ Kc := fun x hx => by
    rw [← SetLike.mem_coe, hKc]; exact subset_closure ((le_sup_left : K' ≤ adjoinVariables K' w) hx)
  have hwKc : ∀ k, w k ∈ Kc := fun k => by
    rw [← SetLike.mem_coe, hKc]
    exact subset_closure ((le_sup_right : Subfield.closure (Set.range w) ≤ adjoinVariables K' w)
      (Subfield.subset_closure ⟨k, rfl⟩))
  have hTA : ∀ z, Desingularization.LogResolution.DeckTransformations.TateSubring.MemTateAlgebra K' w z → z ∈ A := fun z ⟨_, h⟩ => mem_of_memTateAlgebra A hA (fun x hx => hKA hx) hwA h
  have hTKc : ∀ z, Desingularization.LogResolution.DeckTransformations.TateSubring.MemTateAlgebra K' w z → z ∈ Kc := fun z ⟨_, h⟩ => mem_of_memTateAlgebra Kc.toSubring hKcl hKKc hwKc h
  have hLK : Subfield.closure (tateSubring (K' := K') hw : Set E) ≤ Kc :=
    Subfield.closure_le.2 fun z hz => hTKc z hz
  have hmin : ∀ a ∈ A, ∀ i, ((minpoly Kc a).coeff i : E) ∈ Subfield.closure (tateSubring (K' := K') hw : Set E) :=
    fun a ha i => mem_closure_tateSubring_of_memTateAlgebra hw (hminT a ha i)
  have hint : ∀ a ∈ A, IsIntegral (Subfield.closure (tateSubring (K' := K') hw : Set E)) a :=
    fun a ha => isIntegral_of_minpoly_coeff_mem (isIntegral_of_mem_span_range e hspanKc ha) (hmin a ha)
  have hclear : ∀ l ∈ Subfield.closure (tateSubring (K' := K') hw : Set E), ∃ g,
      g ∈ Subfield.closure (tateSubring (K' := K') hw : Set E) ∧ g ∈ A ∧ g ≠ 0 ∧ g * l ∈ A := by
    intro l hl
    obtain ⟨y', z, hy', hz, hz0, rfl⟩ := exists_div_of_mem_closure_tateSubring hw hl
    exact ⟨z, mem_closure_tateSubring_of_memTateAlgebra hw hz, hTA z hz, hz0, by rw [mul_div_cancel₀ _ hz0]; exact hTA _ hy'⟩
  have hclaim : ∀ {r : ℕ} (f : Fin r → E), (∀ i, f i ∈ A) →
      LinearIndepOverSubfield (Subfield.closure (tateSubring (K' := K') hw : Set E)) f → LinearIndepOverSubfield Kc f :=
    fun f hf hL => linearIndepOverSubfield_of_frobenius_decomposition (basisVarMonomial u w) hLK (exists_basisVarMonomial_decomposition_of_mem_closure hO hw) (eq_zero_of_sum_basisVarMonomial_mul_pow_eq_zero hO hG hKc) hmin hint hclear f hf hL
  have heK : LinearIndepOverSubfield Kc e := fun c hc hs i => by
    have := horth c hc i
    rw [hs, norm_zero] at this
    exact norm_le_zero_iff.1 this
  have hco := fun z (hz : z ∈ A) => exists_coeffs_mem_subfield_of_mem_span hLK hclaim e (fun i => (he i).1) heK hspanKc hz
  choose lb hlb hlbe using fun k => hco (b k) (hb k).1
  obtain ⟨ly, hly, hlye⟩ := hco y hy
  obtain ⟨r1, hr1T, hr10, hr1x⟩ := exists_mul_memTateAlgebra_of_mem_closure hw (fun q : Fin s × Fin d => lb q.1 q.2)
    (fun q => hlb q.1 q.2)
  obtain ⟨r2, hr2T, hr20, hr2x⟩ := exists_mul_memTateAlgebra_of_mem_closure hw ly hly
  have hr0 : r1 * r2 ≠ 0 := mul_ne_zero hr10 hr20
  obtain ⟨l, hlK, hl⟩ := hfull ‖r1 * r2‖⁻¹ (inv_nonneg.2 (norm_nonneg _))
  have hr1 : ‖l * (r1 * r2)‖ = 1 := by
    rw [norm_mul, hl, inv_mul_cancel₀ (norm_ne_zero_iff.2 hr0)]
  refine exists_memTateAlgebra_repr_of_norm_one_mul tateSubmoduleNormedGenerators hK hfull hG hTKc hTA hKA (fun i => (he i).2) horth
    (fun i => (hb i).1) hred hy hr1 (fun k => ?_) ?_
  · refine ⟨fun i => l * r2 * (r1 * lb k i), fun i => memTateAlgebra_mul hw (memTateAlgebra_mul hw (memTateAlgebra_of_mem hlK)
      hr2T) (hr1x (k, i)), ?_⟩
    rw [hlbe k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · refine ⟨fun i => l * r1 * (r2 * ly i), fun i => memTateAlgebra_mul hw (memTateAlgebra_mul hw (memTateAlgebra_of_mem hlK)
      hr1T) (hr2x i), ?_⟩
    rw [hlye, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end Desingularization.LogResolution.DeckTransformations
