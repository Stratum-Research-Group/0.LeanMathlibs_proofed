import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.IntegralCompletion
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

lemma exists_common_denominator {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    {K' : Subfield E} {m : ℕ} {w : Fin m → E} (hw : ∀ k, ‖w k‖ ≤ 1) {ι : Type*} [Fintype ι]
    (x : ι → E) (hx : ∀ i, x i ∈ Subfield.closure (termSubtype (K' := K') hw : Set E)) :
    ∃ r, term K' w r ∧ r ≠ 0 ∧ ∀ i, term K' w (r * x i) := by
  classical
  choose y z hy hz hz0 hxe using fun i => mem_lattice hw (hx i)
  refine ⟨∏ i, z i, truncation_prod hw _ _ fun i _ => hz i, Finset.prod_ne_zero_iff.2 fun i _ => hz0 i,
    fun i => ?_⟩
  have key : (∏ i, z i) * x i = y i * ∏ γ ∈ Finset.univ.erase i, z γ := by
    rw [hxe i, ← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i)]
    field_simp [hz0 i]
  rw [key]
  exact truncation_mul hw (hy i) (truncation_prod hw _ _ fun γ _ => hz γ)

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice

theorem affineReduction {p : ℕ} [Fact p.Prime] : AffineReduction.{u} p := by
  intro E _ _ _ _ K' Kc A j u hO m d s w e b hK hfull hG hKc hA hKA hwA he hb horth hspanKc hminT
    hred y hy
  classical
  have hw : ∀ k, ‖w k‖ ≤ 1 := hG.1
  have hKcl : IsClosed (Kc : Set E) := by rw [hKc]; exact isClosed_closure
  have hKKc : ∀ x ∈ K', x ∈ Kc := fun x hx => by
    rw [← SetLike.mem_coe, hKc]; exact subset_closure ((le_sup_left : K' ≤ Rationality K' w) hx)
  have hwKc : ∀ k, w k ∈ Kc := fun k => by
    rw [← SetLike.mem_coe, hKc]
    exact subset_closure ((le_sup_right : Subfield.closure (Set.range w) ≤ Rationality K' w)
      (Subfield.subset_closure ⟨k, rfl⟩))
  have hTA : ∀ z, term K' w z → z ∈ A := fun z ⟨_, h⟩ => tateNorm_mem A hA (fun x hx => hKA hx) hwA h
  have hTKc : ∀ z, term K' w z → z ∈ Kc := fun z ⟨_, h⟩ => tateNorm_mem Kc.toSubring hKcl hKKc hwKc h
  have hLK : Subfield.closure (termSubtype (K' := K') hw : Set E) ≤ Kc :=
    Subfield.closure_le.2 fun z hz => hTKc z hz
  have hmin : ∀ a ∈ A, ∀ i, ((minpoly Kc a).coeff i : E) ∈ Subfield.closure (termSubtype (K' := K') hw : Set E) :=
    fun a ha i => truncation_mem_lattice hw (hminT a ha i)
  have hint : ∀ a ∈ A, IsIntegral (Subfield.closure (termSubtype (K' := K') hw : Set E)) a :=
    fun a ha => isIntegral_lattice (isIntegral_completion e hspanKc ha) (hmin a ha)
  have hclear : ∀ l ∈ Subfield.closure (termSubtype (K' := K') hw : Set E), ∃ g,
      g ∈ Subfield.closure (termSubtype (K' := K') hw : Set E) ∧ g ∈ A ∧ g ≠ 0 ∧ g * l ∈ A := by
    intro l hl
    obtain ⟨y', z, hy', hz, hz0, rfl⟩ := mem_lattice hw hl
    exact ⟨z, truncation_mem_lattice hw hz, hTA z hz, hz0, by rw [mul_div_cancel₀ _ hz0]; exact hTA _ hy'⟩
  have hclaim : ∀ {r : ℕ} (f : Fin r → E), (∀ i, f i ∈ A) →
      independentFamily (Subfield.closure (termSubtype (K' := K') hw : Set E)) f → independentFamily Kc f :=
    fun f hf hL => linearDisjoint (mapOfFun u w) hLK (span_lattice hO hw) (linearIndependent_completion hO hG hKc) hmin hint hclear f hf hL
  have heK : independentFamily Kc e := fun c hc hs i => by
    have h1 := horth c hc i
    rw [hs, norm_zero] at h1
    exact norm_le_zero_iff.1 h1
  have hco := fun z (hz : z ∈ A) => exists_coordinates hLK hclaim e (fun i => (he i).1) heK hspanKc hz
  choose lb hlb hlbe using fun k => hco (b k) (hb k).1
  obtain ⟨ly, hly, hlye⟩ := hco y hy
  obtain ⟨r1, hr1T, hr10, hr1x⟩ := exists_common_denominator hw (fun q : Fin s × Fin d => lb q.1 q.2)
    (fun q => hlb q.1 q.2)
  obtain ⟨r2, hr2T, hr20, hr2x⟩ := exists_common_denominator hw ly hly
  have hr0 : r1 * r2 ≠ 0 := mul_ne_zero hr10 hr20
  obtain ⟨l, hlK, hl⟩ := hfull ‖r1 * r2‖⁻¹ (inv_nonneg.2 (norm_nonneg _))
  have hr1 : ‖l * (r1 * r2)‖ = 1 := by
    rw [norm_mul, hl, inv_mul_cancel₀ (norm_ne_zero_iff.2 hr0)]
  refine isUnit_affine tateAlgebra_spec hK hfull hG hTKc hTA hKA (fun i => (he i).2) horth
    (fun i => (hb i).1) hred hy hr1 (fun k => ?_) ?_
  · refine ⟨fun i => l * r2 * (r1 * lb k i), fun i => truncation_mul hw (truncation_mul hw (truncation_C hlK)
      hr2T) (hr1x (k, i)), ?_⟩
    rw [hlbe k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · refine ⟨fun i => l * r1 * (r2 * ly i), fun i => truncation_mul hw (truncation_mul hw (truncation_C hlK)
      hr1T) (hr2x i), ?_⟩
    rw [hlye, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
