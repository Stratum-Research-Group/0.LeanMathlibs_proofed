import Desingularization.SemistableReduction.OrthonormalFrames.FrobeniusBasisExpansion
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation Desingularization.SemistableReduction.AffinoidFrames

open Polynomial

section
variable {E : Type u} [Field E] {p : ℕ} [hp : Fact p.Prime] [CharP E p] {L0 Kc : Subfield E}
  {A : Subring E} {ι : Type*} [Fintype ι] (M : ι → E)

theorem linearIndependentOverSubfield_of_adjoin_separable_pow (hLK : L0 ≤ Kc)
    (hspan : ∀ l ∈ L0, ∃ c : ι → E, (∀ α, c α ∈ L0) ∧ l = ∑ α, M α * c α ^ p)
    (hind : ∀ κ : ι → E, (∀ α, κ α ∈ Kc) → ∑ α, M α * κ α ^ p = 0 → ∀ α, κ α = 0)
    (hmin : ∀ a ∈ A, ∀ i, ((minpoly Kc a).coeff i : E) ∈ L0)
    (hint : ∀ a ∈ A, IsIntegral L0 a)
    (hclear : ∀ l ∈ L0, ∃ g, g ∈ L0 ∧ g ∈ A ∧ g ≠ 0 ∧ g * l ∈ A) (N : ℕ) :
    ∀ {n : ℕ} (z : Fin n → E), (∀ i, z i ∈ A) → (∀ i, IsSeparable L0 (z i ^ p ^ N)) →
      ∀ {r : ℕ} (f : Fin r → E), (∀ i, f i ∈ IntermediateField.adjoin L0 (Set.range z)) →
        LinearIndependentOverSubfield L0 f → LinearIndependentOverSubfield Kc f := by
  classical
  induction N with
  | zero =>
    intro n z hz hsep r f hf hfL
    have hzi : ∀ i, IsIntegral L0 (z i) := fun i => hint _ (hz i)
    set F := IntermediateField.adjoin L0 (Set.range z)
    have : FiniteDimensional L0 F :=
      IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hzi i)
    have : Algebra.IsSeparable L0 F :=
      (IntermediateField.isSeparable_adjoin_iff_isSeparable L0 E).2
        (by rintro _ ⟨i, rfl⟩; simpa using hsep i)
    let pb := Field.powerBasisOfFiniteOfSeparable L0 F
    set α : E := (pb.gen : E) with hα
    have hαF : α ∈ F := pb.gen.2
    obtain ⟨g, hgL, hgA, hg0, hgα⟩ := exists_mul_mem_of_mem_adjoin hint hclear z hz hαF
    have hαli : LinearIndependentOverSubfield L0 (fun j : Fin pb.dim => α ^ (j : ℕ)) := by
      have := linearIndependentOverSubfield_basis F pb.basis
      simpa [pb.coe_basis, hα] using this
    have haali : LinearIndependentOverSubfield L0 (fun j : Fin pb.dim => (g * α) ^ (j : ℕ)) := by
      intro c hc hs j
      have := hαli (fun j => c j * g ^ (j : ℕ))
        (fun j => L0.mul_mem (hc j) (L0.pow_mem hgL _)) (by
          rw [← hs]; exact Finset.sum_congr rfl fun j _ => by simp only [mul_pow]; ring) j
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hg0)
    have haaKc := linearIndependentOverSubfield_pow_of_minpoly_coeff_mem (g * α) (hmin _ hgα) pb.dim haali
    choose l hlL hl using fun i => exists_eq_sum_basis_of_mem F pb.basis (hf i)
    refine linearIndependentOverSubfield_of_coeffs_mem hLK _ haaKc f (fun i j => l i j * g⁻¹ ^ (j : ℕ))
      (fun i j => L0.mul_mem (hlL i j) (L0.pow_mem (L0.inv_mem hgL) _)) (fun i => ?_) hfL
    rw [hl i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pb.coe_basis]
    simp only [IntermediateField.coe_pow]
    rw [mul_pow, ← hα]
    have hgj : g⁻¹ ^ (j : ℕ) * g ^ (j : ℕ) = 1 := by rw [← mul_pow, inv_mul_cancel₀ hg0, one_pow]
    linear_combination (-(l i j * α ^ (j : ℕ))) * hgj
  | succ N ih =>
    intro n z hz hsep r f hf hfL
    have hzi : ∀ i, IsIntegral L0 (z i) := fun i => hint _ (hz i)
    set z' : Fin n → E := fun i => z i ^ p with hz'def
    have hz' : ∀ i, z' i ∈ A := fun i => A.pow_mem (hz i) p
    have hsep' : ∀ i, IsSeparable L0 (z' i ^ p ^ N) := fun i => by
      have : z' i ^ p ^ N = z i ^ p ^ (N + 1) := by
        simp only [z']; rw [← pow_mul, pow_succ']
      rw [this]; exact hsep i
    set F' := IntermediateField.adjoin L0 (Set.range z')
    have : FiniteDimensional L0 F' :=
      IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (hzi i).pow p)
    let bF := Module.finBasis L0 F'
    set φ : Fin (Module.finrank L0 F') → E := fun β => (bF β : E)
    have hφL : LinearIndependentOverSubfield L0 φ := linearIndependentOverSubfield_basis F' bF
    have hφK : LinearIndependentOverSubfield Kc φ := ih z' hz' hsep' φ (fun β => (bF β).2) hφL
    have hfp : ∀ i, f i ^ p ∈ F' := fun i => pow_char_mem_adjoin_pow z hzi (hf i)
    choose l hlL hl using fun i => exists_eq_sum_basis_of_mem F' bF (hfp i)
    choose c hcL hc using fun i β => hspan (l i β) (hlL i β)
    intro k hk hrel
    by_contra hne
    push Not at hne
    have h1 : ∀ β, ∑ i, k i ^ p * l i β = 0 := by
      refine hφK (fun β => ∑ i, k i ^ p * l i β)
        (fun β => Kc.sum_mem fun i _ => Kc.mul_mem (Kc.pow_mem (hk i) _) (hLK (hlL i β))) ?_
      rw [← sum_mul_pow_char_eq_sum_basis f φ l hl k, hrel, zero_pow hp.out.ne_zero]
    have h2 : ∀ β α, ∑ i, k i * c i β α = 0 := by
      intro β
      refine hind (fun α => ∑ i, k i * c i β α)
        (fun α => Kc.sum_mem fun i _ => Kc.mul_mem (hk i) (hLK (hcL i β α))) ?_
      rw [sum_mul_sum_pow_char_eq M l c hc k β, h1 β]
    obtain ⟨a, haL, ⟨i0, hi0⟩, ha⟩ := exists_nontrivial_relation_in_subfield hLK (fun i (q : Fin (Module.finrank L0 F') × ι) =>
      c i q.1 q.2) (fun i q => hcL i q.1 q.2) k hk hne (fun q => h2 q.1 q.2)
    have h3 : ∀ β, ∑ i, a i ^ p * l i β = 0 := by
      intro β
      rw [← sum_mul_sum_pow_char_eq M l c hc a β]
      simp [fun α => ha (β, α), zero_pow hp.out.ne_zero]
    have h4 : (∑ i, a i * f i) ^ p = 0 := by
      rw [sum_mul_pow_char_eq_sum_basis f φ l hl a]; simp [h3]
    have h5 : ∑ i, a i * f i = 0 := (pow_eq_zero_iff hp.out.ne_zero).1 h4
    exact hi0 (hfL a haL h5 i0)

end

end Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
