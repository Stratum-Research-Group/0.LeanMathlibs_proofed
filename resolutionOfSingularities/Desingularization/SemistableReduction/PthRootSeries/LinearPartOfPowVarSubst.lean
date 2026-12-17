import Desingularization.SemistableReduction.PthRootSeries.JacobianUpdate
import Desingularization.SemistableReduction.PthRootSeries.SubstPowVarDecomposition
import Desingularization.SemistableReduction.PthRootSeries.PowEqSubstUnderIsometry
import Desingularization.SemistableReduction.PthRootSeries.BinomialSubstExpansion
open MvPowerSeries Matrix IntermediateField

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution

section
variable {k M M' : Type u} [Field k] [Field M] [Field M'] [Algebra k M] [Algebra k M']
  {p : ℕ} [Fact p.Prime] [CharP M' p]

lemma exists_pow_eq_of_sup_adjoin_eq_top {ι : M →ₐ[k] M'} {z : M'} {f : M} (hz : z ^ p = ι f)
    (htop : ι.fieldRange ⊔ IntermediateField.adjoin k {z} = ⊤) (x : M') : ∃ h, x ^ p = ι h := by
  let T : Subfield M' := (ι.fieldRange.toSubfield).comap (frobenius M' p)
  have hT : ∀ y, y ∈ T ↔ y ^ p ∈ ι.fieldRange := fun y => Iff.rfl
  let T' : IntermediateField k M' := T.toIntermediateField (fun c => by
    rw [hT, ← map_pow, ← ι.commutes]; exact ⟨_, rfl⟩)
  have hle : ι.fieldRange ⊔ IntermediateField.adjoin k {z} ≤ T' := by
    refine sup_le ?_ ((adjoin_simple_le_iff).2 ?_)
    · rintro _ ⟨h, rfl⟩
      show (ι h) ^ p ∈ ι.fieldRange
      rw [← map_pow]
      exact ⟨_, rfl⟩
    · show z ^ p ∈ ι.fieldRange
      rw [hz]
      exact ⟨f, rfl⟩
  have hx : x ∈ T' := hle (htop ▸ mem_top)
  obtain ⟨h, hh⟩ := (hT x).1 hx
  exact ⟨h, hh.symm⟩

end

section
variable {P : Type u} [Field P] {n p : ℕ}

lemma linearPartMatrix_substPowVar (hp : 2 ≤ p) (i : Fin n) (j m : Fin n) :
    linearPartMatrix (substPowVar (R := P) p i) j m = if j = i then 0 else if m = j then 1 else 0 := by
  classical
  simp only [linearPartMatrix, of_apply, substPowVar]
  by_cases hj : j = i
  · subst hj
    rw [if_pos rfl, if_pos rfl, X_pow_eq, coeff_monomial, if_neg]
    intro h
    have := congrArg (fun J => J j) h
    simp only [Finsupp.single_eq_same, Finsupp.single_apply] at this
    split_ifs at this <;> omega
  · rw [if_neg hj, if_neg hj, coeff_X]
    by_cases hm : m = j
    · subst hm
      simp
    · rw [if_neg hm, if_neg]
      intro h
      exact hm (Finsupp.single_left_injective one_ne_zero h)

lemma eq_zero_of_linearPartMatrix_mulVec_eq_zero (hp : 2 ≤ p) (i : Fin n) {c0 : Fin n → MvPowerSeries (Fin n) P}
    (hc0 : ∀ m, constantCoeff (c0 m) = 0) (hdet : (linearPartMatrix c0).det ≠ 0) (u : Fin n → P)
    (hu : linearPartMatrix (fun l => subst (substPowVar p i) (c0 l)) *ᵥ u = 0) : ∀ l, l ≠ i → u l = 0 := by
  classical
  have hex0 : ∀ m, constantCoeff (substPowVar (R := P) p i m) = 0 := constantCoeff_substPowVar (by omega)
  have hL : linearPartMatrix (fun l => subst (substPowVar p i) (c0 l)) = linearPartMatrix c0 * linearPartMatrix (substPowVar (R := P) p i) := by
    ext l m
    simp only [linearPartMatrix, Matrix.of_apply, Matrix.mul_apply]
    rw [coeff_single_one_subst hex0]
  rw [hL, ← mulVec_mulVec] at hu
  have hU : IsUnit (linearPartMatrix c0).det := isUnit_iff_ne_zero.2 hdet
  have h2 : linearPartMatrix (substPowVar (R := P) p i) *ᵥ u = 0 := by
    have : (linearPartMatrix c0)⁻¹ *ᵥ (linearPartMatrix c0 *ᵥ (linearPartMatrix (substPowVar (R := P) p i) *ᵥ u)) =
        linearPartMatrix (substPowVar (R := P) p i) *ᵥ u := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]
    rw [← this, hu, mulVec_zero]
  intro l hl
  have := congrFun h2 l
  simp only [mulVec, dotProduct, linearPartMatrix_substPowVar hp, if_neg hl, Pi.zero_apply] at this
  rw [Finset.sum_eq_single l (fun b _ hb => by rw [if_neg hb, zero_mul]) (by simp)] at this
  simpa using this

end

section
variable {k M M' P : Type u} [Field k] [Field M] [Field M'] [Algebra k M] [Algebra k M']
  [NormedField P] [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP M' p] [CharP P p]
  {m : ℕ}

theorem isContractiveFiberMap_map (ι : M →ₐ[k] M') {B : IntermediateField k M} (η : M' →ₐ[k] P)
    (Ψ : M →ₐ[k] MvPowerSeries (Fin m) P) (hΨ : UniversalPolydiscs.IsContractivePolydiscMap B (η.comp ι) Ψ)
    {c : Fin m → MvPowerSeries (Fin m) P} (hc : ∀ l, AlgClosedValuedFields.CoeffsNormLeOne (c l) ∧ constantCoeff (c l) = 0)
    {z : M'} {f : M} (hz : z ^ p = ι f) (htop : ι.fieldRange ⊔ IntermediateField.adjoin k {z} = ⊤)
    (Ψ' : M' →ₐ[k] MvPowerSeries (Fin m) P) (hΨ'ι : ∀ h, Ψ' (ι h) = subst c (Ψ h)) :
    UniversalPolydiscs.IsContractivePolydiscMap (B.map ι) η Ψ' := by
  have hc0 : ∀ l, constantCoeff (c l) = 0 := fun l => (hc l).2
  have hι : ∀ h, constantCoeff (Ψ' (ι h)) = η (ι h) := fun h => by
    rw [hΨ'ι, constantCoeff_subst_of_constantCoeff_eq_zero hc0, hΨ.const]; rfl
  have hconst : ∀ x, constantCoeff (Ψ' x) = η x := by
    have := ringHom_ext_of_pow_eq hz htop ((constantCoeff).comp (Ψ' : M' →+* MvPowerSeries (Fin m) P))
      (η : M' →+* P) (fun h => hι h) (by
        apply frobenius_inj P p
        simp only [frobenius_def, RingHom.comp_apply, RingHom.coe_coe, ← map_pow, hz]
        exact hι f)
    intro x
    exact congrArg (fun F => F x) this
  refine ⟨hconst, fun x I => ?_, fun b hb => ?_⟩
  · obtain ⟨h, hh⟩ := exists_pow_eq_of_sup_adjoin_eq_top hz htop x
    refine norm_coeff_le_of_norm_coeff_pow_le p (norm_nonneg _) (fun J => ?_) I
    rw [← map_pow, hh, hΨ'ι, ← norm_pow, ← map_pow, hh]
    exact norm_coeff_subst_le hc0 (fun l => (hc l).1) (norm_nonneg _) (fun K => hΨ.contr h K) J
  · obtain ⟨b0, hb0, rfl⟩ := (IntermediateField.mem_map B).1 hb
    rw [hΨ'ι, hΨ.cst b0 hb0, MvPowerSeries.subst_C]
    rfl

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution
