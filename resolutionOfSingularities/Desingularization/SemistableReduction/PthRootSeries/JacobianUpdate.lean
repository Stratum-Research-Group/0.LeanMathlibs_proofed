import Desingularization.SemistableReduction.PthRootSeries.PurelyInseparableExtensionHoms
open MvPowerSeries Matrix

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution

section
variable {L P : Type u} [Field L] [Field P] {n : ℕ}

lemma coeff_single_one_mul (F G : MvPowerSeries (Fin n) P) (l : Fin n) :
    coeff (Finsupp.single l 1) (F * G) =
      constantCoeff F * coeff (Finsupp.single l 1) G + constantCoeff G * coeff (Finsupp.single l 1) F := by
  have h : ∀ H : MvPowerSeries (Fin n) P,
      coeff (Finsupp.single l 1) H = constantCoeff (MvPowerSeries.pderiv (R := P) l H) := by
    intro H; rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]; simp
  rw [h, h, h, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]

lemma isDerivationOn_coeff_single_one (Φ : L →+* MvPowerSeries (Fin n) P) (l : Fin n) :
    IsDerivationOn ((constantCoeff).comp Φ) ⊤ (fun h => coeff (Finsupp.single l 1) (Φ h)) := by
  constructor
  · intro x _ y _; simp only [map_add]
  · intro x _ y _; simp only [map_mul, RingHom.comp_apply]; rw [coeff_single_one_mul]

lemma constantCoeff_subst_of_constantCoeff_eq_zero {c : Fin n → MvPowerSeries (Fin n) P} (hc : ∀ l, constantCoeff (c l) = 0)
    (f : MvPowerSeries (Fin n) P) : constantCoeff (subst c f) = constantCoeff f := by
  have h : subst c (f - C (constantCoeff f)) + C (constantCoeff f) = subst c f := by
    rw [← substAlgHom_apply (hasSubst_of_constantCoeff_eq_zero hc), map_sub, substAlgHom_apply, substAlgHom_apply, subst_C, sub_add_cancel]
  rw [← h, map_add, constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_eq_zero hc) hc (by simp), constantCoeff_C, zero_add]

lemma det_updateRow_sum_mul (A : Matrix (Fin n) (Fin n) P) (a : Fin n) (lamv : Fin n → P) :
    (A.updateRow a (fun l => ∑ b, lamv b * A b l)).det = lamv a * A.det := by
  have : (fun l => ∑ b, lamv b * A b l) = ∑ b, lamv b • A b := by
    ext l; simp [Finset.sum_apply]
  rw [this, det_updateRow_sum, smul_eq_mul]

end

section
variable {k M M' P : Type u} [Field k] [Field M] [Field M'] [Algebra k M] [Algebra k M'] [Field P]
  {p : ℕ} [Fact p.Prime] [CharP P p]

theorem det_linearPartMatrix_update_ne_zero (ι : M →ₐ[k] M') {B : IntermediateField k M} {m : ℕ} {y : Fin m → M}
    (hsep : UniversalPolydiscs.IsSeparatingTranscendenceBasisOver B y) (Ψ : M →+* MvPowerSeries (Fin m) P)
    (hΨB : ∀ b ∈ B, Ψ b = C (constantCoeff (Ψ b)))
    (hA : (derivMatrix y (fun l h => coeff (Finsupp.single l 1) (Ψ h))).det ≠ 0)
    {f : M} {a : Fin m} (hla : gradientCoords y (fun l h => coeff (Finsupp.single l 1) (Ψ h)) f a ≠ 0)
    {z : M'} (hz : z ^ p = ι f)
    {c : Fin m → MvPowerSeries (Fin m) P} (hc0 : ∀ l, constantCoeff (c l) = 0) {i : Fin m}
    (hker : ∀ u : Fin m → P, linearPartMatrix c *ᵥ u = 0 → ∀ l, l ≠ i → u l = 0)
    (Ψ' : M' →+* MvPowerSeries (Fin m) P) (hΨ'ι : ∀ h, Ψ' (ι h) = subst c (Ψ h))
    (hzi : coeff (Finsupp.single i 1) (Ψ' z) ≠ 0) :
    (linearPartMatrix fun b => Ψ' (Function.update (fun b => ι (y b)) a z b)).det ≠ 0 := by
  classical
  set δ : Fin m → M → P := fun l h => coeff (Finsupp.single l 1) (Ψ h) with hδdef
  set y' := Function.update (fun b => ι (y b)) a z with hy'
  intro hdet
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set d : M' → P := fun x => ∑ l, u l * coeff (Finsupp.single l 1) (Ψ' x) with hd
  have hdy : ∀ b, d (y' b) = 0 := by
    intro b; have := congrFun hu b
    simp only [mulVec, dotProduct, linearPartMatrix, of_apply, Pi.zero_apply] at this
    rw [hd]; simp only; rw [← this]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hdD : IsDerivationOn ((constantCoeff).comp Ψ') ⊤ d := by
    constructor
    · intro x _ y _; simp only [hd, map_add, mul_add, Finset.sum_add_distrib]
    · intro x _ y _
      simp only [hd, map_mul, coeff_single_one_mul, RingHom.comp_apply, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring
  set e : M → P := fun h => d (ι h) with he
  have hφ : ∀ h, constantCoeff (Ψ' (ι h)) = constantCoeff (Ψ h) := fun h => by
    rw [hΨ'ι, constantCoeff_subst_of_constantCoeff_eq_zero hc0]
  have heD : IsDerivationOn ((constantCoeff).comp Ψ) ⊤ e := by
    constructor
    · intro x _ y _; simp only [he, map_add]; exact hdD.add _ trivial _ trivial
    · intro x _ y _; simp only [he, map_mul, RingHom.comp_apply]
      rw [hdD.mul _ trivial _ trivial]; simp only [RingHom.comp_apply, hφ]
  have hC0 : ∀ (l : Fin m) (x : P), coeff (Finsupp.single l 1) (C x : MvPowerSeries (Fin m) P) = 0 := by
    intro l x; rw [coeff_C, if_neg]; intro h; have := congrArg (fun J => J l) h; simp at this
  have heB : ∀ b ∈ B, e b = 0 := by
    intro b hb; simp only [he, hd]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hΨ'ι, hΨB b hb, subst_C, hC0, mul_zero]
  have hδ : ∀ l, IsDerivationOn ((constantCoeff).comp Ψ) ⊤ (δ l) := fun l => isDerivationOn_coeff_single_one Ψ l
  have hδB : ∀ l, ∀ b ∈ B, δ l b = 0 := fun l b hb => by simp only [hδdef]; rw [hΨB b hb, hC0]
  have hch := derivationOn_eq_sum_gradientCoords_mul hsep hδ hδB hA (N := ⊤) (fun _ _ => trivial) (fun _ => trivial) heD heB
    (Subfield.mem_top f)
  have hef : e f = 0 := by
    simp only [he]; rw [← hz, hdD.map_pow trivial p, CharP.cast_eq_zero, zero_mul, zero_mul]
  have hey : ∀ b, b ≠ a → e (y b) = 0 := by
    intro b hb; simp only [he]
    have : y' b = ι (y b) := Function.update_of_ne hb _ _
    rw [← this]; exact hdy b
  rw [hef, Finset.sum_eq_single a (fun b _ hb => by rw [hey b hb, mul_zero]) (by simp)] at hch
  have hya : e (y a) = 0 := (mul_eq_zero.1 hch.symm).resolve_left hla
  have hey' : ∀ s, e (y s) = 0 := fun s => by
    by_cases hs : s = a
    · rw [hs]; exact hya
    · exact hey s hs
  have he0 := derivation_eq_zero_of_isSeparatingTranscendenceBasisOver hsep (N := ⊤) (fun _ _ => trivial) (fun _ => trivial) heD heB hey'
  set v := linearPartMatrix c *ᵥ u with hv
  have hform : ∀ h, e h = ∑ j, δ j h * v j := by
    intro h
    simp only [he, hd, hΨ'ι, coeff_single_one_subst hc0, hv, mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by simp only [linearPartMatrix, of_apply]; ring
  have hAv : derivMatrix y δ *ᵥ v = 0 := by
    ext b
    have := he0 (y b) trivial
    rw [hform] at this
    simp only [mulVec, dotProduct, derivMatrix, of_apply, Pi.zero_apply]; rw [← this]
  have hv0 : v = 0 := by
    have hU : IsUnit (derivMatrix y δ).det := isUnit_iff_ne_zero.2 hA
    have : (derivMatrix y δ)⁻¹ *ᵥ (derivMatrix y δ *ᵥ v) = v := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]
    rw [← this, hAv, mulVec_zero]
  have hul : ∀ l, l ≠ i → u l = 0 := hker u hv0
  have hdz : d z = u i * coeff (Finsupp.single i 1) (Ψ' z) := by
    simp only [hd]; rw [Finset.sum_eq_single i (fun l _ hl => by rw [hul l hl, zero_mul]) (by simp)]
  have hui : u i = 0 := by
    have h1 : d z = 0 := by
      have : y' a = z := Function.update_self _ _ _
      rw [← this]; exact hdy a
    rw [hdz] at h1; exact (mul_eq_zero.1 h1).resolve_right hzi
  apply hu0
  ext l; by_cases hl : l = i
  · rw [hl, hui]; rfl
  · exact hul l hl

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution
