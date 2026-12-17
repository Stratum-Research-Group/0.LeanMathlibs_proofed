import Desingularization.SemistableReduction.StableCharts.ExtensionData
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {𝒜 : Atlas k K v} {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  {ℓ : HenselianPointAction k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j) (hL : HasGaussPointsOverValuation k v F)

theorem norm_lt_one_of_norm_sub_lt_one {a b : F} (h1 : ‖a - b‖ < 1) (h2 : ‖b‖ < 1) : ‖a‖ < 1 := by
  have : a = (a - b) + b := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)

omit [CompleteSpace F] [IsAlgClosed F] in
theorem norm_C_eq_one_of_isAdmissible {π : MvPolynomial (Fin e) (𝒜.R j) →+* F} (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π)
    (u : 𝒜.R j) (hu : v (u : K) = 1) : ‖π (C u)‖ = 1 := by
  have hu0 : (u : K) ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have hi := 𝒜.inv_mem j u u.2 hu
  have h1 : π (C u) * π (C ⟨(u : K)⁻¹, hi⟩) = 1 := by
    rw [← map_mul, ← map_mul, ← map_one π, ← map_one C]; congr 2; exact Subtype.ext (by simp [hu0])
  have a := hπ.1 (C u)
  have b := hπ.1 (C ⟨(u : K)⁻¹, hi⟩)
  have h2 : ‖π (C u)‖ * ‖π (C ⟨(u : K)⁻¹, hi⟩)‖ = 1 := by rw [← norm_mul, h1, norm_one]
  have := mul_le_mul_of_nonneg_left b (norm_nonneg (π (C u)))
  exact le_antisymm a (by nlinarith)

include hL in
theorem valuation_evalResidues_eq_one (q : MvPolynomial D.s k) (hq : v (aevalGenerators D.s q) = 1) : v ((evalResidues 𝒜 D.s D.r q : 𝒜.R j) : K) = 1 := by
  obtain ⟨P, hP, s₀, hs₀⟩ := exists_isPointOverValuation_isGaussPoint (e := e) hL
  refine valuation_residue_eq_one_of_norm_eq_one j D.ν (isHenselianFunctionWithResidue_evalValues D q) hP hs₀.1 ?_
  have h1 := congrArg (fun g => g q) (evalValues_scaledPoint D P s₀ hP hs₀.1)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
  rw [h1, norm_apply_eq_valuation (isPointOverValuation_act ℓ hP hs₀.1), hq]
  rfl

include hL in
theorem norm_evalValues_eq_one (q : MvPolynomial D.s k) (hq : v (aevalGenerators D.s q) = 1)
    (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π) :
    ‖evalValues 𝒜 D.s D.z π q‖ = 1 := by
  have h1 := norm_C_eq_one_of_isAdmissible hπ _ (valuation_evalResidues_eq_one D hL q hq)
  have h2 := ((henselianFunctionRingOps_chartRing (𝒜 := 𝒜) (e := e) (F := F) j).2.2.2.2.1 _ _ (isHenselianFunctionWithResidue_evalValues D q) π hπ).1
  rw [← h1] at h2 ⊢
  exact norm_eq_of_norm_sub_lt h2

noncomputable def numDen (f : 𝒜.R i) : MvPolynomial D.s k × MvPolynomial D.s k :=
  ((D.gen f f.2).choose, (D.gen f f.2).choose_spec.choose)

theorem numDen_spec (f : 𝒜.R i) : v (aevalGenerators D.s (numDen D f).2) = 1 ∧ (f : K) * aevalGenerators D.s (numDen D f).2 = aevalGenerators D.s (numDen D f).1 :=
  (D.gen f f.2).choose_spec.choose_spec

noncomputable def extensionValue (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) (f : 𝒜.R i) : F :=
  evalValues 𝒜 D.s D.z π (numDen D f).1 * (evalValues 𝒜 D.s D.z π (numDen D f).2)⁻¹

include hL in
theorem extensionValue_eq_evalValues_mul_inv (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π) (f : 𝒜.R i)
    (p q : MvPolynomial D.s k) (hq : v (aevalGenerators D.s q) = 1) (hpq : (f : K) * aevalGenerators D.s q = aevalGenerators D.s p) :
    extensionValue D π f = evalValues 𝒜 D.s D.z π p * (evalValues 𝒜 D.s D.z π q)⁻¹ := by
  obtain ⟨hq', hpq'⟩ := numDen_spec D f
  have h0 : aevalGenerators D.s (p * (numDen D f).2 - (numDen D f).1 * q) = 0 := by
    rw [map_sub, map_mul, map_mul, ← hpq, ← hpq']; ring
  have h1 := evalValues_eq_zero_of_aevalGenerators_eq_zero hL D _ h0 π hπ
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h1
  have n1 : evalValues 𝒜 D.s D.z π q ≠ 0 := fun h => by
    have := norm_evalValues_eq_one D hL q hq π hπ; rw [h, norm_zero] at this; exact zero_ne_one this
  have n2 : evalValues 𝒜 D.s D.z π (numDen D f).2 ≠ 0 := fun h => by
    have := norm_evalValues_eq_one D hL _ hq' π hπ; rw [h, norm_zero] at this; exact zero_ne_one this
  unfold extensionValue
  field_simp
  linear_combination h1.symm

section

theorem aevalGenerators_one : aevalGenerators (k := k) D.s 1 = 1 := map_one _

noncomputable def extensionHomOfAdmissible (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π) :
    𝒜.R i →+* F where
  toFun := extensionValue D π
  map_one' := by
    rw [extensionValue_eq_evalValues_mul_inv D hL π hπ 1 1 1 (by rw [aevalGenerators_one, map_one]) (by simp)]
    simp
  map_mul' f g := by
    obtain ⟨hf1, hf2⟩ := numDen_spec D f
    obtain ⟨hg1, hg2⟩ := numDen_spec D g
    rw [extensionValue_eq_evalValues_mul_inv D hL π hπ (f * g) ((numDen D f).1 * (numDen D g).1) ((numDen D f).2 * (numDen D g).2)
      (by rw [map_mul, map_mul, hf1, hg1, one_mul])
      (by rw [map_mul, map_mul, ← hf2, ← hg2, Subring.coe_mul]; ring)]
    simp only [extensionValue, map_mul]
    ring
  map_zero' := by
    rw [extensionValue_eq_evalValues_mul_inv D hL π hπ 0 0 1 (by rw [aevalGenerators_one, map_one]) (by simp)]
    simp
  map_add' f g := by
    obtain ⟨hf1, hf2⟩ := numDen_spec D f
    obtain ⟨hg1, hg2⟩ := numDen_spec D g
    have n1 : evalValues 𝒜 D.s D.z π (numDen D f).2 ≠ 0 := fun h => by
      have := norm_evalValues_eq_one D hL _ hf1 π hπ; rw [h, norm_zero] at this; exact zero_ne_one this
    have n2 : evalValues 𝒜 D.s D.z π (numDen D g).2 ≠ 0 := fun h => by
      have := norm_evalValues_eq_one D hL _ hg1 π hπ; rw [h, norm_zero] at this; exact zero_ne_one this
    rw [extensionValue_eq_evalValues_mul_inv D hL π hπ (f + g) ((numDen D f).1 * (numDen D g).2 + (numDen D g).1 * (numDen D f).2) ((numDen D f).2 * (numDen D g).2)
      (by rw [map_mul, map_mul, hf1, hg1, one_mul])
      (by simp only [map_add, map_mul]; rw [← hf2, ← hg2, Subring.coe_add]; ring)]
    simp only [extensionValue, map_mul, map_add]
    field_simp

noncomputable def extensionMap (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) : 𝒜.R i →+* F := by
  classical
  exact if h : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π then extensionHomOfAdmissible D hL π h else restrictPoint hL.1.choose (𝒜.R i)

theorem extensionMap_eq_extensionValue (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π) (f : 𝒜.R i) :
    extensionMap D hL π f = extensionValue D π f := by
  simp only [extensionMap, dif_pos hπ]; rfl

noncomputable def extensionResidue (f : 𝒜.R i) : 𝒜.R j :=
  evalResidues 𝒜 D.s D.r (numDen D f).1 * ⟨((evalResidues 𝒜 D.s D.r (numDen D f).2 : 𝒜.R j) : K)⁻¹,
    𝒜.inv_mem j _ (evalResidues 𝒜 D.s D.r (numDen D f).2).2 (valuation_evalResidues_eq_one D hL _ (numDen_spec D f).1)⟩

theorem isHenselianFunctionWithResidue_extensionMap (f : 𝒜.R i) : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π => extensionMap D hL π f) (C (extensionResidue D hL f)) := by
  have hR := henselianFunctionRingOps_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
  obtain ⟨hq, -⟩ := numDen_spec D f
  have h1 := valuation_evalResidues_eq_one D hL _ hq
  have h0 : ((evalResidues 𝒜 D.s D.r (numDen D f).2 : 𝒜.R j) : K) ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  have hinv := hR.2.2.2.2.2 _ _ (C ⟨((evalResidues 𝒜 D.s D.r (numDen D f).2 : 𝒜.R j) : K)⁻¹,
    𝒜.inv_mem j _ (evalResidues 𝒜 D.s D.r (numDen D f).2).2 h1⟩) (isHenselianFunctionWithResidue_evalValues D (numDen D f).2) (by
      rw [← map_mul, ← map_one C, ← map_sub]
      have : (⟨((evalResidues 𝒜 D.s D.r (numDen D f).2 : 𝒜.R j) : K)⁻¹, 𝒜.inv_mem j _ (evalResidues 𝒜 D.s D.r (numDen D f).2).2 h1⟩ : 𝒜.R j)
          * evalResidues 𝒜 D.s D.r (numDen D f).2 - 1 = 0 := by
        rw [sub_eq_zero]; exact Subtype.ext (by simp [h0])
      rw [this, map_zero]; exact Ideal.zero_mem _)
  have hm := (hR.2.1 _ _ _ _ (isHenselianFunctionWithResidue_evalValues D (numDen D f).1) hinv).2.1
  rw [← map_mul] at hm
  exact hR.2.2.2.1 _ _ _ hm fun π hπ => by rw [extensionMap_eq_extensionValue D hL π hπ]; rfl

end
end Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap
