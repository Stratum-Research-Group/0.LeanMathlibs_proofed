import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.TaylorPolydiscs.ResidueSubfield
import Desingularization.SemistableReduction.InitialFrames.ResidueOfPolynomialEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

noncomputable def reduction {σ : Type} (F : MvPowerSeries σ Q) : MvPowerSeries σ (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) :=
  fun I => residue (coeff I F)

theorem reduction_add {σ : Type} {F G : MvPowerSeries σ Q} (hF : ∀ I, ‖coeff I F‖ ≤ 1)
    (hG : ∀ I, ‖coeff I G‖ ≤ 1) : reduction (F + G) = reduction F + reduction G := by
  ext I
  change residue (coeff I (F + G)) = coeff I (reduction F) + coeff I (reduction G)
  rw [map_add, residue_add (hF I) (hG I)]
  rfl

theorem reduction_mul {σ : Type} [DecidableEq σ] {F G : MvPowerSeries σ Q} (hF : ∀ I, ‖coeff I F‖ ≤ 1)
    (hG : ∀ I, ‖coeff I G‖ ≤ 1) : reduction (F * G) = reduction F * reduction G := by
  classical
  ext I
  change residue (coeff I (F * G)) = coeff I (reduction F * reduction G)
  rw [coeff_mul, coeff_mul,
    (ResidueOfEvaluation.norm_sum_le_one_and_residue_sum _ _ (fun p _ => norm_mul_le_one (hF p.1) (hG p.2))).2]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [residue_mul (hF _) (hG _)]
  rfl

theorem reduction_C {σ : Type} {a : Q} (ha : ‖a‖ ≤ 1) : reduction (C a : MvPowerSeries σ Q) = C (residue a) := by
  classical
  ext I
  change residue (coeff I (C a : MvPowerSeries σ Q)) = coeff I (C (residue a))
  rw [coeff_C, coeff_C]
  split_ifs
  · rfl
  · exact residue_zero

theorem reduction_X {σ : Type} (l : σ) : reduction (X l : MvPowerSeries σ Q) = X l := by
  classical
  ext I
  change residue (coeff I (X l : MvPowerSeries σ Q)) = coeff I (X l)
  rw [coeff_X, coeff_X]
  split_ifs
  · exact residue_one
  · exact residue_zero

theorem reduction_eq_zero_iff {σ : Type} {F : MvPowerSeries σ Q} (hF : ∀ I, ‖coeff I F‖ ≤ 1) :
    reduction F = 0 ↔ ∀ I, ‖coeff I F‖ < 1 := by
  constructor
  · intro h I
    have := congrArg (coeff I) h
    rw [map_zero] at this
    change residue (coeff I F) = 0 at this
    exact (residue_eq_zero_iff_norm_lt_one (hF I)).1 this
  · intro h
    ext I
    rw [map_zero]
    exact (residue_eq_zero_iff_norm_lt_one (hF I)).2 (h I)

theorem algebraicIndependent_residue_of_orthonormal (F : Subfield Q) {s : ℕ} (y : Fin s → Q) (hy : ∀ l, ‖y l‖ ≤ 1)
    (hON : ∀ G : MvPolynomial (Fin s) Q, (∀ I, G.coeff I ∈ F) →
      ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval y G‖) :
    AlgebraicIndependent (residueSubfield F.subtype) (fun l => residue (y l)) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  let L : residueSubfield F.subtype → Q := fun c =>
    if c = 0 then 0 else ((Classical.choose ((mem_residueSubfield_iff _ _).1 c.2) : F) : Q)
  have hL : ∀ c, L c ∈ F ∧ ‖L c‖ ≤ 1 ∧ residue (L c) = (c : Desingularization.NonarchimedeanAnalysis.NormResidueField Q) := by
    intro c
    by_cases h : c = 0
    · subst h
      simp only [L, if_pos rfl]
      exact ⟨F.zero_mem, by simp, by rw [residue_zero]; rfl⟩
    · have hs := Classical.choose_spec ((mem_residueSubfield_iff _ _).1 c.2)
      simp only [L, if_neg h]
      exact ⟨(Classical.choose ((mem_residueSubfield_iff _ _).1 c.2)).2, hs.1, hs.2⟩
  have hL0 : L 0 = 0 := by simp [L]
  let G : MvPolynomial (Fin s) Q := ∑ e ∈ p.support, MvPolynomial.monomial e (L (p.coeff e))
  have hGc : ∀ d, G.coeff d = L (p.coeff d) := by
    intro d
    simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
      MvPolynomial.mem_support_iff]
    split_ifs with hd
    · rfl
    · rw [not_not.1 hd, hL0]
  obtain ⟨h1, h2⟩ := ResidueOfEvaluation.residue_eval_eq_aeval_residue y hy G (fun d => by rw [hGc]; exact (hL _).2.1) p
    (fun d => by rw [hGc, (hL _).2.2])
  rw [hp] at h2
  have hlt : ‖MvPolynomial.eval y G‖ < 1 := (residue_eq_zero_iff_norm_lt_one h1).1 h2
  ext d
  have h4 := hON G (fun I => by rw [hGc]; exact (hL _).1) d
  rw [hGc] at h4
  have h3 : residue (L (p.coeff d)) = 0 := (residue_eq_zero_iff_norm_lt_one (hL _).2.1).2 (h4.trans_lt hlt)
  rw [(hL _).2.2] at h3
  rw [MvPolynomial.coeff_zero_apply]
  rw [h3]
  rfl

theorem norm_coeff_le_norm_eval_of_algebraicIndependent_residue (F : Subfield Q) (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ F, ‖c‖ = r) {s : ℕ} (y : Fin s → Q)
    (hy : ∀ l, ‖y l‖ ≤ 1) (hAI : AlgebraicIndependent (residueSubfield F.subtype) (fun l => residue (y l))) :
    ∀ G : MvPolynomial (Fin s) Q, (∀ I, G.coeff I ∈ F) →
      ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval y G‖ := by
  classical
  intro G hCoeffMem I
  by_cases hG : G = 0
  · subst hG
    simp
  obtain ⟨d0, hd0, hmax⟩ :=
    G.support.exists_max_image (fun d => ‖G.coeff d‖) (MvPolynomial.support_nonempty.2 hG)
  set M := ‖G.coeff d0‖ with hMdef
  have hM : 0 < M := norm_pos_iff.2 (MvPolynomial.mem_support_iff.1 hd0)
  have hle : ∀ d, ‖G.coeff d‖ ≤ M := by
    intro d
    by_cases hd : d ∈ G.support
    · exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, norm_zero]; exact hM.le
  obtain ⟨c, hcF, hc⟩ := hv M⁻¹ (inv_pos.2 hM)
  set G' : MvPolynomial (Fin s) Q := MvPolynomial.C c * G with hG'def
  have hG'c : ∀ d, G'.coeff d = c * G.coeff d := fun d => MvPolynomial.coeff_C_mul _ _ _
  have hG'n : ∀ d, ‖G'.coeff d‖ ≤ 1 := by
    intro d
    rw [hG'c, norm_mul, hc]
    calc M⁻¹ * ‖G.coeff d‖ ≤ M⁻¹ * M := by gcongr; exact hle d
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have hmem : ∀ d, residue (G'.coeff d) ∈ residueSubfield F.subtype := fun d =>
    (mem_residueSubfield_iff _ _).2 ⟨⟨G'.coeff d, by rw [hG'c]; exact F.mul_mem hcF (hCoeffMem d)⟩, hG'n d, rfl⟩
  let p : MvPolynomial (Fin s) (residueSubfield F.subtype) :=
    ∑ e ∈ G'.support, MvPolynomial.monomial e ⟨residue (G'.coeff e), hmem e⟩
  have hpc : ∀ d, ((p.coeff d : residueSubfield F.subtype) : Desingularization.NonarchimedeanAnalysis.NormResidueField Q) = residue (G'.coeff d) := by
    intro d
    simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
      MvPolynomial.mem_support_iff]
    split_ifs with hd
    · rfl
    · rw [not_not.1 hd, residue_zero]
      rfl
  obtain ⟨h1, h2⟩ := ResidueOfEvaluation.residue_eval_eq_aeval_residue y hy G' hG'n p hpc
  have hn0 : ‖G'.coeff d0‖ = 1 := by rw [hG'c, norm_mul, hc]; exact inv_mul_cancel₀ hM.ne'
  have hp0 : p ≠ 0 := by
    intro h
    have h5 := hpc d0
    rw [h, MvPolynomial.coeff_zero_apply, ZeroMemClass.coe_zero] at h5
    have := (residue_eq_zero_iff_norm_lt_one (hG'n d0)).1 h5.symm
    linarith
  have hne : MvPolynomial.aeval (fun l => residue (y l)) p ≠ 0 :=
    fun h => hp0 ((algebraicIndependent_iff.1 hAI) p h)
  rw [← h2] at hne
  have hn1 := norm_eq_one_of_residue_ne_zero h1 hne
  rw [hG'def, map_mul, MvPolynomial.eval_C, norm_mul, hc] at hn1
  have he : ‖MvPolynomial.eval y G‖ = M := by
    calc ‖MvPolynomial.eval y G‖ = M * (M⁻¹ * ‖MvPolynomial.eval y G‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
      _ = M := by rw [hn1, mul_one]
  rw [he]
  exact hle I
end

theorem algebraicIndependent_X_pow (R : Type u) [Field R] (m q : ℕ) (hq : q ≠ 0) :
    AlgebraicIndependent R (fun l : Fin m => (X l : MvPowerSeries (Fin m) R) ^ q) := by
  have h1 : AlgebraicIndependent R
      (fun l : Fin m => (MvPolynomial.X l : MvPolynomial (Fin m) R) ^ q) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have : MvPolynomial.aeval (fun l : Fin m => (MvPolynomial.X l : MvPolynomial (Fin m) R) ^ q)
        = MvPolynomial.expand q := by
      ext l
      simp
    rw [this]
    exact MvPolynomial.expand_injective (Nat.pos_of_ne_zero hq)
  have hinj : Function.Injective
      (MvPolynomial.coeToMvPowerSeries.algHom (σ := Fin m) (R := R) R) := by
    intro a b h
    simp only [MvPolynomial.coeToMvPowerSeries.algHom_apply, Algebra.algebraMap_self,
      MvPowerSeries.map_id, RingHom.id_apply] at h
    exact MvPolynomial.coe_injective _ _ h
  convert h1.map' hinj using 1
  funext l
  simp
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
