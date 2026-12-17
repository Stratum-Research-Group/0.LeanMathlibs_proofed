import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LevelPresentations
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem hasCoeffsIn_inv {σ : Type} (R : Subalgebra g.vE.integer K) (φ : MvPowerSeries σ K)
    (hφ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (R : Set K) φ) (hne : constantCoeff φ ≠ 0) (hu : (constantCoeff φ)⁻¹ ∈ R) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (R : Set K) φ⁻¹ := by
  classical
  let ι : R →+* K := R.val.toRingHom
  let φR : MvPowerSeries σ R := fun d => ⟨coeff d φ, hφ d⟩
  have hmap : MvPowerSeries.map ι φR = φ := by ext d; rw [coeff_map]; rfl
  have h0 : constantCoeff φ ∈ R := by simpa using hφ 0
  let U : Rˣ := ⟨⟨constantCoeff φ, h0⟩, ⟨(constantCoeff φ)⁻¹, hu⟩,
    Subtype.ext (mul_inv_cancel₀ hne), Subtype.ext (inv_mul_cancel₀ hne)⟩
  have hcc : constantCoeff φR = (U : R) := by
    apply Subtype.ext
    show coeff 0 φ = constantCoeff φ
    simp
  have hinv := MvPowerSeries.mul_invOfUnit φR U hcc
  have e : MvPowerSeries.map ι (MvPowerSeries.invOfUnit φR U) = φ⁻¹ := by
    rw [MvPowerSeries.eq_inv_iff_mul_eq_one hne, mul_comm, ← hmap, ← map_mul, hinv, map_one]
  intro d
  rw [← e, coeff_map]
  exact (coeff d (MvPowerSeries.invOfUnit φR U)).2

theorem hasCoeffsIn_mul {σ : Type} (R : Subalgebra g.vE.integer K) (F G : MvPowerSeries σ K)
    (hF : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (R : Set K) F) (hG : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (R : Set K) G) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (R : Set K) (F * G) := fun d => by
  classical
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun q _ => Subalgebra.mul_mem _ (hF q.1) (hG q.2)

theorem hasCoeffsIn_expansion_embedding_of_isLevelFormPresentation (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField)
    (R : Subalgebra g.vE.integer K) (hD : IsLevelFormPresentation L p p') (hE : p'.IsDefinedOver (L.comapSubalgebra R))
    (y : L.formField) (hy : L.incl y ∈ R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (R : Set K) (p.τ (L.incl y)) := by
  obtain ⟨h, -, -, hc⟩ := hD
  intro d
  have hd : Finsupp.equivMapDomain (finCongr h) (Finsupp.equivMapDomain (finCongr h).symm d) = d := by
    rw [← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self, Finsupp.equivMapDomain_refl]
  rw [← hd, ← hc y]
  exact hE y hy _

theorem hasCoeffsIn_expansion_of_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (R : Subalgebra g.vE.integer K)
    (hgen : ∀ y : L.formField, L.incl y ∈ R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (R : Set K) (p.τ (L.incl y)))
    (f : K) (hf : f ∈ L.baseChangeSubalgebra (L.comapSubalgebra R)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (R : Set K) (p.τ f) := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact hgen y hy
  | algebraMap r =>
    intro d
    have e : algebraMap g.vE.integer K r = algebraMap g.Eb K (r : g.Eb) := rfl
    rw [e, AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact R.algebraMap_mem r
    · exact R.zero_mem
  | add x y _ _ hx hy =>
    intro d; rw [map_add, map_add]; exact R.add_mem (hx d) (hy d)
  | mul x y _ _ hx hy =>
    rw [map_mul]; exact hasCoeffsIn_mul R _ _ hx hy

theorem baseChangeSubalgebra_comapSubalgebra_le_self (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : L.baseChangeSubalgebra (L.comapSubalgebra R) ≤ R :=
  Algebra.adjoin_le (by rintro _ ⟨y, hy, rfl⟩; exact hy)

end

theorem presentationEquivIffLevelForm : PresentationEquivIffLevelForm.{u} := by
  intro kk _ g K _ _ L p p' R hD hR
  constructor
  · intro hE f hf d
    obtain ⟨h, -, -, hc⟩ := hD
    show L.incl _ ∈ R
    rw [hc f d]
    exact hE _ hf _
  · intro hE
    have hgen := hasCoeffsIn_expansion_embedding_of_isLevelFormPresentation L p p' R hD hE
    have hA := hasCoeffsIn_expansion_of_mem_baseChangeSubalgebra L p R hgen
    rcases hR with hC | ⟨-, hP⟩
    · intro f hf
      exact hA f (hC ▸ hf)
    · intro f hf
      have hf' : f ∈ L.baseChangeLocalization (L.comapSubalgebra R) := hP ▸ hf
      have hsub : ∀ x ∈ L.baseChangeLocalization (L.comapSubalgebra R), x ∈ R := fun x hx => hP ▸ hx
      clear hf
      induction hf' using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with hx | ⟨b, hbn, rfl⟩
        · exact hA x hx
        · by_cases hb : (b : K) = 0
          · rw [hb, inv_zero, map_zero]; intro d; simp
          · have hbR : (b : K) ∈ R := baseChangeSubalgebra_comapSubalgebra_le_self L R b.2
            have hbi : (b : K)⁻¹ ∈ R := hsub _ (Algebra.subset_adjoin (Or.inr ⟨b, hbn, rfl⟩))
            have hne : constantCoeff (p.τ (b : K)) ≠ 0 := by rw [p.id0]; exact hb
            have hinv := hasCoeffsIn_inv R (p.τ (b : K)) (hA b b.2) hne (by rw [p.id0]; exact hbi)
            have e : p.τ ((b : K)⁻¹) = (p.τ (b : K))⁻¹ := by
              rw [MvPowerSeries.eq_inv_iff_mul_eq_one hne, ← map_mul, inv_mul_cancel₀ hb, map_one]
            rw [e]; exact hinv
      | algebraMap r =>
        intro d
        have e : algebraMap g.vE.integer K r = algebraMap g.Eb K (r : g.Eb) := rfl
        rw [e, AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_C]
        split_ifs
        · exact R.algebraMap_mem r
        · exact R.zero_mem
      | add x y _ _ hx hy =>
        intro d; rw [map_add, map_add]; exact R.add_mem (hx d) (hy d)
      | mul x y _ _ hx hy =>
        rw [map_mul]; exact hasCoeffsIn_mul R _ _ hx hy

end Desingularization.SemistableReduction.LevelSubrings
