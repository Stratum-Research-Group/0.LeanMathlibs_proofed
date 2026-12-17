import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.OrthogonalFamily
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AffineSemistableModels MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TranscendentalGenerator

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma supNorm_sum_le {σ : Type} {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ P) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, IsBounded (F i) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (F i) ≤ B) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ i ∈ s, F i) ≤ B := by
  refine supNorm_le hB fun I => ?_
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun i hi =>
    (norm_coeff_le_supNorm (h i hi).1 I).trans (h i hi).2

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}

lemma isOrthogonal_id (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n 0 j) (hO : T.orthogonalComplement) (hb : LargeAction k P) {r : ℕ} (y : Fin r → T.KK)
    (hy : ∀ s, (y s : P) ∈ T.ambientAlgebra ∧ ‖y s‖ ≤ 1)
    (hyo : ∀ c : Fin r → P, (∀ s, c s ∈ T.K') → ∀ s, ‖c s‖ ≤ ‖∑ b, c b * y b‖)
    (c : Fin r → GlobalFrames.series j P) (hc : ∀ s, IsBounded (c s)) (s : Fin r) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c s) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ b, subst T.st (c b) * T.taylorExpansion (y b)) := by
  have : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c s) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ b, subst (fun i => MvPowerSeries.map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P)
      (T.st i)) (c b) * MvPowerSeries.map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) (T.taylorExpansion (y b))) :=
    hO r y hy hyo (extendedIdeal hb) c hc s
  have e1 : ∀ F : MvPowerSeries (Fin n ⊕ Fin 0) P,
      MvPowerSeries.map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) F = F := fun F => by
    ext I; simp [coeff_map]
  have e3 : (fun i => MvPowerSeries.map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) (T.st i)) = T.st :=
    funext fun i => e1 _
  rw [e3] at this
  simp only [e1] at this
  exact this

lemma norm_unit_le_one (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n 0 j) (i : Fin j) : ‖T.u i‖ ≤ 1 :=
  (T.opb.2 (fun _ => 0) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 i

lemma isIntegral_standardPart (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n 0 j) (i : Fin j) : IntegralityCondition (T.st i) := by
  classical
  intro I
  rw [T.st_eq, map_sub, coeff_C]
  split_ifs with hI
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply, T.taylorExpansion_coeff, sub_self, norm_zero]; exact zero_le_one
  · rw [sub_zero]; exact (T.taylorExpansion_le _ I).trans (norm_unit_le_one T i)

lemma weierstrassDegree_le_of_fixes_field (hT : taylorPullback.{u} p) (hBA : BestApproximation.{u}) (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n 0 j) (hO : T.orthogonalComplement)
    (hb : LargeAction k P) {g : P ≃ₐ[k] P} (hg1 : ∀ x, ‖g x‖ = ‖x‖) (hgK : ∀ x ∈ T.K', g x = x) {r : ℕ}
    (c : Fin r → P) (h : Fin r → K) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, g (c s) • T.Φ (h s)) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • T.Φ (h s)) := by
  classical
  obtain ⟨tay', htb, htK⟩ := taylor_expansion hT T
  have honto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ T.K', ‖x‖ = ρ := fun ρ hρ => by
    obtain ⟨x, hx, hx'⟩ := T.P₀_onto ρ hρ; exact ⟨x, T.le₁ hx, hx'⟩
  obtain ⟨d, y, β, γ, hβ, hγ, ⟨hy1, hyo⟩, hyx, hxy⟩ :=
    exists_orthogonal T.K' hBA T.sph honto r (fun s => η (h s))
  have hyKK : ∀ b, y b ∈ T.KK := fun b => by
    rw [hyx b]; exact sum_mem fun s _ => mul_mem (T.le₂ (hγ b s)) (T.L_le (h s))
  have hyAA : ∀ b, y b ∈ T.ambientAlgebra := fun b => by
    show y b ∈ closure _
    refine subset_closure ?_
    rw [hyx b]
    exact sum_mem fun s _ => mul_mem (Subring.subset_closure (Or.inl (hγ b s)))
      (Subring.subset_closure (Or.inr ⟨h s, rfl⟩))
  let yK : Fin d → T.KK := fun b => ⟨y b, hyKK b⟩
  let M : Fin r → Fin d → GlobalFrames.series j P := fun s b => MvPowerSeries.map T.K'.subtype (tay' ⟨β s b, hβ s b⟩)
  have hMb : ∀ s b, IsBounded (M s b) := fun s b => ⟨‖β s b‖, fun I => by
    simp only [M, coeff_map]; exact htb _ I⟩
  let Cf : (Fin r → P) → Fin d → GlobalFrames.series j P := fun c b => ∑ s, c s • M s b
  have hCb : ∀ c b, IsBounded (Cf c b) := fun c b => hasBoundedCoeffs_sum _ _ fun s _ => hasBoundedCoeffs_smul _ (hMb s b)
  have hι : ∀ m : Fin n, constantCoeff (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P) = 0 :=
    fun m => by simp
  have hηy : ∀ s, T.taylorExpansion ⟨η (h s), T.L_le (h s)⟩ = ∑ b, subst T.st (M s b) * T.taylorExpansion (yK b) := by
    intro s
    have e : (⟨η (h s), T.L_le (h s)⟩ : T.KK) =
        ∑ b, (⟨((⟨β s b, hβ s b⟩ : T.K') : P), T.le₂ (⟨β s b, hβ s b⟩ : T.K').2⟩ : T.KK) * yK b := by
      apply Subtype.ext
      simp only [yK, AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul]
      exact hxy s
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, htK]
  have key : ∀ c : Fin r → P, subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P))
      (∑ s, c s • T.Φ (h s)) = ∑ b, subst T.st (Cf c b) * T.taylorExpansion (yK b) := by
    intro c
    rw [subst_sum_smul (hasSubst_zero hι)]
    simp only [← T.taylorExpansion_length, hηy, Finset.smul_sum, smul_mul_assoc]
    rw [Finset.sum_comm]
    simp only [Cf, subst_sum_smul (hasSubst_zero (standardPart_C T)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => (smul_mul_assoc _ _ _).symm
  have lower : ∀ c b, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (Cf c b) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • T.Φ (h s)) := by
    intro c b
    rw [← supNorm_subst_inl (τ := Fin 0) (hasBoundedCoeffs_sum_Phi T c h), key c]
    exact isOrthogonal_id T hO hb yK (fun b => ⟨hyAA b, (hy1 b).le⟩) (fun c' hc' b => hyo c' hc' b) (Cf c)
      (hCb c) b
  have upper : ∀ (c : Fin r → P) (B : ℝ), 0 ≤ B → (∀ b, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (Cf c b) ≤ B) →
      Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • T.Φ (h s)) ≤ B := by
    intro c B hB hcB
    rw [← supNorm_subst_inl (τ := Fin 0) (hasBoundedCoeffs_sum_Phi T c h), key c]
    refine supNorm_sum_le _ _ hB fun b _ => ?_
    have h1 : IsBounded (subst T.st (Cf c b)) := hasBoundedCoeffs_subst (standardPart_C T) (isIntegral_standardPart T) (hCb c b)
    have h2 : IsBounded (T.taylorExpansion (yK b)) := ⟨_, T.taylorExpansion_le _⟩
    refine ⟨hasBoundedCoeffs_mul h1 h2, (supNorm_mul_le h1 h2).trans ?_⟩
    rw [T.st_iso _ (hCb c b)]
    have h3 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (T.taylorExpansion (yK b)) ≤ 1 := supNorm_le zero_le_one fun I => (T.taylorExpansion_le _ I).trans (hy1 b).le
    calc Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (Cf c b) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (T.taylorExpansion (yK b)) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (Cf c b) * 1 :=
          mul_le_mul_of_nonneg_left h3 (supNorm_nonneg _)
      _ ≤ B := by rw [mul_one]; exact hcB b
  have hgM : ∀ s b, MvPowerSeries.map (g : P →+* P) (M s b) = M s b := by
    intro s b; ext I
    simp only [M, coeff_map]
    exact hgK _ (SetLike.coe_mem _)
  have hCg : ∀ b, Cf (fun s => g (c s)) b = MvPowerSeries.map (g : P →+* P) (Cf c b) := by
    intro b; simp only [Cf, map_sum_smul, hgM]; rfl
  exact upper (fun s => g (c s)) _ (supNorm_nonneg _) fun b => by
    rw [hCg, supNorm_map _ hg1]; exact lower c b

lemma map_valuation_eq_of_fixes_base (hT : taylorPullback.{u} p) (hBA : BestApproximation.{u}) (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n 0 j) (hO : T.orthogonalComplement)
    (hb : LargeAction k P) {g : P ≃ₐ[k] P} (hg1 : ∀ x, ‖g x‖ = ‖x‖) (hgK : ∀ x ∈ T.K', g x = x) :
    woundPresentation T.Φ g := by
  intro r c h
  refine le_antisymm (weierstrassDegree_le_of_fixes_field hT hBA T hO hb hg1 hgK c h) ?_
  have hs := isoOver_symm (M := (T.K' : Set P)) ⟨hg1, hgK⟩
  have := weierstrassDegree_le_of_fixes_field hT hBA T hO hb hs.1 hs.2 (fun s => g (c s)) h
  simp only [AlgEquiv.symm_apply_apply] at this
  exact this

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TranscendentalGenerator
