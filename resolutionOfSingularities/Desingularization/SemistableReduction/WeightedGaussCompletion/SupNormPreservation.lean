import Desingularization.SemistableReduction.WeightedGaussCompletion.OrthonormalFamily
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AffinoidFrames MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.GaussPointIsometry

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma supNorm_sum_le {σ : Type} {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ P) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F i) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (F i) ≤ B) : Desingularization.NonarchimedeanAnalysis.supNorm (∑ i ∈ s, F i) ≤ B := by
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hB fun I => ?_
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun i hi =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (h i hi).1 I).trans (h i hi).2

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}

lemma supNorm_le_supNorm_sum_subst_toDisc_mul_taylor (T : TangentSetting p η n 0 j) (hO : T.OrthonormalPreserved) (hb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {r : ℕ} (y : Fin r → T.KK)
    (hy : ∀ s, (y s : P) ∈ T.adjoinClosure ∧ ‖y s‖ ≤ 1)
    (hyo : ∀ c : Fin r → P, (∀ s, c s ∈ T.K') → ∀ s, ‖c s‖ ≤ ‖∑ b, c b * y b‖)
    (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hc : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) (s : Fin r) :
    Desingularization.NonarchimedeanAnalysis.supNorm (c s) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, subst T.st (c b) * T.taylor (y b)) := by
  have h0 : Desingularization.NonarchimedeanAnalysis.supNorm (c s) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, subst (fun i => MvPowerSeries.map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P)
      (T.st i)) (c b) * MvPowerSeries.map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) (T.taylor (y b))) :=
    hO r y hy hyo (refl hb) c hc s
  have e1 : ∀ F : MvPowerSeries (Fin n ⊕ Fin 0) P,
      MvPowerSeries.map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) F = F := fun F => by
    ext I; simp [coeff_map]
  have e3 : (fun i => MvPowerSeries.map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) (T.st i)) = T.st :=
    funext fun i => e1 _
  rw [e3] at h0
  simp only [e1] at h0
  exact h0

lemma norm_baseCoords_le_one (T : TangentSetting p η n 0 j) (i : Fin j) : ‖T.u i‖ ≤ 1 :=
  (T.opb.2 (fun _ => 0) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 i

lemma coeffsNormLeOne_toDisc (T : TangentSetting p η n 0 j) (i : Fin j) : CoeffsNormLeOne (T.st i) := by
  classical
  intro I
  rw [T.st_eq, map_sub, coeff_C]
  split_ifs with hI
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply, T.constantCoeff_taylor, sub_self, norm_zero]; exact zero_le_one
  · rw [sub_zero]; exact (T.norm_coeff_taylor_le _ I).trans (norm_baseCoords_le_one T i)

lemma supNorm_sum_smul_map_le_of_fixes_coeffField (hT : ExistsTaylorMap.{u} p) (hBA : ExistsBestApproximation.{u}) (T : TangentSetting p η n 0 j) (hO : T.OrthonormalPreserved)
    (hb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {g : P ≃ₐ[k] P} (hg1 : ∀ x, ‖g x‖ = ‖x‖) (hgK : ∀ x ∈ T.K', g x = x) {r : ℕ}
    (c : Fin r → P) (h : Fin r → K) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (c s) • T.Φ (h s)) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • T.Φ (h s)) := by
  classical
  obtain ⟨tay', htb, htK⟩ := exists_taylor_coeffField_eq_subst_toDisc hT T
  have honto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ T.K', ‖x‖ = ρ := fun ρ hρ => by
    obtain ⟨x, hx, hx'⟩ := T.P₀_onto ρ hρ; exact ⟨x, T.le₁ hx, hx'⟩
  obtain ⟨d, y, β, γ, hβ, hγ, ⟨hy1, hyo⟩, hyx, hxy⟩ :=
    exists_isOrthonormal_of_sphericallyComplete T.K' hBA T.sph honto r (fun s => η (h s))
  have hyKK : ∀ b, y b ∈ T.KK := fun b => by
    rw [hyx b]; exact sum_mem fun s _ => mul_mem (T.le₂ (hγ b s)) (T.L_le (h s))
  have hyAA : ∀ b, y b ∈ T.adjoinClosure := fun b => by
    show y b ∈ closure _
    refine subset_closure ?_
    rw [hyx b]
    exact sum_mem fun s _ => mul_mem (Subring.subset_closure (Or.inl (hγ b s)))
      (Subring.subset_closure (Or.inr ⟨h s, rfl⟩))
  let yK : Fin d → T.KK := fun b => ⟨y b, hyKK b⟩
  let M : Fin r → Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun s b => MvPowerSeries.map T.K'.subtype (tay' ⟨β s b, hβ s b⟩)
  have hMb : ∀ s b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (M s b) := fun s b => ⟨‖β s b‖, fun I => by
    simp only [M, coeff_map]; exact htb _ I⟩
  let Cf : (Fin r → P) → Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun c b => ∑ s, c s • M s b
  have hCb : ∀ c b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Cf c b) := fun c b => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hMb s b)
  have hι : ∀ m : Fin n, constantCoeff (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P) = 0 :=
    fun m => by simp
  have hηy : ∀ s, T.taylor ⟨η (h s), T.L_le (h s)⟩ = ∑ b, subst T.st (M s b) * T.taylor (yK b) := by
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
      (∑ s, c s • T.Φ (h s)) = ∑ b, subst T.st (Cf c b) * T.taylor (yK b) := by
    intro c
    rw [subst_sum_smul (hasSubst_of_constantCoeff_eq_zero hι)]
    simp only [← T.taylor_map_eq_subst, hηy, Finset.smul_sum, smul_mul_assoc]
    rw [Finset.sum_comm]
    simp only [Cf, subst_sum_smul (hasSubst_of_constantCoeff_eq_zero (constantCoeff_toDisc T)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => (smul_mul_assoc _ _ _).symm
  have lower : ∀ c b, Desingularization.NonarchimedeanAnalysis.supNorm (Cf c b) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • T.Φ (h s)) := by
    intro c b
    rw [← supNorm_subst_X_inl (τ := Fin 0) (isBounded_sum_smul_tangent T c h), key c]
    exact supNorm_le_supNorm_sum_subst_toDisc_mul_taylor T hO hb yK (fun b => ⟨hyAA b, (hy1 b).le⟩) (fun c' hc' b => hyo c' hc' b) (Cf c)
      (hCb c) b
  have upper : ∀ (c : Fin r → P) (B : ℝ), 0 ≤ B → (∀ b, Desingularization.NonarchimedeanAnalysis.supNorm (Cf c b) ≤ B) →
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • T.Φ (h s)) ≤ B := by
    intro c B hB hcB
    rw [← supNorm_subst_X_inl (τ := Fin 0) (isBounded_sum_smul_tangent T c h), key c]
    refine supNorm_sum_le _ _ hB fun b _ => ?_
    have h1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst T.st (Cf c b)) := isBdd_subst (constantCoeff_toDisc T) (coeffsNormLeOne_toDisc T) (hCb c b)
    have h2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.taylor (yK b)) := ⟨_, T.norm_coeff_taylor_le _⟩
    refine ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul h1 h2, (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le h1 h2).trans ?_⟩
    rw [T.st_iso _ (hCb c b)]
    have h3 : Desingularization.NonarchimedeanAnalysis.supNorm (T.taylor (yK b)) ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun I => (T.norm_coeff_taylor_le _ I).trans (hy1 b).le
    calc Desingularization.NonarchimedeanAnalysis.supNorm (Cf c b) * Desingularization.NonarchimedeanAnalysis.supNorm (T.taylor (yK b)) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (Cf c b) * 1 :=
          mul_le_mul_of_nonneg_left h3 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      _ ≤ B := by rw [mul_one]; exact hcB b
  have hgM : ∀ s b, MvPowerSeries.map (g : P →+* P) (M s b) = M s b := by
    intro s b; ext I
    simp only [M, coeff_map]
    exact hgK _ (SetLike.coe_mem _)
  have hCg : ∀ b, Cf (fun s => g (c s)) b = MvPowerSeries.map (g : P →+* P) (Cf c b) := by
    intro b; simp only [Cf, map_sum_smul, hgM]; rfl
  exact upper (fun s => g (c s)) _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun b => by
    rw [hCg, supNorm_map _ hg1]; exact lower c b

lemma preservesSupNorm_of_fixes_coeffField (hT : ExistsTaylorMap.{u} p) (hBA : ExistsBestApproximation.{u}) (T : TangentSetting p η n 0 j) (hO : T.OrthonormalPreserved)
    (hb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {g : P ≃ₐ[k] P} (hg1 : ∀ x, ‖g x‖ = ‖x‖) (hgK : ∀ x ∈ T.K', g x = x) :
    PreservesSupNorm T.Φ g := by
  intro r c h
  refine le_antisymm (supNorm_sum_smul_map_le_of_fixes_coeffField hT hBA T hO hb hg1 hgK c h) ?_
  have hs := isIsometryFixing_symm (M := (T.K' : Set P)) ⟨hg1, hgK⟩
  have h0 := supNorm_sum_smul_map_le_of_fixes_coeffField hT hBA T hO hb hs.1 hs.2 (fun s => g (c s)) h
  simp only [AlgEquiv.symm_apply_apply] at h0
  exact h0

end
end Desingularization.SemistableReduction.AdditivePolynomials.GaussPointIsometry
