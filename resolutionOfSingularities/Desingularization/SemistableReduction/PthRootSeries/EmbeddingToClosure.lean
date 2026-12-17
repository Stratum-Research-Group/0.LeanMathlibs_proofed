import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.CoeffEmbedding
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.ArtinSchreierDiscs Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q] {p n n' j : ℕ} {η : K →ₐ[k] Q} (T : TangentSetting p η n n' j)
  (ψ : closureSubring T →+* PowerSeries Q) (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)

def embeddingToClosure : K →+* closureSubring T := η.toRingHom.codRestrict (closureSubring T) (eta_mem_closureSubring T)

@[simp] lemma coe_embeddingToClosure (h : K) : (embeddingToClosure T h : Q) = η h := rfl

include hψ0 in
lemma apply_embeddingToClosure_algebraMap [Desingularization.PerfectBaseField k] [Fact p.Prime] [CharP k p] [CharP Q p] (c : k) :
    ψ (embeddingToClosure T (algebraMap k K c)) = PowerSeries.C (algebraMap k Q c) := by
  have := eq_C_of_forall_exists_pow_char_pow_eq p ψ (closureSubring T).subtype hψ0 (embeddingToClosure T (algebraMap k K c)) fun M =>
    ⟨embeddingToClosure T (algebraMap k K ((iterateFrobeniusEquiv k p M).symm c)), by
      rw [← map_pow, ← map_pow, ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]⟩
  rw [this]; simp

noncomputable def psiCompEtaAlgHom [Desingularization.PerfectBaseField k] [Fact p.Prime] [CharP k p] [CharP Q p] :
    K →ₐ[k] MvPowerSeries Unit Q where
  toRingHom := ψ.comp (embeddingToClosure T)
  commutes' c := by
    show ψ (embeddingToClosure T (algebraMap k K c)) = _
    rw [apply_embeddingToClosure_algebraMap T ψ hψ0, MvPowerSeries.algebraMap_apply]; rfl

variable [Desingularization.PerfectBaseField k] [Fact p.Prime] [CharP k p] [CharP Q p]

lemma psiCompEtaAlgHom_apply (h : K) : psiCompEtaAlgHom T ψ hψ0 h = ψ (embeddingToClosure T h) := rfl

include hψ0 in
lemma exists_eq_subst_tangent (hψle : ∀ y m, ‖PowerSeries.coeff m (ψ y)‖ ≤ ‖(y : Q)‖) (hVC : VirtualCoordinatesAreUniversalPolydiscFibers k p)
    {t : Fin n → K} (ht : IsSeparatingTranscendenceBasis k t) :
    ∃ τ : Fin n → PowerSeries Q, (∀ m, CoeffsNormLeOne (τ m) ∧ PowerSeries.constantCoeff (τ m) = 0) ∧
      ∀ h, ψ (embeddingToClosure T h) = subst τ (T.Φ h) := by
  have hfib := (hVC K Q n η T.Φ T.vc).1 t ht
  have hctr : IsContractivePolydiscMap ⊥ ((AlgHom.id k Q).comp η) (psiCompEtaAlgHom T ψ hψ0) := by
    refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
    · rw [psiCompEtaAlgHom_apply]; exact hψ0 _
    · rw [psiCompEtaAlgHom_apply, coeff_finsuppUnit]; exact hψle _ _
    · obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hb
      rw [AlgHom.commutes, AlgHom.comp_apply, AlgHom.commutes, AlgHom.id_apply,
        MvPowerSeries.algebraMap_apply]
  obtain ⟨τ, hτ, hrep⟩ := hfib.univ Q (AlgHom.id k Q) (fun x => rfl) Unit (psiCompEtaAlgHom T ψ hψ0) hctr
  refine ⟨τ, hτ, fun h => ?_⟩
  have e : map ((AlgHom.id k Q) : Q →+* Q) (T.Φ h) = T.Φ h := by ext I; simp [coeff_map]
  rw [← psiCompEtaAlgHom_apply T ψ hψ0, hrep h, e]

omit [Desingularization.PerfectBaseField k] [CharP k p] [CharP Q p] in
lemma norm_coeff_le_two_mul_div_one_add {c₁ : ℝ} (hc1 : c₁ < 1) (hc10 : 0 ≤ c₁)
    (hψL : ∀ h m, 0 < m → ‖PowerSeries.coeff m (ψ (embeddingToClosure T h))‖ ≤ c₁ * ‖η h‖)
    {τ : Fin n → PowerSeries Q} (hτ : ∀ m, CoeffsNormLeOne (τ m) ∧ PowerSeries.constantCoeff (τ m) = 0)
    (hrep : ∀ h, ψ (embeddingToClosure T h) = subst τ (T.Φ h)) (m : Fin n) (d : ℕ) :
    ‖PowerSeries.coeff d (τ m)‖ ≤ 2 * c₁ / (1 + c₁) := by
  classical
  have hpos : 0 < 1 + c₁ := by linarith
  have hR : 0 ≤ 2 * c₁ / (1 + c₁) := by positivity
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (hτ m).2, norm_zero]; exact hR
  set c₀ : ℝ := 2 / (1 + c₁) with hc₀
  have hc₀1 : 1 < c₀ := by rw [hc₀, lt_div_iff₀ hpos]; linarith
  have hZ : ConstantCoeffsZero τ := fun s => (hτ s).2
  obtain ⟨r, h, a, hb, hc⟩ := T.vc.gen d m c₀ hc₀1
  set G : MvPowerSeries (Fin n) Q := (∑ s, a s • T.Φ (h s)) - X m with hG
  have hGl : ∀ I : Fin n →₀ ℕ, I.degree < p ^ d → coeff I G = 0 := fun I hI => by
    rw [hG, map_sub, hc I (fun m' => lt_of_le_of_lt (apply_le_degree I m') hI), sub_self]
  have hod := orderAtLeast_subst_of_coeff_eq_zero hZ hGl
  have e : (subst τ G : PowerSeries Q) = (∑ s, a s • ψ (embeddingToClosure T (h s))) - τ m := by
    rw [hG, ← coe_substAlgHom hZ.hasSubst, map_sub, map_sum]
    simp only [map_smul, coe_substAlgHom, subst_X hZ.hasSubst, hrep]
  have h0 := hod d (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  rw [e, map_sub, sub_eq_zero, map_sum] at h0
  rw [← h0]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hR fun s _ => ?_
  rw [PowerSeries.coeff_smul, smul_eq_mul, norm_mul]
  calc ‖a s‖ * ‖PowerSeries.coeff d (ψ (embeddingToClosure T (h s)))‖ ≤ ‖a s‖ * (c₁ * ‖η (h s)‖) :=
        mul_le_mul_of_nonneg_left (hψL _ _ hd) (norm_nonneg _)
    _ = c₁ * (‖a s‖ * ‖η (h s)‖) := by ring
    _ ≤ c₁ * c₀ := mul_le_mul_of_nonneg_left (hb s) hc10
    _ = 2 * c₁ / (1 + c₁) := by rw [hc₀]; ring

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution
