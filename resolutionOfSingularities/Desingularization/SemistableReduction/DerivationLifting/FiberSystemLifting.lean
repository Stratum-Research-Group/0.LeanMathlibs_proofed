import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.DerivationLifting.CoefficientEmbeddingSeries
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseCoordinateDerivation

theorem fiberSystemLifts_of_tangentSystemIsFiberSystem {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hCL : IntegralDisplacementAlongContraction k p) (hVC : VirtualCoordinatesAreUniversalPolydiscFibers k p) : ExistsLiftToDiscOfContractive k p := by
  intro K P _ _ _ _ _ v η n t s j hj hη hF hsj Y W Z m Ψ hΨ
  classical
  have hQp : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  have hfib := (hVC K P n η Y.T.Φ Y.T.vc).1 t hF.sep
  have hΨb : IsContractivePolydiscMap (⊥ : IntermediateField k K) (Z.E.i.comp η) Ψ :=
    ⟨hΨ.const, hΨ.contr, fun b hb => hΨ.cst b ((bot_le : (⊥ : IntermediateField k K) ≤ adjoinInitial k t j) hb)⟩
  obtain ⟨τ, hτ0, hτ⟩ := hfib.univ Z.E.Q Z.E.i Z.E.iso (Fin m) Ψ hΨb
  set s0 := lastInitialCoord t hj with hs0
  set lamQ : Z.E.Q := Z.E.i (W.lam : P) with hlamQ
  set dsp : MvPowerSeries (Fin m) Z.E.Q := lamQ⁻¹ • (Ψ s0 - C (Z.E.i (η s0))) with hdsp
  set l : Fin n ⊕ Fin 1 → MvPowerSeries (Fin m) Z.E.Q := Sum.elim τ fun _ => dsp with hl
  have hc0 : ∀ h, constantCoeff (Ψ h) = Z.E.i (η h) := fun h => hΨ.const h
  have hdsp0 : constantCoeff dsp = 0 := by
    rw [hdsp, smul_eq_C_mul, map_mul, map_sub, hc0]; simp
  have hl0 : ∀ a, constantCoeff (l a) = 0 := by
    rintro (b | b)
    · exact (hτ0 b).2
    · exact hdsp0
  have hL : HasSubst l := hasSubst_of_constantCoeff_zero hl0
  have hsM : s0 ∈ Y.S.M := Y.S.base_mem ⟨Fin.castLE hj (Fin.last j), by simp⟩
  have hint : CoeffsNormLeOne dsp := by
    have hctr : IsContractivePolydiscMap ((adjoinInitial k t j).comap Y.S.M.val) ((Z.E.i.comp η).comp Y.S.M.val)
        (Ψ.comp Y.S.M.val) :=
      ⟨fun h => hΨ.const h, fun h I => hΨ.contr h I,
        fun b hb => hΨ.cst b hb⟩
    have := hCL K P v η n t s j hj hη hF hsj Y W Z.E (Fin m) (Ψ.comp Y.S.M.val) ⟨s0, hsM⟩ rfl hctr
    have e : normalizedDisplacement (Ψ.comp Y.S.M.val) ⟨s0, hsM⟩ (Z.E.i (W.lam : P)) = dsp := by
      simp only [normalizedDisplacement, AlgHom.comp_apply, IntermediateField.val_mk]
      rw [hc0]
    rwa [e] at this
  have hP2 : ∀ (h : K) (x : Z.N), (x : Z.E.Q) = Z.E.i (η h) → subst l (Z.taylor x) = Ψ h := by
    intro h x hx
    rw [subst_taylor_eq_subst_map_tangent Z l hl0 h x hx, hτ h]; rfl
  refine ⟨l, fun a => ?_, hP2, ?_, fun a => rfl⟩
  · rcases a with b | b
    · exact hτ0 b
    · exact ⟨hint, hdsp0⟩
  let R : Z.N →+* MvPowerSeries (Fin m) Z.E.Q := (substAlgHom hL).toRingHom.comp Z.taylor
  have hR : ∀ x, R x = subst l (Z.taylor x) := fun x => by
    simp only [R, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
  have hRc : ∀ x, constantCoeff (R x) = x := fun x => by rw [hR, constantCoeff_subst_of_constantCoeff_eq_zero hl0, Z.constantCoeff_taylor]
  let κN : Y.T.K' →+* Z.N := Z.κ.codRestrict Z.N (coeffEmbedding_mem_seriesField Z)
  have hκN : ∀ g, (κN g : Z.E.Q) = Z.κ g := fun g => rfl
  have hlam0 : lamQ ≠ 0 := by
    intro h0
    have h1 := Z.E.iso (W.lam : P)
    rw [← hlamQ, h0, norm_zero] at h1
    exact W.lam_mem.2 (Subtype.ext (norm_eq_zero.1 h1.symm))
  have hRlam : ∀ c : Z.N, (c : Z.E.Q) = lamQ → R c = C lamQ := by
    intro c hc
    have hroot : ∀ N : ℕ, ∃ y ∈ Y.T.P₀, y ^ p ^ N = (W.lam : P) := by
      intro N
      induction N with
      | zero => exact ⟨_, W.lam_mem.1, by simp⟩
      | succ N ih =>
        obtain ⟨y, hy, hyN⟩ := ih
        obtain ⟨z, hz, hzp⟩ := Y.T.P₀_perf y hy
        exact ⟨z, hz, by rw [pow_succ', pow_mul, hzp, hyN]⟩
    rw [eq_C_constantCoeff_of_forall_exists_pow_eq p R c (fun N => ?_), hRc, hc]
    obtain ⟨y, hy, hyN⟩ := hroot N
    refine ⟨⟨Z.E.i y, coeffField_le_seriesField Z (embedding_coe_ambientField_mem Z ⟨y, Y.T.le₂ (Y.T.le₁ hy)⟩)⟩, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow]
    show Z.E.i y ^ p ^ N = (c : Z.E.Q)
    rw [← map_pow, hyN, hc]
  have hRb : R Z.b₀ = C (Z.b₀ : Z.E.Q) + dsp := by
    rw [hR, ← Z.ε_eq.2 0, Z.taylor_ambientCoords, ← coe_substAlgHom hL, map_add, coe_substAlgHom, subst_C,
      subst_X hL]
    rfl
  have ht : ∀ a, (R.comp κN) (baseParameters Y a) =
      ((C : Z.E.Q →+* MvPowerSeries (Fin m) Z.E.Q).comp Z.κ) (baseParameters Y a) := by
    intro a
    simp only [RingHom.comp_apply]
    by_cases ha : (a : ℕ) < j
    · have hB : t (Fin.castLE hj a) ∈ adjoinInitial k t j :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj a, by simpa using ha, rfl⟩
      have hk := coeffEmbedding_eq_embedding_of_flowHom_eq_C Z (baseParameters Y a) (W.apply_base_eq_C (baseParameters Y a) _ hB rfl)
      rw [hR, hP2 (t (Fin.castLE hj a)) (κN (baseParameters Y a)) (by rw [hκN, hk]; rfl), hΨ.cst _ hB, hk]
      rfl
    · have hal : a = Fin.last j := Fin.ext (by simp; omega)
      subst hal
      have hk := coeffEmbedding_eq_sub_slope_mul_of_eq_lastInitialCoord Z (baseParameters Y (Fin.last j)) rfl
      have htt : ((baseParameters Y (Fin.last j) : Y.T.K') : P) = η s0 := rfl
      rw [htt] at hk
      set e : Z.N := ⟨Z.E.i (η s0), coeffField_le_seriesField Z (embedding_coe_ambientField_mem Z ⟨η s0, Y.T.L_le s0⟩)⟩ with he
      set c : Z.N := ⟨lamQ, coeffField_le_seriesField Z (embedding_coe_coeffField_mem Z W.lam)⟩ with hc
      have hsplit : κN (baseParameters Y (Fin.last j)) = e - c * Z.b₀ := Subtype.ext (by rw [hκN, hk]; rfl)
      rw [hsplit, map_sub, map_mul, hR e, hP2 s0 e rfl, hRlam c rfl, hRb, hk, hdsp, smul_eq_C_mul]
      have hinv : (C lamQ : MvPowerSeries (Fin m) Z.E.Q) * C lamQ⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hlam0, map_one]
      rw [map_sub (C : Z.E.Q →+* MvPowerSeries (Fin m) Z.E.Q), map_mul C]
      linear_combination (-(Ψ s0 - C (Z.E.i (η s0)))) * hinv
  have key := ringHom_ext_of_det_ne_zero p Z.κ Y.T.u Y.T.opb.1 (baseParameters Y) (derivMatrix Y) (det_derivMatrix_ne_zero hVC hF.sep Y)
    (fun D hD a => apply_baseParameters_eq_sum_derivMatrix Y Z.κ D hD a) (R.comp κN) ((C : Z.E.Q →+* _).comp Z.κ)
    (fun x => hRc _) (fun x => by simp) ht
  intro g x hx
  have hxe : x = κN g := Subtype.ext hx
  rw [← hR, hxe]
  have := congrArg (fun φ : Y.T.K' →+* MvPowerSeries (Fin m) Z.E.Q => φ g) key
  simpa [hκN] using this
end Desingularization.SemistableReduction.ArtinSchreierDiscs
