import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.SeparatingRadius
open IntermediateField Cardinal MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K L : IntermediateField k Ω} {m : ℕ} {z : Fin m → Ω}

theorem le_of_eq_adjoinTuple (hL : L = adjoinTuple K z) : K ≤ L := hL ▸ le_sup_left

theorem mem_of_eq_adjoinTuple (hL : L = adjoinTuple K z) (i : Fin m) : z i ∈ L :=
  hL ▸ (le_sup_right : adjoin k (Set.range z) ≤ _) (subset_adjoin _ _ ⟨i, rfl⟩)

noncomputable def aevalTuple (hL : L = adjoinTuple K z) : MvPolynomial (Fin m) K →ₐ[k] L :=
  aevalTower (inclusion (le_of_eq_adjoinTuple hL)) fun i => ⟨z i, mem_of_eq_adjoinTuple hL i⟩

theorem map_aevalTuple (hL : L = adjoinTuple K z) (P : L →ₐ[k] Ω) (F : MvPolynomial (Fin m) K) :
    P (aevalTuple hL F) = eval₂ (P.comp (inclusion (le_of_eq_adjoinTuple hL)) : K →+* Ω) (fun i => P ⟨z i, mem_of_eq_adjoinTuple hL i⟩) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [aevalTuple]
  | add F G hF hG => simp [hF, hG, eval₂_add]
  | mul_X F i hF => rw [map_mul, map_mul, hF, eval₂_mul]; simp [aevalTuple]

theorem coe_aevalTuple (hL : L = adjoinTuple K z) (F : MvPolynomial (Fin m) K) :
    (aevalTuple hL F : Ω) = eval₂ (K.val : K →+* Ω) z F :=
  map_aevalTuple hL L.val F

theorem exists_eq_aevalTuple_div (hL : L = adjoinTuple K z) (f : L) : ∃ F G, aevalTuple hL G ≠ 0 ∧ f = aevalTuple hL F / aevalTuple hL G := by
  have hf : (f : Ω) ∈ K ⊔ adjoin k (Set.range z) := hL ▸ f.2
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup (K := K) (S := Set.range z)] at hf
  obtain ⟨F, G, e⟩ := (IntermediateField.mem_adjoin_range_iff K z (f : Ω)).1 hf
  by_cases h : aevalTuple hL G = 0
  · have : aeval z G = 0 := by
      have := congrArg Subtype.val h
      rwa [coe_aevalTuple] at this
    exact ⟨0, 1, by simp, Subtype.ext (by simp [e, this])⟩
  · exact ⟨F, G, h, Subtype.ext (by push_cast; rw [coe_aevalTuple, coe_aevalTuple]; exact e)⟩

theorem algHom_ext_adjoinTuple (hL : L = adjoinTuple K z) {P Q : L →ₐ[k] Ω}
    (h1 : P.comp (inclusion (le_of_eq_adjoinTuple hL)) = Q.comp (inclusion (le_of_eq_adjoinTuple hL)))
    (h2 : ∀ i, P ⟨z i, mem_of_eq_adjoinTuple hL i⟩ = Q ⟨z i, mem_of_eq_adjoinTuple hL i⟩) : P = Q := by
  ext f
  obtain ⟨F, G, -, rfl⟩ := exists_eq_aevalTuple_div hL f
  rw [map_div₀, map_div₀, map_aevalTuple, map_aevalTuple, map_aevalTuple, map_aevalTuple, h1, funext h2]

theorem norm_coeff_mul_prod_pow_le_norm_eval₂ {rz : Fin m → ℝ≥0} (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val z rz) (F : MvPolynomial (Fin m) K)
    (d : Fin m →₀ ℕ) :
    ‖((F.coeff d : K) : Ω)‖ * ∏ i, (rz i : ℝ) ^ d i ≤ ‖eval₂ (K.val : K →+* Ω) z F‖ := by
  have := hG.2 F d
  rw [← NNReal.coe_le_coe] at this
  simpa [coe_normValuation] using this

theorem eval₂_sub_eval₂_eq_sum (P Q : K →+* Ω) (y : Fin m → Ω) (F : MvPolynomial (Fin m) K) :
    eval₂ Q y F - eval₂ P y F = ∑ d ∈ F.support, (Q (F.coeff d) - P (F.coeff d)) * ∏ i, y i ^ d i := by
  rw [eval₂_eq', eval₂_eq', ← Finset.sum_sub_distrib]; simp only [sub_mul]

theorem exists_extend_sameGraded (hL : L = adjoinTuple K z) {rz : Fin m → ℝ≥0} (hr : ∀ i, 0 < rz i)
    (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val z rz)
    (P : L →ₐ[k] Ω) (hP : PreservesValuation (normValuation Ω) P) (Q : K →ₐ[k] Ω) (h : Desingularization.AbsorbingWords.SameGraded (P.comp (inclusion (le_of_eq_adjoinTuple hL))) Q) :
    ∃ Q' : L →ₐ[k] Ω, Q'.comp (inclusion (le_of_eq_adjoinTuple hL)) = Q ∧
      (∀ i, Q' ⟨z i, mem_of_eq_adjoinTuple hL i⟩ = P ⟨z i, mem_of_eq_adjoinTuple hL i⟩) ∧ Desingularization.AbsorbingWords.SameGraded P Q' := by
  have hn : ∀ f : L, ‖P f‖ = ‖(f : Ω)‖ := fun f => congrArg NNReal.toReal (hP f)
  have hz : ∀ i, ‖P ⟨z i, mem_of_eq_adjoinTuple hL i⟩‖ = rz i :=
    fun i => (hn _).trans (congrArg NNReal.toReal (hG.1 i))
  have hpos : ∀ d : Fin m →₀ ℕ, 0 < ∏ i, (rz i : ℝ) ^ d i :=
    fun d => Finset.prod_pos fun i _ => pow_pos (hr i) _
  let ψ : MvPolynomial (Fin m) K →ₐ[k] Ω := aevalTower Q fun i => P ⟨z i, mem_of_eq_adjoinTuple hL i⟩
  have hψ : ∀ F, ψ F = eval₂ (Q : K →+* Ω) (fun i => P ⟨z i, mem_of_eq_adjoinTuple hL i⟩) F := fun _ => rfl
  have hi : ∀ F, F ≠ 0 → 0 < ‖(aevalTuple hL F : Ω)‖ := fun F hF => by
    obtain ⟨d, hd⟩ := ne_zero_iff.1 hF
    rw [coe_aevalTuple]
    exact (mul_pos (norm_pos_iff.2 fun e => hd (Subtype.ext e)) (hpos d)).trans_le (norm_coeff_mul_prod_pow_le_norm_eval₂ hG F d)
  have key : ∀ F, F ≠ 0 → ‖ψ F - P (aevalTuple hL F)‖ < ‖P (aevalTuple hL F)‖ := fun F hF => by
    rw [hn, hψ, map_aevalTuple, eval₂_sub_eval₂_eq_sum]
    refine norm_sum_lt _ _ (hi F hF) fun d hd => ?_
    rw [norm_mul, norm_prod, coe_aevalTuple]
    simp only [norm_pow, hz]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ (hpos d)) (norm_coeff_mul_prod_pow_le_norm_eval₂ hG F d)
    exact (h _ (mem_support_iff.1 hd)).trans_le (hn _).le
  letI : Algebra (MvPolynomial (Fin m) K) L := (aevalTuple hL).toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Fin m) K) L :=
    IsScalarTower.of_algebraMap_eq fun c => ((aevalTuple hL).commutes c).symm
  have hinj : Function.Injective (aevalTuple hL) := (injective_iff_map_eq_zero _).2 fun F e => by
    by_contra hF
    have := hi F hF
    rw [e] at this
    simp at this
  haveI : FaithfulSMul (MvPolynomial (Fin m) K) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : IsFractionRing (MvPolynomial (Fin m) K) L := IsFractionRing.of_field _ _ fun f => by
    obtain ⟨F, G, -, e⟩ := exists_eq_aevalTuple_div hL f
    exact ⟨F, G, e⟩
  have hψi : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun F e => by
    by_contra hF
    have := key F hF
    rw [e, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  have hl : ∀ F, IsFractionRing.liftAlgHom (K := L) hψi (aevalTuple hL F) = ψ F :=
    fun F => IsFractionRing.lift_algebraMap hψi F
  refine ⟨IsFractionRing.liftAlgHom hψi, AlgHom.ext fun f => ?_, fun i => ?_, fun f hf => ?_⟩
  · have := hl (C f); simpa [aevalTuple, ψ] using this
  · have := hl (X i); simpa [aevalTuple, ψ] using this
  · obtain ⟨F, G, hG0, rfl⟩ := exists_eq_aevalTuple_div hL f
    have hF : F ≠ 0 := fun e => hf (by rw [e, map_zero, zero_div])
    have hG' : G ≠ 0 := fun e => hG0 (by rw [e, map_zero])
    obtain ⟨θ, -, h1, h2, h3⟩ := exists_lt_one_le_mul_and_le_mul (Or.inl (key F hF)) (key G hG') (norm_nonneg _) (norm_nonneg _)
    have a : ∀ F, F ≠ 0 → P (aevalTuple hL F) ≠ 0 := fun F hF => by
      rw [← norm_pos_iff, hn]; exact hi F hF
    rw [map_div₀, map_div₀, hl, hl]
    exact (norm_div_sub_div_le h1 (a G hG') h2 h3).trans_lt
      ((mul_lt_iff_lt_one_left (norm_pos_iff.2 (div_ne_zero (a F hF) (a G hG')))).2 h1)

theorem isGaussTuple_comp_injective {n : ℕ} {y : Fin n → Ω} {ry : Fin n → ℝ≥0} (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val y ry)
    (e : Fin m → Fin n) (he : Function.Injective e) : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val (y ∘ e) (ry ∘ e) := by
  refine ⟨fun i => hG.1 (e i), fun F d => ?_⟩
  have := hG.2 (rename e F) (d.mapDomain e)
  rw [coeff_rename_mapDomain e he, eval₂_rename] at this
  refine le_of_eq_of_le ?_ this
  congr 1
  rw [← Finsupp.prod_fintype (d.mapDomain e) (fun i n => ry i ^ n) (fun _ => pow_zero _),
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

variable (C : ValuationChart (normValuation Ω) K) (j : Fin C.c) (r : ℝ≥0) (hL : L = adjoinTuple K z) (i₀ : Fin m)

noncomputable def restrictAdjoinToCenterRing (P : L →ₐ[k] Ω) : C.R →ₐ[k] Ω := restrictToCenterRing C (P.comp (inclusion (le_of_eq_adjoinTuple hL)))

def IsTranslateByCoord (P : L →ₐ[k] Ω) (s : Ω) (Q : L →ₐ[k] Ω) : Prop :=
  IsCenterRingShift C j (restrictAdjoinToCenterRing C hL P) (P ⟨z i₀, mem_of_eq_adjoinTuple hL i₀⟩ * s) r (restrictAdjoinToCenterRing C hL Q) ∧
    ∀ i, Q ⟨z i, mem_of_eq_adjoinTuple hL i⟩ = P ⟨z i, mem_of_eq_adjoinTuple hL i⟩

open Classical in
noncomputable def shiftAction (P : L →ₐ[k] Ω) (s : Ω) : L →ₐ[k] Ω :=
  if h : ∃ Q, IsTranslateByCoord C j r hL i₀ P s Q ∧ Desingularization.AbsorbingWords.SameGraded P Q then h.choose else P

theorem preservesValuation_comp_inclusion {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) :
    PreservesValuation (normValuation Ω) (P.comp (inclusion (le_of_eq_adjoinTuple hL))) := fun f => hP _

variable (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
  [PerfectField k]
  [CompleteSpace Ω] (hR : IsSeparatingRadius C j r) {rz : Fin m → ℝ≥0} (h0 : rz i₀ = r) (hr : ∀ i, 0 < rz i)
  (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val z rz)

include hG h0 in
theorem norm_coord_mul_le {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Ω} (hs : ‖s‖ ≤ 1) :
    ‖P ⟨z i₀, mem_of_eq_adjoinTuple hL i₀⟩ * s‖ ≤ r := by
  have : ‖P ⟨z i₀, mem_of_eq_adjoinTuple hL i₀⟩‖ = r :=
    congrArg NNReal.toReal ((hP _).trans ((hG.1 i₀).trans h0))
  rw [norm_mul, this]
  exact mul_le_of_le_one_right (NNReal.coe_nonneg r) hs

include p hk hR hG h0 in
theorem isTranslateByCoord_unique {P Q Q' : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Ω} (hs : ‖s‖ ≤ 1)
    (h : IsTranslateByCoord C j r hL i₀ P s Q) (h' : IsTranslateByCoord C j r hL i₀ P s Q') : Q = Q' := by
  have hr1 : (r : ℝ) < 1 := hR.2.1
  obtain ⟨Q₀, -, hu⟩ := exists_isCenterRingShift_unique p hk C j (restrictAdjoinToCenterRing C hL P) (isCentred_of_norm_eq C (norm_restrictToCenterRing_apply C (preservesValuation_comp_inclusion hL hP))) _
    ((norm_coord_mul_le r hL i₀ h0 hG hP hs).trans_lt hr1)
  exact algHom_ext_adjoinTuple hL (eq_of_restrictToCenterRing_eq C ((hu _ _ hr1 h.1).trans (hu _ _ hr1 h'.1).symm))
    fun i => (h.2 i).trans (h'.2 i).symm

include p hk hR hG h0 hr in
theorem isTranslateByCoord_shiftAction {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Ω} (hs : ‖s‖ ≤ 1) :
    IsTranslateByCoord C j r hL i₀ P s (shiftAction C j r hL i₀ P s) ∧ Desingularization.AbsorbingWords.SameGraded P (shiftAction C j r hL i₀ P s) := by
  have hb := norm_coord_mul_le r hL i₀ h0 hG hP hs
  have h : ∃ Q, IsTranslateByCoord C j r hL i₀ P s Q ∧ Desingularization.AbsorbingWords.SameGraded P Q := by
    obtain ⟨Q₀, ⟨⟨β, hβ, h1⟩, h2⟩, h3⟩ :=
      hR.2.2.1 _ _ (preservesValuation_comp_inclusion hL hP) (show ‖_‖₊ ≤ r from hb)
    obtain ⟨Q, rfl, e2, e3⟩ := exists_extend_sameGraded hL hr hG P hP Q₀ h3
    exact ⟨Q, ⟨(isCenterRingShift_norm_radius C j p hk (norm_restrictToCenterRing_apply C (preservesValuation_comp_inclusion hL hP)) (hb.trans_lt hR.2.1) hβ
      ⟨fun f => h1 (toField C f) f.2, fun i => h2 i _ rfl⟩).mono C j hb, e2⟩, e3⟩
  rw [shiftAction, dif_pos h]
  exact h.choose_spec

theorem IsTranslateByCoord.comp {P Q Q' : L →ₐ[k] Ω} {s t : Ω} (h : IsTranslateByCoord C j r hL i₀ P t Q)
    (h' : IsTranslateByCoord C j r hL i₀ Q s Q') : IsTranslateByCoord C j r hL i₀ P (s + t) Q' := by
  refine ⟨⟨fun f => (norm_sub_le_max_norm_sub _ _ _).trans (max_le (h'.1.1 f) (h.1.1 f)), fun i => ?_⟩,
    fun i => (h'.2 i).trans (h.2 i)⟩
  rw [h'.1.2, h.1.2, h.2]
  split_ifs <;> ring

theorem isTranslateByCoord_zero (P : L →ₐ[k] Ω) : IsTranslateByCoord C j r hL i₀ P 0 P :=
  ⟨⟨fun f => by simp, fun i => by simp⟩, fun _ => rfl⟩

theorem IsTranslateByCoord.map {P Q : L →ₐ[k] Ω} {s : Ω} (h : IsTranslateByCoord C j r hL i₀ P s Q) (J : Ω →ₐ[k] Ω)
    (hJ : ∀ x, ‖J x‖ = ‖x‖) : IsTranslateByCoord C j r hL i₀ (J.comp P) (J s) (J.comp Q) := by
  refine ⟨⟨fun f => ?_, fun i => ?_⟩, fun i => congrArg J (h.2 i)⟩
  · have := h.1.1 f
    rw [← hJ, map_sub] at this
    exact this
  · have := congrArg J (h.1.2 i)
    rw [map_add] at this
    refine this.trans ?_
    congr 1
    split_ifs <;> simp

theorem preservesValuation_of_sameGraded {P Q : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) (h : Desingularization.AbsorbingWords.SameGraded P Q) : PreservesValuation (normValuation Ω) Q := fun f =>
  NNReal.eq ((h.norm_eq f).trans (congrArg NNReal.toReal (hP f)))

end Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
