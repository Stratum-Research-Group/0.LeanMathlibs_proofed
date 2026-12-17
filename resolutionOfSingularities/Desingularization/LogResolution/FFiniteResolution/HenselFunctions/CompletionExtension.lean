import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
open Filter Topology AdicCompletion

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.ExtensionToCompletion

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

def normLeIdeal {R : Type u} [CommRing R] (ρ : R →+* F) (h1 : ∀ z, ‖ρ z‖ ≤ 1) (θ : ℝ) (h0 : 0 ≤ θ) :
    Ideal R where
  carrier := {y | ‖ρ y‖ ≤ θ}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp [h0]
  smul_mem' := by
    intro c y hy
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at *
    calc ‖ρ c‖ * ‖ρ y‖ ≤ 1 * θ := mul_le_mul (h1 c) hy (norm_nonneg _) zero_le_one
      _ = θ := one_mul θ

lemma exists_norm_le_pow_of_mem_pow {R : Type u} [CommRing R] (J : Ideal R) (hJ : J.FG) (ρ : R →+* F) (h : IsAdmissible J ρ) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ n : ℕ, ∀ y ∈ J ^ n, ‖ρ y‖ ≤ θ ^ n := by
  classical
  obtain ⟨s, hs⟩ := hJ
  have hlt : (s.sup fun a => ‖ρ a‖₊) < 1 := by
    rw [Finset.sup_lt_iff zero_lt_one]
    intro b hb
    have hbJ : b ∈ J := by rw [← hs]; exact Ideal.subset_span hb
    have := h.2 b hbJ
    rw [← NNReal.coe_lt_coe, coe_nnnorm]
    simpa using this
  refine ⟨((s.sup fun a => ‖ρ a‖₊ : NNReal) : ℝ), NNReal.coe_nonneg _, by exact_mod_cast hlt, ?_⟩
  set θ : ℝ := ((s.sup fun a => ‖ρ a‖₊ : NNReal) : ℝ) with hθ
  have h0 : 0 ≤ θ := NNReal.coe_nonneg _
  have h1' : ∀ z, ‖ρ z‖ ≤ 1 := h.1
  have hJθ : J ≤ normLeIdeal ρ h1' θ h0 := by
    rw [← hs, Ideal.span_le]
    intro b hb
    show ‖ρ b‖ ≤ θ
    have : ‖ρ b‖₊ ≤ s.sup fun a => ‖ρ a‖₊ := Finset.le_sup (f := fun a => ‖ρ a‖₊) hb
    rw [hθ, ← coe_nnnorm]
    exact_mod_cast this
  intro n
  induction n with
  | zero => intro y _; simpa using h.1 y
  | succ n ih =>
    intro y hy
    rw [pow_succ] at hy
    have hle : J ^ n * J ≤ normLeIdeal ρ h1' (θ ^ (n + 1)) (pow_nonneg h0 _) := by
      rw [Ideal.mul_le]
      intro a ha b hb
      show ‖ρ (a * b)‖ ≤ θ ^ (n + 1)
      rw [map_mul, norm_mul, pow_succ]
      exact mul_le_mul (ih a ha) (hJθ hb) (norm_nonneg _) (pow_nonneg h0 _)
    exact hle hy

end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
variable {A : Type u} [CommRing A] (I : Ideal A)

lemma sub_succ_mem_pow (s : AdicCauchySequence I A) (n : ℕ) : s n - s (n + 1) ∈ I ^ n := by
  have := s.property (Nat.le_succ n)
  rw [SModEq.sub_mem] at this
  simpa using this

lemma cauchySeq_comp_of_isAdmissible (π : A →+* F) (hπ : IsAdmissible I π) (hfg : I.FG) (s : AdicCauchySequence I A) :
    CauchySeq (fun n => π (s n)) := by
  obtain ⟨θ, _, h1, hb⟩ := exists_norm_le_pow_of_mem_pow I hfg π hπ
  refine cauchySeq_of_le_geometric θ 1 h1 (fun n => ?_)
  rw [dist_eq_norm, ← map_sub, one_mul]
  exact hb n _ (sub_succ_mem_pow I s n)

noncomputable def extendToCompletionFun (π : A →+* F) (x : AdicCompletion I A) : F :=
  limUnder atTop (fun n => π ((Classical.choose (AdicCompletion.mk_surjective I A x)) n))

lemma tendsto_extendToCompletionFun_mk (π : A →+* F) (hπ : IsAdmissible I π) (hfg : I.FG) (s : AdicCauchySequence I A) :
    Tendsto (fun n => π (s n)) atTop (𝓝 (extendToCompletionFun I π (AdicCompletion.mk I A s))) := by
  set t := Classical.choose (AdicCompletion.mk_surjective I A (AdicCompletion.mk I A s)) with htdef
  have ht : AdicCompletion.mk I A t = AdicCompletion.mk I A s :=
    Classical.choose_spec (AdicCompletion.mk_surjective I A (AdicCompletion.mk I A s))
  have hlim : Tendsto (fun n => π (t n)) atTop (𝓝 (extendToCompletionFun I π (AdicCompletion.mk I A s))) :=
    (cauchySeq_comp_of_isAdmissible I π hπ hfg t).tendsto_limUnder
  obtain ⟨θ, h0, h1, hb⟩ := exists_norm_le_pow_of_mem_pow I hfg π hπ
  have hdiff : ∀ n, s n - t n ∈ I ^ n := by
    intro n
    have := congrArg (fun z : AdicCompletion I A => z.val n) ht.symm
    simp only [AdicCompletion.mk_apply_coe, Submodule.mkQ_apply] at this
    rw [Submodule.Quotient.eq] at this
    simpa using this
  have hsmall : Tendsto (fun n => π (s n) - π (t n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
    rw [← map_sub]
    exact hb n _ (hdiff n)
  have := hlim.add hsmall
  simpa using this

lemma mk_eq_mkAlgHom (s : AdicCauchySequence I A) :
    AdicCompletion.mk I A s = AdicCompletion.mkₐ I s := rfl

noncomputable def extendToCompletion (π : A →+* F) (hπ : IsAdmissible I π) (hfg : I.FG) : AdicCompletion I A →+* F where
  toFun := extendToCompletionFun I π
  map_one' := by
    have h := tendsto_extendToCompletionFun_mk I π hπ hfg 1
    rw [mk_eq_mkAlgHom, map_one] at h
    refine tendsto_nhds_unique h ?_
    simp only [AdicCompletion.one_apply, map_one]
    exact tendsto_const_nhds
  map_mul' := by
    intro x y
    obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I A x
    obtain ⟨t, rfl⟩ := AdicCompletion.mk_surjective I A y
    have h := tendsto_extendToCompletionFun_mk I π hπ hfg (s * t)
    rw [mk_eq_mkAlgHom, map_mul, ← mk_eq_mkAlgHom, ← mk_eq_mkAlgHom] at h
    refine tendsto_nhds_unique h ?_
    simp only [AdicCompletion.mul_apply, map_mul]
    exact (tendsto_extendToCompletionFun_mk I π hπ hfg s).mul (tendsto_extendToCompletionFun_mk I π hπ hfg t)
  map_zero' := by
    have h := tendsto_extendToCompletionFun_mk I π hπ hfg 0
    rw [_root_.map_zero] at h
    refine tendsto_nhds_unique h ?_
    simp only [AdicCompletion.AdicCauchySequence.zero_apply, _root_.map_zero]
    exact tendsto_const_nhds
  map_add' := by
    intro x y
    obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I A x
    obtain ⟨t, rfl⟩ := AdicCompletion.mk_surjective I A y
    have h := tendsto_extendToCompletionFun_mk I π hπ hfg (s + t)
    rw [_root_.map_add] at h
    refine tendsto_nhds_unique h ?_
    simp only [AdicCompletion.AdicCauchySequence.add_apply, _root_.map_add]
    exact (tendsto_extendToCompletionFun_mk I π hπ hfg s).add (tendsto_extendToCompletionFun_mk I π hπ hfg t)

lemma extendToCompletion_comp_algebraMap (π : A →+* F) (hπ : IsAdmissible I π) (hfg : I.FG) :
    (extendToCompletion I π hπ hfg).comp (algebraMap A (AdicCompletion I A)) = π := by
  ext a
  have e : algebraMap A (AdicCompletion I A) a =
      AdicCompletion.mk I A (algebraMap A (AdicCompletion.AdicCauchySequence I A) a) :=
    ((AdicCompletion.mkₐ I).commutes a).symm
  show extendToCompletionFun I π (algebraMap A (AdicCompletion I A) a) = π a
  rw [e]
  refine tendsto_nhds_unique (tendsto_extendToCompletionFun_mk I π hπ hfg _) ?_
  exact tendsto_const_nhds

lemma isCompletionExtension_extendToCompletion (π : A →+* F) (hπ : IsAdmissible I π) (hfg : I.FG) :
    IsCompletionExtension I π (extendToCompletion I π hπ hfg) := by
  refine ⟨extendToCompletion_comp_algebraMap I π hπ hfg, ?_, ?_⟩
  · intro x
    obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I A x
    exact le_of_tendsto' (tendsto_extendToCompletionFun_mk I π hπ hfg s).norm (fun n => hπ.1 _)
  · obtain ⟨θ, h0, h1, hb⟩ := exists_norm_le_pow_of_mem_pow I hfg π hπ
    have hle1 : ∀ x, ‖extendToCompletion I π hπ hfg x‖ ≤ 1 := by
      intro x
      obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I A x
      exact le_of_tendsto' (tendsto_extendToCompletionFun_mk I π hπ hfg s).norm (fun n => hπ.1 _)
    have hmap : I.map (algebraMap A (AdicCompletion I A)) ≤
        normLeIdeal (extendToCompletion I π hπ hfg) hle1 θ h0 := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      show ‖extendToCompletion I π hπ hfg (algebraMap A (AdicCompletion I A) a)‖ ≤ θ
      have := RingHom.congr_fun (extendToCompletion_comp_algebraMap I π hπ hfg) a
      rw [RingHom.comp_apply] at this
      rw [this]
      simpa using hb 1 a (by simpa using ha)
    intro y hy
    exact lt_of_le_of_lt (hmap hy) h1

lemma mk_sub_algebraMap_mem_map_pow (hfg : I.FG) (s : AdicCauchySequence I A) (n : ℕ) :
    AdicCompletion.mk I A s - algebraMap A (AdicCompletion I A) (s n) ∈
      (I.map (algebraMap A (AdicCompletion I A))) ^ n := by
  have hk : AdicCompletion.mk I A s - algebraMap A (AdicCompletion I A) (s n) ∈
      (I ^ n • ⊤ : Submodule A (AdicCompletion I A)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, map_sub, sub_eq_zero,
      AdicCompletion.algebraMap_apply, AdicCompletion.eval_of, AdicCompletion.eval_apply]
    simp
  rw [← Ideal.map_pow]
  refine Submodule.smul_induction_on hk ?_ ?_
  · intro a ha m _
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)
  · intro a b ha hb
    exact Ideal.add_mem _ ha hb

lemma eq_extendToCompletion_of_isCompletionExtension (π : A →+* F) (hπ : IsAdmissible I π) (hfg : I.FG) (π'' : AdicCompletion I A →+* F)
    (h : IsCompletionExtension I π π'') : π'' = extendToCompletion I π hπ hfg := by
  have hfgJ : (I.map (algebraMap A (AdicCompletion I A))).FG := hfg.map _
  obtain ⟨θ, h0, h1, hb⟩ := exists_norm_le_pow_of_mem_pow _ hfgJ π'' h.2
  ext x
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I A x
  have ht : Tendsto (fun n => π (s n)) atTop (𝓝 (π'' (AdicCompletion.mk I A s))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
    have e : π (s n) = π'' (algebraMap A (AdicCompletion I A) (s n)) :=
      (RingHom.congr_fun h.1 (s n)).symm
    rw [e, norm_sub_rev, ← map_sub]
    exact hb n _ (mk_sub_algebraMap_mem_map_pow I hfg s n)
  exact tendsto_nhds_unique ht (tendsto_extendToCompletionFun_mk I π hπ hfg s)

end

theorem existsUnique_isCompletionExtension {A F : Type u} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] (π : A →+* F)
    (hπ : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsAdmissible I π) : ∃! π' : AdicCompletion I A →+* F, Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsCompletionExtension I π π' :=
  ⟨extendToCompletion I π hπ (IsNoetherian.noetherian I), isCompletionExtension_extendToCompletion I π hπ _,
    fun π'' h => eq_extendToCompletion_of_isCompletionExtension I π hπ _ π'' h⟩

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.ExtensionToCompletion
