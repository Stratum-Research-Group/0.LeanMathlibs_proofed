import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CoefficientMovingAutomorphism
open Set

open MvPolynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

variable {k K E F : Type*} [Field k] [Field K] [Algebra k K] [NormedField E] [Algebra k E]
  [NormedField F] [Algebra k F] {N : ℕ}

theorem eval₂_eq_sum (Q : K →ₐ[k] E) (a : Fin N → E) (f : MvPolynomial (Fin N) K) :
    eval₂ (Q : K →+* E) a f = ∑ m ∈ f.support, Q (f.coeff m) * ∏ i, a i ^ m i :=
  eval₂_eq' _ _ _

theorem norm_prod_pow_le_one {a : Fin N → E} (ha : ∀ j, ‖a j‖ ≤ 1) (m : Fin N →₀ ℕ) :
    ‖∏ i, a i ^ m i‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (ha i)

theorem norm_eval₂_le [IsUltrametricDist E] {Q : K →ₐ[k] E} {a : Fin N → E} (ha : ∀ j, ‖a j‖ ≤ 1)
    {f : MvPolynomial (Fin N) K} {r : ℝ} (hr : 0 ≤ r) (h : ∀ m, ‖Q (f.coeff m)‖ ≤ r) :
    ‖eval₂ (Q : K →+* E) a f‖ ≤ r := by
  rw [eval₂_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun m _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_prod_pow_le_one ha m)).trans (h m)

theorem norm_eval₂_le_of_isGaussPoint [IsUltrametricDist E] {Q : K →ₐ[k] E} {a : Fin N → E} {Q' : K →ₐ[k] F}
    {a' : Fin N → F} (ha : ∀ j, ‖a j‖ ≤ 1) (h' : IsGaussPoint Q' a') (hn : ∀ f, ‖Q' f‖ = ‖Q f‖)
    (f : MvPolynomial (Fin N) K) :
    ‖eval₂ (Q : K →+* E) a f‖ ≤ ‖eval₂ (Q' : K →+* F) a' f‖ :=
  norm_eval₂_le ha (norm_nonneg _) fun m => (hn _).symm.trans_le (h'.2 f m)

theorem injective_eval₂Hom_of_isGaussPoint {Q : K →ₐ[k] E} {a : Fin N → E} (h : IsGaussPoint Q a) :
    Function.Injective (eval₂Hom (Q : K →+* E) a) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext m
  have := h.2 f m
  rw [show eval₂ (Q : K →+* E) a f = 0 from hf] at this
  simpa using this

theorem exists_coeff_ne_zero_norm_le (Q : K →ₐ[k] E) {f : MvPolynomial (Fin N) K} (hf : f ≠ 0) :
    ∃ m, f.coeff m ≠ 0 ∧ ∀ m', ‖Q (f.coeff m')‖ ≤ ‖Q (f.coeff m)‖ := by
  obtain ⟨m, hm, h⟩ := f.support.exists_max_image (fun m => ‖Q (f.coeff m)‖) (support_nonempty.2 hf)
  refine ⟨m, mem_support_iff.1 hm, fun m' => ?_⟩
  by_cases h' : m' ∈ f.support
  · exact h m' h'
  · simp [notMem_support_iff.1 h']

theorem map_eval₂ (j : E →ₐ[k] F) (Q : K →ₐ[k] E) (a : Fin N → E) (f : MvPolynomial (Fin N) K) :
    j (eval₂ (Q : K →+* E) a f) = eval₂ ((j.comp Q : K →ₐ[k] F) : K →+* F) (fun i => j (a i)) f := by
  simp [eval₂_eq_sum]

theorem isGaussPoint_comp {j : E →ₐ[k] F} (hj : ∀ x, ‖j x‖ = ‖x‖) {Q : K →ₐ[k] E} {a : Fin N → E}
    (h : IsGaussPoint Q a) : IsGaussPoint (j.comp Q) fun i => j (a i) :=
  ⟨fun i => (hj _).trans_le (h.1 i), fun f m => by
    rw [← map_eval₂, hj]
    exact (hj _).trans_le (h.2 f m)⟩

theorem exists_eq_eval₂_div_eval₂ {Q : K →ₐ[k] E} {a : Fin N → E} {x : E}
    (hx : x ∈ IntermediateField.adjoin k (range Q ∪ range a)) :
    ∃ f g : MvPolynomial (Fin N) K, x = eval₂ (Q : K →+* E) a f / eval₂ (Q : K →+* E) a g := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  have : Algebra.adjoin k (range Q ∪ range a) ≤ (aevalTower Q a).range := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨C f, aevalTower_C _ _ _⟩
    · exact ⟨X i, aevalTower_X _ _ _⟩
  obtain ⟨f, rfl⟩ := this hr
  obtain ⟨g, rfl⟩ := this hs
  exact ⟨f, g, rfl⟩

variable {v : AbsoluteValue K ℝ}

theorem exists_isometric_algHom_of_isGaussPoint [IsUltrametricDist E] [IsUltrametricDist F] [CompleteSpace F] (T : GaussPointFamily k E v N)
    {Q : K →ₐ[k] F} {a' : Fin N → F} (hQ : ∀ f, ‖Q f‖ = v f) (h : IsGaussPoint Q a') :
    ∃ j : E →ₐ[k] F, (∀ x, ‖j x‖ = ‖x‖) ∧ (∀ f, j (T.ι f) = Q f) ∧ ∀ i, j (T.a i) = a' i := by
  let R := MvPolynomial (Fin N) K
  let α : FractionRing R →+* E := IsFractionRing.lift (injective_eval₂Hom_of_isGaussPoint T.gauss)
  let β : FractionRing R →+* F := IsFractionRing.lift (injective_eval₂Hom_of_isGaussPoint h)
  have hα : ∀ p, α (algebraMap R _ p) = eval₂ (T.ι : K →+* E) T.a p :=
    IsFractionRing.lift_algebraMap (injective_eval₂Hom_of_isGaussPoint T.gauss)
  have hβ : ∀ p, β (algebraMap R _ p) = eval₂ (Q : K →+* F) a' p :=
    IsFractionRing.lift_algebraMap (injective_eval₂Hom_of_isGaussPoint h)
  have hn : ∀ p : R, ‖eval₂ (Q : K →+* F) a' p‖ = ‖eval₂ (T.ι : K →+* E) T.a p‖ := fun p =>
    le_antisymm (norm_eval₂_le_of_isGaussPoint h.1 T.gauss (fun f => by rw [hQ, T.norm_ι]) p)
      (norm_eval₂_le_of_isGaussPoint T.gauss.1 h (fun f => by rw [hQ, T.norm_ι]) p)
  have hαβ : ∀ z, ‖β z‖ = ‖α z‖ := fun z => by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    rw [map_div₀, map_div₀, hα, hα, hβ, hβ, norm_div, norm_div, hn, hn]
  let e : FractionRing R ≃+* α.fieldRange :=
    RingEquiv.ofBijective α.rangeRestrictField α.rangeRestrictField_bijective
  let σ : α.fieldRange →+* F := β.comp e.symm.toRingHom
  have hσ : ∀ z, σ (e z) = β z := fun z => congrArg β (e.symm_apply_apply z)
  have hσn : ∀ x, ‖σ x‖ = ‖(x : E)‖ := fun x => by
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [hσ, hαβ]
    rfl
  have hu : UniformContinuous σ := (AddMonoidHomClass.isometry_of_norm σ hσn).uniformContinuous
  have hi : IsUniformInducing α.fieldRange.subtype := isUniformEmbedding_subtype_val.isUniformInducing
  have hd : DenseRange α.fieldRange.subtype := by
    refine T.dense.mono fun x hx => ?_
    obtain ⟨f, g, rfl⟩ := exists_eq_eval₂_div_eval₂ hx
    exact ⟨e (algebraMap R _ f / algebraMap R _ g), by rw [← hα, ← hα, ← map_div₀ α]; rfl⟩
  let j : E →+* F := IsDenseInducing.extendRingHom hi hd hu
  have hj : ∀ x : α.fieldRange, j x = σ x := fun x =>
    (hi.isDenseInducing hd).extend_eq hu.continuous x
  have hc : Continuous j := (uniformContinuous_uniformly_extend hi hd hu).continuous
  have hp : ∀ p : R, j (eval₂ (T.ι : K →+* E) T.a p) = eval₂ (Q : K →+* F) a' p := fun p => by
    rw [← hα, ← hβ, ← hσ, ← hj]
    rfl
  have h1 : ∀ f, j (T.ι f) = Q f := fun f => by simpa [R] using hp (C f)
  refine ⟨⟨j, fun c => ?_⟩, fun x => ?_, h1, fun i => by simpa [R] using hp (X i)⟩
  · change j _ = _
    rw [← T.ι.commutes, h1, Q.commutes]
  · refine hd.induction_on (p := fun x => ‖j x‖ = ‖x‖) x
      (isClosed_eq hc.norm continuous_norm) fun y => ?_
    exact (congrArg norm (hj y)).trans (hσn y)

theorem norm_sub_le_of_norm_sub_le_on_generators [IsUltrametricDist F] (T : GaussPointFamily k E v N) {j₁ j₂ : E →ₐ[k] F}
    (h₁ : ∀ x, ‖j₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖j₂ x‖ = ‖x‖) {θ : ℝ} (hθ : 0 ≤ θ)
    (hι : ∀ f, ‖j₂ (T.ι f) - j₁ (T.ι f)‖ ≤ θ * ‖T.ι f‖)
    (ha : ∀ i, ‖j₂ (T.a i) - j₁ (T.a i)‖ ≤ θ) (x : E) : ‖j₂ x - j₁ x‖ ≤ θ * ‖x‖ := by
  let S : Submonoid E :=
    { carrier := {x | ‖j₂ x - j₁ x‖ ≤ θ * ‖x‖}
      one_mem' := by simpa using hθ
      mul_mem' := fun {x y} hx hy => by
        change ‖_‖ ≤ _ at hx hy ⊢
        rw [map_mul, map_mul, norm_mul]
        refine (norm_sub_le_max _ (j₂ x * j₁ y) _).trans (max_le ?_ ?_)
        · rw [← mul_sub, norm_mul, h₂, mul_left_comm]
          exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
        · rw [← sub_mul, norm_mul, h₁, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg _) }
  have hinv : ∀ x ∈ S, x⁻¹ ∈ S := fun x hx => by
    change ‖_‖ ≤ _ at hx ⊢
    by_cases h0 : x = 0
    · simp [h0]
    have hp : 0 < ‖x‖ := norm_pos_iff.2 h0
    rw [map_inv₀, map_inv₀, inv_sub_inv (by simpa using h0) (by simpa using h0), norm_div, norm_mul,
      h₁, h₂, norm_sub_rev, norm_inv, div_le_iff₀ (mul_pos hp hp), mul_assoc,
      inv_mul_cancel_left₀ hp.ne']
    exact hx
  have hai : ∀ i, T.a i ∈ S := fun i => by
    have := T.gauss.2 (X i) (Finsupp.single i 1)
    rw [coeff_X_same, map_one, norm_one, eval₂_X] at this
    exact (ha i).trans (le_mul_of_one_le_right hθ this)
  have hp : ∀ f, eval₂ (T.ι : K →+* E) T.a f ∈ S := fun f => by
    change ‖_‖ ≤ _
    have h := T.gauss.2 f
    generalize ‖eval₂ (T.ι : K →+* E) T.a f‖ = r at h
    rw [eval₂_eq_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hθ ((norm_nonneg _).trans (h 0))) fun m _ => ?_
    refine (S.mul_mem (hι (f.coeff m)) (prod_mem fun i _ => pow_mem (hai i) (m i))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hθ
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_prod_pow_le_one T.gauss.1 m)).trans (h m)
  have c₁ : Continuous j₁ := (AddMonoidHomClass.isometry_of_norm j₁ h₁).continuous
  have c₂ : Continuous j₂ := (AddMonoidHomClass.isometry_of_norm j₂ h₂).continuous
  refine T.dense.induction (P := fun x => ‖j₂ x - j₁ x‖ ≤ θ * ‖x‖) (fun y hy => ?_)
    (isClosed_le (c₂.sub c₁).norm (continuous_const.mul continuous_norm)) x
  obtain ⟨f, g, rfl⟩ := exists_eq_eval₂_div_eval₂ hy
  rw [div_eq_mul_inv]
  exact S.mul_mem (hp f) (hinv _ (hp g))

theorem exists_norm_mul_eval₂_sub_eval₂_lt_one [IsUltrametricDist E] (T : GaussPointFamily k E v N) {x : E} (hx : ‖x‖ = 1) :
    ∃ f g : MvPolynomial (Fin N) K, (∀ m, ‖T.ι (f.coeff m)‖ ≤ 1) ∧ (∀ m, ‖T.ι (g.coeff m)‖ ≤ 1) ∧
      ‖eval₂ (T.ι : K →+* E) T.a g‖ = 1 ∧
      ‖x * eval₂ (T.ι : K →+* E) T.a g - eval₂ (T.ι : K →+* E) T.a f‖ < 1 := by
  obtain ⟨y, hy, hd⟩ := T.dense.exists_dist_lt x one_pos
  obtain ⟨f, g, rfl⟩ := exists_eq_eval₂_div_eval₂ hy
  rw [dist_eq_norm] at hd
  have h1 := norm_eq_of_norm_sub_lt (b := x) (by rw [norm_sub_rev, hx]; exact hd)
  have hg : g ≠ 0 := by
    rintro rfl
    simp [hx] at h1
  obtain ⟨m, hm, h⟩ := exists_coeff_ne_zero_norm_le T.ι hg
  have h2 : ‖eval₂ (T.ι : K →+* E) T.a g‖ = ‖T.ι (g.coeff m)‖ :=
    le_antisymm (norm_eval₂_le T.gauss.1 (norm_nonneg _) h) (T.gauss.2 g m)
  have hp : 0 < ‖T.ι (g.coeff m)‖ := by simpa using hm
  rw [norm_div, hx, h2, div_eq_one_iff_eq hp.ne'] at h1
  have h3 : ∀ p : MvPolynomial (Fin N) K, ‖eval₂ (T.ι : K →+* E) T.a p‖ = ‖T.ι (g.coeff m)‖ →
      ‖eval₂ (T.ι : K →+* E) T.a (C (g.coeff m)⁻¹ * p)‖ = 1 := fun p hp' => by
    rw [eval₂_mul, eval₂_C, norm_mul, hp', map_inv₀, norm_inv]
    exact inv_mul_cancel₀ hp.ne'
  refine ⟨C (g.coeff m)⁻¹ * f, C (g.coeff m)⁻¹ * g, fun m' => (T.gauss.2 _ m').trans (h3 f h1).le,
    fun m' => (T.gauss.2 _ m').trans (h3 g h2).le, h3 g h2, ?_⟩
  have hg0 : eval₂ (T.ι : K →+* E) T.a g ≠ 0 := norm_pos_iff.1 (h2 ▸ hp)
  rw [← mul_one ‖x - _‖, ← h3 g h2, ← norm_mul] at hd
  convert hd using 2
  · simp only [eval₂_mul]
    field_simp
  · exact (h3 g h2).symm

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
