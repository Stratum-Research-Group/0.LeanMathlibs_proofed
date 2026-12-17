import Desingularization.HahnEmbedding.ResidueAutomorphism

open Set

namespace Desingularization.AbsorbingWords.GaussPointIsometries
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.FixingPairSubgroups Desingularization.AbsorbingWords.HahnSeriesApproximation

variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]

def twistByCoeff (c : ℝ → κ) (x : RealHahnSeries κ) : RealHahnSeries κ :=
  RealHahnSeries.mk (fun γ => c γ * x.coeff γ) (x.isWF_support_coeff.mono fun γ hγ e => hγ (by simp [e]))

theorem twistByCoeff_coeff (c : ℝ → κ) (x : RealHahnSeries κ) (γ : ℝ) : (twistByCoeff c x).coeff γ = c γ * x.coeff γ := rfl

theorem twistByCoeff_mul {c : ℝ → κ} (hc : ∀ a b, c (a + b) = c a * c b) (h : ∀ a, c a ≠ 0)
    (x y : RealHahnSeries κ) : twistByCoeff c (x * y) = twistByCoeff c x * twistByCoeff c y := by
  refine RealHahnSeries.ext fun γ => ?_
  have hs : ∀ x : RealHahnSeries κ, (twistByCoeff c x).toHahnSeries.support = x.toHahnSeries.support := fun x => by
    ext δ
    change c δ * x.coeff δ ≠ 0 ↔ x.coeff δ ≠ 0
    simp [h]
  have h1 := HahnSeries.coeff_mul (x := x.toHahnSeries) (y := y.toHahnSeries) (a := γ)
  have h2 := HahnSeries.coeff_mul (x := (twistByCoeff c x).toHahnSeries) (y := (twistByCoeff c y).toHahnSeries) (a := γ)
  change c γ * (x.toHahnSeries * y.toHahnSeries).coeff γ = ((twistByCoeff c x).toHahnSeries * (twistByCoeff c y).toHahnSeries).coeff γ
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr (by congr 1 <;> simp [hs]) fun ij hij => ?_
  have h3 : ij.1 + ij.2 = γ := (Finset.mem_antidiagonal.1 hij).2.2
  change _ = (c ij.1 * x.toHahnSeries.coeff ij.1) * (c ij.2 * y.toHahnSeries.coeff ij.2)
  rw [← h3, hc]
  ring

theorem exists_isometricAut_coeff_eq_mul {c : ℝ → κ} (h0 : c 0 = 1) (hc : ∀ a b, c (a + b) = c a * c b) :
    ∃ g : isometricAut k (RealHahnSeries κ), ∀ x γ, ((g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) x).coeff γ = c γ * x.coeff γ := by
  have h1 : ∀ a, c (-a) * c a = 1 := fun a => by rw [← hc, neg_add_cancel, h0]
  have h : ∀ a, c a ≠ 0 := fun a => right_ne_zero_of_mul_eq_one (h1 a)
  let e : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ :=
    { toFun := twistByCoeff c
      invFun := twistByCoeff fun γ => c (-γ)
      left_inv := fun x => RealHahnSeries.ext fun γ => by
        rw [twistByCoeff_coeff, twistByCoeff_coeff, ← mul_assoc, h1, one_mul]
      right_inv := fun x => RealHahnSeries.ext fun γ => by
        rw [twistByCoeff_coeff, twistByCoeff_coeff, ← mul_assoc, mul_comm (c γ), h1, one_mul]
      map_mul' := twistByCoeff_mul hc h
      map_add' := fun x y => RealHahnSeries.ext fun γ => by simp only [twistByCoeff_coeff, RealHahnSeries.coeff_add, mul_add]
      commutes' := fun a => RealHahnSeries.ext fun γ => by
        rw [twistByCoeff_coeff, RealHahnSeries.algebraMap_eq_C]
        by_cases hγ : γ = 0
        · rw [hγ, h0, one_mul]
        · rw [RealHahnSeries.coeff_C_of_ne_zero hγ, mul_zero] }
  refine ⟨⟨e, fun x => le_antisymm (RealHahnSeries.norm_le_norm_of_support_subset fun γ hγ => ?_)
    (RealHahnSeries.norm_le_norm_of_support_subset fun γ hγ => ?_)⟩, fun _ _ => rfl⟩
  · change c γ * x.coeff γ = 0
    rw [hγ, mul_zero]
  · exact (mul_eq_zero.1 hγ).resolve_left (h γ)

theorem exists_multiplicative_map_real_comp_eq [IsAlgClosed κ] {A : Type*} [CommGroup A] (φ : Additive A →+ ℝ)
    (ψ : A →* κˣ) (h : ∀ a, φ (Additive.ofMul a) = 0 → ψ a = 1) :
    ∃ c : ℝ → κ, c 0 = 1 ∧ (∀ a b, c (a + b) = c a * c b) ∧
      ∀ a, c (φ (Additive.ofMul a)) = ψ a := by
  let : DivisibleBy (Additive κˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn x => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : κ) (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn] at hz
      exact x.toMul.ne_zero hz.symm
    exact ⟨Additive.ofMul (Units.mk0 z hz0), Additive.toMul.injective (Units.ext (by simpa using hz))⟩
  let : DivisibleBy (Additive κˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨χ, hχ⟩ := (Module.Baer.of_divisible (Additive κˣ)).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift φ) (QuotientAddGroup.kerLift_injective φ)
    (QuotientAddGroup.lift φ.ker ψ.toAdditive fun a ha => congrArg Additive.ofMul (h a.toMul ha))
  refine ⟨fun γ => ((χ γ).toMul : κˣ), by simp, fun a b => by simp, fun a => ?_⟩
  have := DFunLike.congr_fun hχ (QuotientAddGroup.mk (Additive.ofMul a))
  exact congrArg (fun z : Additive κˣ => ((z.toMul : κˣ) : κ)) this

theorem order_eq_of_norm_eq {x y : RealHahnSeries κ} (hx : x ≠ 0) (h : ‖y‖ = ‖x‖) : y.order = x.order := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h.symm)
  rw [RealHahnSeries.norm_of_ne_zero hx, RealHahnSeries.norm_of_ne_zero hy] at h
  exact neg_injective (Real.exp_injective h)

theorem coeff_order_mul {x y : RealHahnSeries κ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).coeff (x * y).order = x.coeff x.order * y.coeff y.order := by
  rw [RealHahnSeries.order_mul hx hy]
  have := HahnSeries.coeff_mul_order_add_order x.toHahnSeries y.toHahnSeries
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq] at this
  exact this

noncomputable def leadingCoeffHom (Q : K →ₐ[k] RealHahnSeries κ) : Kˣ →* κˣ :=
  MonoidHom.mk' (fun f => Units.mk0 ((Q f).coeff (Q f).order) (RealHahnSeries.coeff_order_ne_zero (by simp)))
    fun f g => Units.ext (by
      simp only [Units.val_mul, map_mul, Units.val_mk0]
      exact coeff_order_mul (by simp) (by simp))

theorem exists_residueAut_eq_one_sameGraded_comp [IsAlgClosed κ] {P Q : K →ₐ[k] RealHahnSeries κ} (hn : ∀ f, ‖Q f‖ = ‖P f‖)
    (hr : ∀ f, ‖P f‖ ≤ 1 → (Q f).coeff 0 = (P f).coeff 0) :
    ∃ g : isometricAut k (RealHahnSeries κ), residueAut g = 1 ∧
      SameGraded (((g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) : RealHahnSeries κ →ₐ[k] RealHahnSeries κ).comp P) Q := by
  let φ : Additive Kˣ →+ ℝ := AddMonoidHom.mk' (fun f => (P (f.toMul : Kˣ)).order) fun f g => by
    simp only [toMul_add, Units.val_mul, map_mul]
    exact RealHahnSeries.order_mul (by simp) (by simp)
  have ho : ∀ f : Kˣ, (Q f).order = (P f).order := fun f => order_eq_of_norm_eq (by simp) (hn f)
  obtain ⟨c, h0, hc, h⟩ := exists_multiplicative_map_real_comp_eq φ (leadingCoeffHom Q / leadingCoeffHom P) fun f hf => by
    have h1 : (P f).order = 0 := hf
    rw [MonoidHom.div_apply, div_eq_one]
    refine Units.ext ?_
    change (Q f).coeff (Q f).order = (P f).coeff (P f).order
    rw [ho, h1]
    exact hr f (by rw [RealHahnSeries.norm_of_ne_zero (by simp), h1]; simp)
  obtain ⟨g, hg⟩ := exists_isometricAut_coeff_eq_mul (k := k) h0 hc
  refine ⟨g, AlgEquiv.ext fun a => by rw [residueAut_apply, hg, h0, one_mul, RealHahnSeries.coeff_C_zero]; rfl,
    fun f hf => ?_⟩
  change ‖Q f - (g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) (P f)‖ < ‖(g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) (P f)‖
  have hP : P f ≠ 0 := by simpa using hf
  rw [isometricAut.norm_apply, RealHahnSeries.norm_of_ne_zero hP, RealHahnSeries.norm_lt_exp_neg_iff]
  intro δ hδ
  have h2 : (Q f).order = (P f).order := ho (Units.mk0 f hf)
  rw [RealHahnSeries.coeff_sub, hg]
  rcases hδ.lt_or_eq with hδ | rfl
  · rw [RealHahnSeries.coeff_eq_zero_of_lt_order hδ, RealHahnSeries.coeff_eq_zero_of_lt_order (h2 ▸ hδ), mul_zero, sub_zero]
  · have h3 := h (Units.mk0 f hf)
    rw [MonoidHom.div_apply, Units.val_div_eq_div_val] at h3
    change c (P f).order = (Q f).coeff (Q f).order / (P f).coeff (P f).order at h3
    rw [h3, div_mul_cancel₀ _ (RealHahnSeries.coeff_order_ne_zero hP), h2, sub_self]

theorem exists_grTrivialAut_smul_embeddingClass_eq [IsAlgClosed κ] {P Q : K →ₐ[k] RealHahnSeries κ} (h : SameGraded P Q) :
    ∃ g : isometricAut k (RealHahnSeries κ), (g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) ∈ grTrivialAut k (RealHahnSeries κ) ∧ g • embeddingClass P = embeddingClass Q := by
  have : IsAlgClosed (RealHahnSeries κ) := hahnSeriesIsAlgClosed κ
  obtain ⟨g, h1, h2⟩ := exists_grTrivialAut_smul_basePoint_eq (hahnSeriesSphericallyComplete κ) (P := P) ⟨embeddingClass Q, embeddingClass_mem_sameGradedClasses_iff.2 h⟩
  exact ⟨g, h1, congrArg Subtype.val h2⟩

theorem exists_isometricAut_smul_embeddingClass_eq [IsAlgClosed κ] {P Q : K →ₐ[k] RealHahnSeries κ} (hn : ∀ f, ‖Q f‖ = ‖P f‖)
    (τ : κ ≃ₐ[k] κ) (hr : ∀ f, ‖P f‖ ≤ 1 → (Q f).coeff 0 = τ ((P f).coeff 0)) :
    ∃ g : isometricAut k (RealHahnSeries κ), g • embeddingClass P = embeddingClass Q ∧ residueAut g = τ := by
  obtain ⟨g, h1, h2⟩ := exists_residueAut_eq_one_sameGraded_comp
    (P := ((RealHahnSeries.coeffAutHom k τ : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) : RealHahnSeries κ →ₐ[k] RealHahnSeries κ).comp P) (Q := Q)
    (fun f => (hn f).trans (isometricAut.norm_apply (RealHahnSeries.coeffAutHom k τ) (P f)).symm)
    (fun f hf => hr f ((isometricAut.norm_apply (RealHahnSeries.coeffAutHom k τ) (P f)).symm.trans_le hf))
  obtain ⟨u, h3, h4⟩ := exists_grTrivialAut_smul_embeddingClass_eq h2
  refine ⟨u * (g * RealHahnSeries.coeffAutHom k τ), by rw [mul_smul, mul_smul]; exact h4, ?_⟩
  rw [map_mul, map_mul, residueAut_eq_one_of_mem_grTrivialAut h3, h1, one_mul, one_mul]
  exact AlgEquiv.ext (residueAut_coeffAutHom τ)

theorem exists_algEquiv_coeff_zero_eq [IsAlgClosed κ] {P Q : K →ₐ[k] RealHahnSeries κ} (hn : ∀ f, ‖Q f‖ = ‖P f‖)
    (hP : (algebraicMatroid k κ).IsRkFinite (residueIntermediateField P)) :
    ∃ τ : κ ≃ₐ[k] κ, ∀ f, ‖P f‖ ≤ 1 → (Q f).coeff 0 = τ ((P f).coeff 0) := by
  have hw : ∀ x : residueIntermediateField P, ∃ c : κ, ∀ f, ‖P f‖ ≤ 1 → (x : κ) = (P f).coeff 0 → c = (Q f).coeff 0 := by
    rintro ⟨_, f, hf, rfl⟩
    refine ⟨_, fun g hg e => coeff_zero_eq_of_norm_sub_lt_one (x := Q f) ?_⟩
    rw [← map_sub, hn, map_sub]
    exact norm_sub_lt_one_of_coeff_zero_eq hf hg e
  choose s hs using hw
  have ha : ∀ a, s (algebraMap k _ a) = algebraMap k κ a := fun a => by
    rw [hs _ (algebraMap k K a), Q.commutes, RealHahnSeries.algebraMap_eq_C, RealHahnSeries.coeff_C_zero]
    · rw [P.commutes, RealHahnSeries.algebraMap_eq_C]
      exact RealHahnSeries.norm_C_le_one _
    · rw [P.commutes, RealHahnSeries.algebraMap_eq_C, RealHahnSeries.coeff_C_zero]
      rfl
  let σ : residueIntermediateField P →ₐ[k] κ :=
    { toFun := s
      map_one' := by simpa using ha 1
      map_zero' := by simpa using ha 0
      commutes' := ha
      map_mul' := fun x y => by
        obtain ⟨f, hf, e⟩ := x.2
        obtain ⟨g, hg, e'⟩ := y.2
        rw [hs x f hf e, hs y g hg e', hs (x * y) (f * g), map_mul, coeff_zero_mul] <;>
          simp only [hn, hf, hg, map_mul]
        · exact (valuationRing κ).mul_mem hf hg
        · rw [coeff_zero_mul hf hg, ← e, ← e']
          rfl
      map_add' := fun x y => by
        obtain ⟨f, hf, e⟩ := x.2
        obtain ⟨g, hg, e'⟩ := y.2
        rw [hs x f hf e, hs y g hg e', hs (x + y) (f + g), map_add, RealHahnSeries.coeff_add] <;>
          simp only [map_add]
        · exact (valuationRing κ).add_mem hf hg
        · rw [RealHahnSeries.coeff_add, ← e, ← e']
          rfl }
  obtain ⟨τ, hτ⟩ := exists_algEquiv_comp_eq (trdeg_finite_of_isRkFinite (residueIntermediateField P).val Subtype.val_injective
    (by rwa [show range (residueIntermediateField P).val = residueIntermediateField P from Subtype.range_coe])) (residueIntermediateField P).val σ
    Subtype.val_injective (σ : residueIntermediateField P →+* κ).injective
  exact ⟨τ, fun f hf => ((hτ ⟨_, f, hf, rfl⟩).trans (hs _ f hf rfl)).symm⟩

end Desingularization.AbsorbingWords.GaussPointIsometries
