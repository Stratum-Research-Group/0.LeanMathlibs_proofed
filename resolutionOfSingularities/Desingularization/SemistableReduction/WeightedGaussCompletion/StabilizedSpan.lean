import Desingularization.SemistableReduction.WeightedGaussCompletion.MonomialExpansion
import Desingularization.SemistableReduction.WeightedGaussCompletion.IntegralRootNorm
universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
open TensorProduct MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

theorem isPBasis_comp_equiv {p : ℕ} {κ : Type u} [Field κ] {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] [DecidableEq σ'] (e : σ' ≃ σ) (u : σ → κ) (hu : IsPBasis p u) : IsPBasis p (u ∘ e) := by
  let E : (σ' → Fin p) ≃ (σ → Fin p) := Equiv.arrowCongr e (Equiv.refl _)
  have hprod : ∀ J : σ' → Fin p, ∏ s', (u ∘ e) s' ^ (J s' : ℕ) = ∏ s, u s ^ ((E J) s : ℕ) := by
    intro J
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun s' _ => ?_
    simp [E, Equiv.arrowCongr_apply]
  have hsum : ∀ a : (σ → Fin p) → κ,
      ∑ J : σ' → Fin p, (∏ s', (u ∘ e) s' ^ (J s' : ℕ)) * (a ∘ E) J ^ p =
        ∑ I, (∏ s, u s ^ (I s : ℕ)) * a I ^ p := by
    intro a
    rw [← Equiv.sum_comp E]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hprod]; rfl
  intro x
  obtain ⟨a, ha, huniq⟩ := hu x
  refine ⟨a ∘ E, ?_, fun b hb => ?_⟩
  · show x = _
    rw [hsum]; exact ha
  · have h1 : (b ∘ E.symm) ∘ E = b := by ext J; simp
    have := huniq (b ∘ E.symm) (by show x = _; rw [← hsum, h1]; exact hb)
    rw [← this, h1]

theorem linearSubst_comp {R : Type u} [CommRing R] {m : ℕ} (g h : Matrix (Fin m) (Fin m) R) :
    (linearSubst g).comp (linearSubst h) = linearSubst (h * g) := by
  apply MvPolynomial.algHom_ext
  intro a
  simp only [linearSubst, AlgHom.comp_apply, aeval_X, map_sum, map_mul, aeval_C, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [algebraMap_eq, map_mul]; ring

theorem linearSubst_one {R : Type u} [CommRing R] {m : ℕ} : linearSubst (1 : Matrix (Fin m) (Fin m) R) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro a
  simp [linearSubst, Matrix.one_apply]

theorem comap_le_of_le_comap_ringEquiv {S : Type u} [CommRing S] [IsNoetherianRing S] (ψ : S ≃+* S) (I : Ideal S)
    (h : I ≤ I.comap ψ.toRingHom) : I.comap ψ.toRingHom ≤ I := by
  set φ : S →+* S := ψ.toRingHom
  have hstep : ∀ n : ℕ, I.comap (φ ^ n) ≤ I.comap (φ ^ (n + 1)) := by
    intro n y hy
    rw [Ideal.mem_comap] at hy ⊢
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply]
    exact h hy
  let f : ℕ →o Ideal S := ⟨fun n => I.comap (φ ^ n), monotone_nat_of_le_succ hstep⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
  have hsurj : ∀ k : ℕ, Function.Surjective (φ ^ k) := by
    intro k
    induction k with
    | zero => exact Function.surjective_id
    | succ k ih =>
      rw [pow_succ, RingHom.mul_def, RingHom.coe_comp]; exact ih.comp ψ.surjective
  intro y hy
  rw [Ideal.mem_comap] at hy
  obtain ⟨z, rfl⟩ := hsurj n y
  have h1 : z ∈ f (n + 1) := by
    show z ∈ I.comap (φ ^ (n + 1))
    rw [Ideal.mem_comap, pow_succ', RingHom.mul_def, RingHom.comp_apply]; exact hy
  rw [← hn (n + 1) (Nat.le_succ n)] at h1
  exact h1

theorem det_eq_one_of_isUnitriangular {R : Type u} [CommRing R] {m : ℕ} (g : Matrix (Fin m) (Fin m) R) (hg : IsUnitriangular g) :
    g.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular g (fun i j hij => hg.2 i j hij)]
  simp [hg.1]

section
variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [IsAlgClosed κ] [CharP κ p]
  {M : Type u} [NormedField M] [IsUltrametricDist M] [IsAlgClosed M] [Algebra κ M] (hR : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.IsTrivialNormWithResidueField κ M)
  {L : Type u} [Field L] [Algebra κ L] (k₁ : IntermediateField κ L)
  [IsDomain (M ⊗[κ] k₁)] [IsDomain (M ⊗[κ] L)]

theorem eq_zero_of_norm_rightEmbedding_lt_one {A : Type u} [Field A] [Algebra κ A] [IsDomain (M ⊗[κ] A)] {c : A}
    (h : ‖Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR c‖ < 1) : c = 0 := by
  by_contra hc; rw [Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_rightToGaussField_of_ne_zero hR hc] at h; exact lt_irrefl _ h

set_option maxHeartbeats 1000000 in
theorem norm_le_one_of_root_of_stabilized_span (hUnitriangularNormLeOneOfWound : UnitriangularNormLeOneOfWound.{u} p) (hvals : ∀ r : ℝ, 0 < r → ∃ y : M, ‖y‖ = r)
    {j m : ℕ} (u : Fin j → k₁) (J : Set (MvPolynomial (Fin m) k₁)) (hu : IsPBasis p u) (hJ : BoundedTotalDegree J)
    (hwd : IsWound J) (x : Fin m → L)
    (A' : Matrix (Fin m) (Fin m) (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField k₁ hR)) (hUT : IsUnitriangular A')
    (hst : (spanMap (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR) J).map (linearSubst A').toLinearMap = spanMap (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR) J)
    (hrel : ∀ R : MvPolynomial (Fin m) k₁, aeval x R = 0 →
      eval₂ ((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR).comp k₁.val.toRingHom) (fun a => ∑ l, fractionFieldMap hR k₁.val (A' a l) * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (x l)) R = 0)
    (n : ℕ) (f : ℕ → MvPolynomial (Fin m) k₁) (hfn : aeval x (f n) ≠ 0) (W : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField L hR)
    (hW : ∑ k ∈ Finset.range (n + 1),
      eval₂ ((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR).comp k₁.val.toRingHom) (fun a => ∑ l, fractionFieldMap hR k₁.val (A' a l) * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (x l)) (f k) *
        W ^ k = 0) :
    ‖W‖ ≤ 1 := by
  classical
  have : CharP k₁ p := charP_of_injective_algebraMap (algebraMap κ k₁).injective p
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hvalsE : ∀ ρ : ℝ, 0 ≤ ρ → ∃ y : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField k₁ hR, ‖y‖ = ρ ∧ ∀ e : ℕ, ∃ z, z ^ p ^ e = y := by
    intro ρ hρ
    rcases hρ.lt_or_eq with hρ | rfl
    · obtain ⟨y, hy⟩ := hvals ρ hρ
      refine ⟨Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR y, by rw [Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_leftToGaussField]; exact hy, fun e => ?_⟩
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y (pow_pos (Nat.pos_of_ne_zero hp0) e)
      exact ⟨Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR z, by rw [← map_pow, hz]⟩
    · exact ⟨0, norm_zero, fun e => ⟨0, zero_pow (pow_ne_zero _ hp0)⟩⟩
  have hκp : ∀ c : κ, ∃ c', c' ^ p = c := fun c => IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hp0)
  have hMp : ∀ c : M, ∃ c', c' ^ p = c := fun c => IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hp0)
  have hu' : IsPBasis p (Sum.elim u (Fin.elim0 : Fin 0 → k₁)) := by
    have h := isPBasis_comp_equiv (p := p) (Equiv.sumEmpty (Fin j) (Fin 0)) u hu
    convert h using 1
    ext s; cases s with
    | inl s => rfl
    | inr s => exact s.elim0
  have hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun s => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (u s)) (Fin.elim0 : Fin 0 → Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField k₁ hR)) := by
    have h := isOrthogonalPBasis_rightEmbedding hR hκp hMp _ hu'
    convert h using 1
    ext s; cases s with
    | inl s => rfl
    | inr s => exact s.elim0
  have hint := hUnitriangularNormLeOneOfWound k₁ j m u J hu hJ hwd (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField k₁ hR) hvalsE (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR) (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR) 0 Fin.elim0
    (fun c hc => ⟨Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_rightToGaussField_of_ne_zero hR hc, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_rightToGaussField_of_ne_zero hR hc⟩) hopb A' hUT hst
  have hres : ∀ a l, ∃ c : k₁, ‖A' a l - Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR c‖ < 1 := fun a l => exists_norm_sub_rightEmbedding_lt_one hR _ (hint a l)
  choose Ab hAb using hres
  have hAbUT : IsUnitriangular Ab := by
    refine ⟨fun a => ?_, fun a l hal => ?_⟩
    · have h := hAb a a
      rw [hUT.1 a] at h
      have : (1 : k₁) - Ab a a = 0 := eq_zero_of_norm_rightEmbedding_lt_one hR (by rwa [RingHom.map_sub, map_one])
      exact (sub_eq_zero.mp this).symm
    · have h := hAb a l
      rw [hUT.2 a l hal, zero_sub, norm_neg] at h
      exact eq_zero_of_norm_rightEmbedding_lt_one hR h
  set φ : k₁ →+* Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField L hR := (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR).comp k₁.val.toRingHom with hφdef
  have hφ : ∀ c, ‖φ c‖ ≤ 1 := fun c => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_rightToGaussField_le hR _
  set yv : Fin m → Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField L hR := fun a => ∑ l, fractionFieldMap hR k₁.val (A' a l) * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (x l) with hyvdef
  set xb : Fin m → L := fun a => ∑ l, (Ab a l : L) * x l with hxbdef
  set zv : Fin m → Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField L hR := fun a => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (xb a) with hzvdef
  have hy : ∀ a, ‖yv a‖ ≤ 1 := fun a =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun l _ => by
      rw [norm_mul, norm_fractionFieldMap]; exact mul_le_one₀ (hint a l) (norm_nonneg _) (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_rightToGaussField_le hR _))
  have hz : ∀ a, ‖zv a‖ ≤ 1 := fun a => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_rightToGaussField_le hR _
  have hyz : ∀ a, ‖yv a - zv a‖ < 1 := by
    intro a
    have : yv a - zv a = ∑ l, fractionFieldMap hR k₁.val (A' a l - Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (Ab a l)) * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (x l) := by
      simp only [hyvdef, hzvdef, hxbdef, map_sum, map_mul, map_sub, fractionFieldMap_rightEmbedding, ← Finset.sum_sub_distrib,
        sub_mul]
      rfl
    rw [this]
    exact Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_sum_lt_one _ _ fun l _ => by
      rw [norm_mul, norm_fractionFieldMap]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_rightToGaussField_le hR _)).trans_lt (hAb a l)
  have hzR : ∀ R : MvPolynomial (Fin m) k₁, eval₂ φ zv R = Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (aeval xb R) := by
    intro R
    rw [aeval_def, MvPolynomial.eval₂_comp_left]
    rfl
  have hker : ∀ R : MvPolynomial (Fin m) k₁, aeval x R = 0 → aeval xb R = 0 := by
    intro R hR0
    have h1 := (norm_eval₂_sub_lt_one_of_norm_sub_lt_one φ hφ yv zv hy hz hyz R).2.2
    rw [hrel R hR0, zero_sub, norm_neg, hzR] at h1
    exact eq_zero_of_norm_rightEmbedding_lt_one hR h1
  let Am : Matrix (Fin m) (Fin m) k₁ := Ab
  have hdet : IsUnit Am.det := by rw [det_eq_one_of_isUnitriangular Am hAbUT]; exact isUnit_one
  let ψ : MvPolynomial (Fin m) k₁ ≃ₐ[k₁] MvPolynomial (Fin m) k₁ :=
    AlgEquiv.ofAlgHom (linearSubst Am) (linearSubst Am⁻¹)
      (by rw [linearSubst_comp, Matrix.nonsing_inv_mul _ hdet, linearSubst_one])
      (by rw [linearSubst_comp, Matrix.mul_nonsing_inv _ hdet, linearSubst_one])
  have hcomp : ∀ R : MvPolynomial (Fin m) k₁, aeval x (linearSubst Am R) = aeval xb R := by
    intro R
    have : (aeval x).comp (linearSubst Am) = aeval xb := by
      apply MvPolynomial.algHom_ext; intro a
      simp [linearSubst, hxbdef]
      rfl
    exact congrArg (fun φ => φ R) this
  set I := RingHom.ker (MvPolynomial.aeval (R := k₁) x).toRingHom
  have hle : I ≤ I.comap ψ.toRingEquiv.toRingHom := by
    intro R hMemKer
    rw [Ideal.mem_comap, RingHom.mem_ker]
    rw [RingHom.mem_ker] at hMemKer
    show aeval x (linearSubst Am R) = 0
    rw [hcomp]; exact hker R hMemKer
  have hge := comap_le_of_le_comap_ringEquiv ψ.toRingEquiv I hle
  have hxb : aeval xb (f n) ≠ 0 := by
    intro h0
    apply hfn
    have : f n ∈ I.comap ψ.toRingEquiv.toRingHom := by
      rw [Ideal.mem_comap, RingHom.mem_ker]
      show aeval x (linearSubst Am (f n)) = 0
      rw [hcomp]; exact h0
    exact hge this
  have hc : ∀ k, k ≤ n → ‖eval₂ φ yv (f k)‖ ≤ 1 := fun k _ => (norm_eval₂_sub_lt_one_of_norm_sub_lt_one φ hφ yv zv hy hz hyz (f k)).1
  have hcn : ‖eval₂ φ yv (f n)‖ = 1 := by
    have h1 := (norm_eval₂_sub_lt_one_of_norm_sub_lt_one φ hφ yv zv hy hz hyz (f n)).2.2
    have h2 : ‖eval₂ φ zv (f n)‖ = 1 := by rw [hzR]; exact Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_rightToGaussField_of_ne_zero hR hxb
    have : eval₂ φ yv (f n) = eval₂ φ zv (f n) + (eval₂ φ yv (f n) - eval₂ φ zv (f n)) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h2]; exact h1.ne'), h2]
    exact max_eq_left h1.le
  exact norm_le_one_of_root_of_norm_leading_eq_one n (fun k => eval₂ φ yv (f k)) W hc hcn hW
end

end Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
