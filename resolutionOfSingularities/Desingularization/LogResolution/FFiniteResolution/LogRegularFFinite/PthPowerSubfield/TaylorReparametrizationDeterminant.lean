import Desingularization.LogResolution.LogChartAlgebra.TaylorReparametrizationJacobian
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization

open MvPowerSeries Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem derivation_eq_zero_of_det_ne_zero {r c d : ℕ} {e : Fin r → Kˣ} {y : Fin c → K} {W : Fin d → K}
    (hker : ∀ D : Derivation k K K, (∀ i, D (e i : K) = 0) → (∀ i, D (y i) = 0) → (∀ i, D (W i) = 0) → D = 0)
    {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K}
    (hτ : IsTaylorMap (k := k) e y W 1 τ) {r' c' d' : ℕ} (e' : Fin r' → Kˣ) (y' : Fin c' → K) (W' : Fin d' → K)
    (h : (Fin r ⊕ Fin c ⊕ Fin d) ≃ (Fin r' ⊕ Fin c' ⊕ Fin d'))
    (hdet : Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (h.symm l) 1) (taylorReparametrization τ e' y' W' i)) ≠ 0)
    (D : Derivation k K K) (he' : ∀ j, D (e' j) = 0) (hy' : ∀ j, D (y' j) = 0) (hW' : ∀ j, D (W' j) = 0) :
    D = 0 := by
  classical
  set δ := linearCoeffDerivation τ hτ.1 with hδ
  let cv : (Fin r ⊕ Fin c ⊕ Fin d) → K :=
    Sum.elim (fun i => D (e i) / e i) (Sum.elim (fun i => D (y i)) (fun i => D (W i)))
  let D₂ : Derivation k K K := ∑ m, cv m • δ m
  have hsum : ∀ (s : Finset (Fin r ⊕ Fin c ⊕ Fin d)) (f : _ → Derivation k K K) (x : K),
      (∑ m ∈ s, f m) x = ∑ m ∈ s, f m x := by
    intro s f x
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Derivation.add_apply, ih]
  have hD₂ : ∀ x, D₂ x = ∑ m, cv m * δ m x := fun x => by
    rw [hsum]; rfl
  have hE : D - D₂ = 0 := by
    refine hker _ (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · rw [Derivation.sub_apply, hD₂, Finset.sum_eq_single (Sum.inl i)]
      · rw [linearCoeffDerivation_apply_inl hτ, if_pos rfl]; simp [cv, div_mul_cancel₀ _ (e i).ne_zero]
      · intro m _ hm; rw [linearCoeffDerivation_apply_inl hτ, if_neg hm, mul_zero]
      · simp
    · rw [Derivation.sub_apply, hD₂, Finset.sum_eq_single (Sum.inr (Sum.inl i))]
      · rw [linearCoeffDerivation_apply_inr_inl hτ, if_pos rfl]; simp [cv]
      · intro m _ hm; rw [linearCoeffDerivation_apply_inr_inl hτ, if_neg hm, mul_zero]
      · simp
    · rw [Derivation.sub_apply, hD₂, Finset.sum_eq_single (Sum.inr (Sum.inr i))]
      · rw [linearCoeffDerivation_apply_inr_inr hτ, if_pos rfl]; simp [cv]
      · intro m _ hm; rw [linearCoeffDerivation_apply_inr_inr hτ, if_neg hm, mul_zero]
      · simp
  have hDD : ∀ x, D x = ∑ m, cv m * δ m x := fun x => by
    rw [← hD₂]; exact sub_eq_zero.1 (congrArg (fun E : Derivation k K K => E x) hE)
  have hrow : ∀ i, ∑ m, coeff (Finsupp.single m 1) (taylorReparametrization τ e' y' W' i) * cv m = 0 := by
    rintro (j | j | j)
    · have := hDD (e' j); rw [he' j] at this
      have h2 : ∀ m, coeff (Finsupp.single m 1) (taylorReparametrization τ e' y' W' (Sum.inl j)) = δ m (e' j) * (e' j : K)⁻¹ := by
        intro m
        simp [taylorReparametrization, coeff_mul_C, coeff_one, δ, linearCoeffDerivation]
      simp only [h2]
      rw [show (∑ m, δ m (e' j) * (e' j : K)⁻¹ * cv m) = (e' j : K)⁻¹ * ∑ m, cv m * δ m (e' j) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring), ← this, mul_zero]
    · have := hDD (y' j); rw [hy' j] at this
      have h2 : ∀ m, coeff (Finsupp.single m 1) (taylorReparametrization τ e' y' W' (Sum.inr (Sum.inl j))) = δ m (y' j) := by
        intro m
        simp [taylorReparametrization, coeff_C, δ, linearCoeffDerivation]
      simp only [h2]
      rw [this]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    · have := hDD (W' j); rw [hW' j] at this
      have h2 : ∀ m, coeff (Finsupp.single m 1) (taylorReparametrization τ e' y' W' (Sum.inr (Sum.inr j))) = δ m (W' j) := by
        intro m
        simp [taylorReparametrization, coeff_C, δ, linearCoeffDerivation]
      simp only [h2]
      rw [this]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hmul : Matrix.mulVec (Matrix.of fun i l => coeff (Finsupp.single (h.symm l) 1) (taylorReparametrization τ e' y' W' i)) (cv ∘ h.symm) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply]
    rw [← hrow i]
    exact Fintype.sum_equiv h.symm _ _ (fun _ => rfl)
  have hc := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  have hcv : ∀ m, cv m = 0 := fun m => by
    have := congrFun hc (h m); simpa using this
  refine hker D (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · have := hcv (Sum.inl i); simp only [cv, Sum.elim_inl, div_eq_zero_iff] at this
    exact this.resolve_right (e i).ne_zero
  · simpa [cv] using hcv (Sum.inr (Sum.inl i))
  · simpa [cv] using hcv (Sum.inr (Sum.inr i))

theorem coeffsIn_localizationAt_of_coeffsIn (A : Subalgebra k K) (P : Ideal A) [P.IsPrime] {σ : Type}
    (τ : K →+* MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hA : ∀ f ∈ A, CoeffsIn (A : Set K) (τ f)) : ∀ f ∈ Desingularization.LogRegularModels.localizationAt A P, CoeffsIn (Desingularization.LogRegularModels.localizationAt A P : Set K) (τ f) := by
  have hle : A ≤ Desingularization.LogRegularModels.localizationAt A P := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  intro f hf
  unfold Desingularization.LogRegularModels.localizationAt at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact coeffsIn_mono hle (hA x hx)
    · have hb0 : (b : K) ≠ 0 := by
        intro h0; apply hb
        have : b = 0 := Subtype.ext h0
        rw [this]; exact P.zero_mem
      refine coeffsIn_of_mul_eq_one (Desingularization.LogRegularModels.localizationAt A P) (F := τ b) (coeffsIn_mono hle (hA b b.2)) ?_ ?_
      · rw [h0]; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
      · rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
  | algebraMap c => exact coeffsIn_mono hle (hA _ (A.algebraMap_mem c))
  | add x y _ _ hx hy => rw [map_add]; intro d; rw [map_add]; exact Subalgebra.add_mem _ (hx d) (hy d)
  | mul x y _ _ hx hy => rw [map_mul]; exact coeffsIn_mul _ hx hy

theorem isUnitIn_det_taylorReparametrization {r c d : ℕ} {e : Fin r → Kˣ} {y : Fin c → K} {W : Fin d → K}
    {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K}
    (hτ : IsTaylorMap (k := k) e y W 1 τ) (R : Subalgebra k K) {r' s c' d' : ℕ} (b : Fin r' → Fin r → ℤ)
    (g : Fin s → Fin r → ℤ) (Pinv : Matrix (Fin r) (Fin r' ⊕ Fin s) ℤ) (eb : Fin r ≃ Fin r' ⊕ Fin s)
    (hP : (Matrix.of fun ρ i => Sum.elim b g ρ i) * Pinv = 1) (hv : ∀ l, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e (g l)))
    (y' : Fin c' → K) (W' : Fin d' → K) (Jz : Matrix (Fin c' ⊕ Fin d') (Fin s ⊕ Fin c ⊕ Fin d) K)
    (hJy : ∀ D : Derivation k K K, ∀ j, D (y' j) =
      ∑ t, Jz (Sum.inl j) t * D (Sum.elim (fun l => laurentMonomial e (g l)) (Sum.elim y W) t))
    (hJW : ∀ D : Derivation k K K, ∀ j, D (W' j) =
      ∑ t, Jz (Sum.inr j) t * D (Sum.elim (fun l => laurentMonomial e (g l)) (Sum.elim y W) t))
    (hz : (Fin s ⊕ Fin c ⊕ Fin d) ≃ (Fin c' ⊕ Fin d'))
    (hJ : Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Jz.submatrix id hz.symm))) :
    Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single
      ((((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr eb.symm (Equiv.refl (Fin c ⊕ Fin d)))).symm.trans
        (Equiv.sumCongr (Equiv.refl (Fin r')) hz.symm).symm).symm l) 1)
      (taylorReparametrization τ (fun j => ∏ i, e i ^ b j i) y' W' i))) := by
  classical
  set z : (Fin s ⊕ Fin c ⊕ Fin d) → K := Sum.elim (fun l => laurentMonomial e (g l)) (Sum.elim y W) with hzdef
  set δ := linearCoeffDerivation τ hτ.1
  let X : Matrix (Fin r' ⊕ (Fin c' ⊕ Fin d')) (Fin r' ⊕ (Fin s ⊕ Fin c ⊕ Fin d)) K := Matrix.fromBlocks 1 0 0 Jz
  let Y : Matrix (Fin r' ⊕ (Fin s ⊕ Fin c ⊕ Fin d)) (Fin r ⊕ Fin c ⊕ Fin d) K := Matrix.of fun ρ m =>
    match ρ with
    | Sum.inl j => δ m (laurentMonomial e (b j)) / laurentMonomial e (b j)
    | Sum.inr t => δ m (z t)
  refine isUnitIn_det_of_mul_eq (R := R) (Matrix.of fun i m => coeff (Finsupp.single m 1)
    (taylorReparametrization τ (fun j => ∏ i, e i ^ b j i) y' W' i)) X Y ?_
    (Equiv.sumCongr (Equiv.refl (Fin r')) hz.symm)
    ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr eb.symm (Equiv.refl (Fin c ⊕ Fin d)))) ?_ ?_
  · ext i m
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases i with j | j | j
    · simp only [X, Y, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply,
        Matrix.zero_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_const_zero, add_zero, Matrix.of_apply]
      rw [linearCoeff_taylorReparametrization_inl τ hτ.1]; rfl
    · simp only [X, Y, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, Matrix.of_apply]
      rw [linearCoeff_taylorReparametrization_inr_inl τ hτ.1, hJy]
    · simp only [X, Y, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, Matrix.of_apply]
      rw [linearCoeff_taylorReparametrization_inr_inr τ hτ.1, hJW]
  · have hXs : X.submatrix id (Equiv.sumCongr (Equiv.refl (Fin r')) hz.symm) =
        Matrix.fromBlocks 1 0 0 (Jz.submatrix id hz.symm) := by
      ext (i | i) (l | l) <;> simp [X, Matrix.fromBlocks, Matrix.submatrix]
    rw [hXs, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    exact hJ
  · let P : Matrix (Fin r' ⊕ Fin s) (Fin r) ℤ := Matrix.of fun ρ i => Sum.elim b g ρ i
    let dv : (Fin r' ⊕ (Fin s ⊕ Fin c ⊕ Fin d)) → K := fun ρ =>
      match ρ with
      | Sum.inr (Sum.inl l) => laurentMonomial e (g l)
      | _ => 1
    have hY : ∀ ρ m, Y ρ m = dv ρ * ((Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix.monomialRowMatrix (T := Fin c ⊕ Fin d) P ρ m : ℤ) : K) := by
      intro ρ m
      rcases ρ with j | l | t
      · show δ m (laurentMonomial e (b j)) / laurentMonomial e (b j) = 1 * _
        rw [linearCoeffDerivation_laurentMonomial hτ, mul_div_cancel_left₀ _ (laurentMonomial_ne_zero _ _), one_mul]
        rcases m with i | t <;> simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix.monomialRowMatrix, P]
      · show δ m (laurentMonomial e (g l)) = laurentMonomial e (g l) * _
        rw [linearCoeffDerivation_laurentMonomial hτ]
        rcases m with i | t <;> simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix.monomialRowMatrix, P]
      · show δ m (Sum.elim y W t) = 1 * _
        rw [one_mul]
        rcases t with i | i
        · rw [Sum.elim_inl, linearCoeffDerivation_apply_inr_inl hτ]
          rcases m with i' | t' <;> simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix.monomialRowMatrix, eq_comm]
        · rw [Sum.elim_inr, linearCoeffDerivation_apply_inr_inr hτ]
          rcases m with i' | t' <;> simp [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix.monomialRowMatrix, eq_comm]
    set ε := (Equiv.sumAssoc (Fin r') (Fin s) (Fin c ⊕ Fin d)).symm.trans
      (Equiv.sumCongr eb.symm (Equiv.refl (Fin c ⊕ Fin d)))
    have hYs : Y.submatrix id ε = Matrix.diagonal dv *
        (Int.castRingHom K).mapMatrix ((Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix.monomialRowMatrix (T := Fin c ⊕ Fin d) P).submatrix id ε) := by
      ext ρ κ
      simp [Matrix.diagonal_mul, hY]
    rw [hYs, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det]
    refine isUnitIn_mul ?_ ?_
    · refine Finset.prod_induction _ (fun x => Desingularization.LogRegularModels.IsUnitIn R x) (fun x y hx hy => isUnitIn_mul hx hy) (isUnitIn_one R) ?_
      rintro (j | l | t) _
      · exact isUnitIn_one R
      · exact hv l
      · exact isUnitIn_one R
    · rcases Int.isUnit_iff.1 (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix.isUnit_det_monomialRowMatrix_submatrix P Pinv hP ε) with h1 | h1 <;> rw [h1]
      · simpa using isUnitIn_one R
      · simpa using isUnitIn_inv (R := R) (x := -1) ⟨R.neg_mem R.one_mem, by simp, by simpa using R.neg_mem R.one_mem⟩

theorem exists_derivation_prod_pow_eq_sum {k₀ : Type u} [Field k₀] [Algebra k₀ K] (R : Subalgebra k K) {ι : Type} [Fintype ι]
    [DecidableEq ι] (F : Finset ι) (x : ι → K) (hx : ∀ i, x i ∈ R) (n : ι → ℕ) :
    ∃ cf : ι → K, (∀ i, cf i ∈ R) ∧
      ∀ D : Derivation k₀ K K, D (∏ i ∈ F, x i ^ n i) = ∑ i, cf i * D (x i) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, fun _ => R.zero_mem, fun D => by simp⟩
  | insert a F ha ih =>
    obtain ⟨cf, hcf, hD⟩ := ih
    refine ⟨fun i => x a ^ n a * cf i + (if i = a then (∏ i ∈ F, x i ^ n i) * (n a : K) * x a ^ (n a - 1) else 0),
      fun i => ?_, fun D => ?_⟩
    · refine R.add_mem (R.mul_mem (R.pow_mem (hx a) _) (hcf i)) ?_
      split_ifs
      · exact R.mul_mem (R.mul_mem (R.prod_mem fun j _ => R.pow_mem (hx j) _) (R.natCast_mem _))
          (R.pow_mem (hx a) _)
      · exact R.zero_mem
    · rw [Finset.prod_insert ha, Derivation.leibniz, hD, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul,
        nsmul_eq_mul, smul_eq_mul]
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · ring

theorem isUnitIn_of_restrictScalars (R : Subalgebra k K) {x : K} (h : Desingularization.LogRegularModels.IsUnitIn (R.restrictScalars (Desingularization.LogResolution.primeSubfield k)) x) : Desingularization.LogRegularModels.IsUnitIn R x :=
  ⟨h.1, h.2.1, h.2.2⟩

theorem isUnitIn_restrictScalars (R : Subalgebra k K) {x : K} (h : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn (R.restrictScalars (Desingularization.LogResolution.primeSubfield k)) x :=
  ⟨h.1, h.2.1, h.2.2⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization
