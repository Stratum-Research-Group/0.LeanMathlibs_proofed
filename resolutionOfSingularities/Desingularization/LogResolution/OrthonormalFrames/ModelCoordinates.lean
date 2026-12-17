import Desingularization.LogResolution.OrthonormalFrames.LinearSubstitution
import Desingularization.LogResolution.PurelyInseparableApproximation.RestrictedSeriesSubst
import Desingularization.LogResolution.AdditivePolynomials.BaseInclusion
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq τ] {R : Type u} [NormedField R]

lemma hasOrderAtLeast_one_of_constantCoeff_eq_zero {g : MvPowerSeries τ R} (h : constantCoeff g = 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 g := by
  intro K hK
  have : K = 0 := (Finsupp.degree_eq_zero_iff K).1 (by omega)
  rw [this, coeff_zero_eq_constantCoeff_apply, h]

lemma coeff_single_subst [Finite τ] (c : σ → MvPowerSeries τ R) (h0 : ∀ m, constantCoeff (c m) = 0)
    (F : MvPowerSeries σ R) (b : τ) :
    coeff (Finsupp.single b 1) (subst c F) =
      ∑ m, coeff (Finsupp.single m 1) F * coeff (Finsupp.single b 1) (c m) := by
  classical
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero h0
  rw [coeff_subst hs]
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image fun b => Finsupp.single b 1)]
  · rw [Finset.sum_image (fun b _ b' _ h => by
      simpa using (Finsupp.single_left_inj (one_ne_zero)).1 h)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Finsupp.prod_single_index, smul_eq_mul]
  · intro I hI
    rw [Function.mem_support] at hI
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    rcases Nat.lt_or_ge I.degree 2 with h2 | h2
    · rcases Nat.lt_or_ge I.degree 1 with h1 | h1
      · exfalso; apply hI
        have : I = 0 := (Finsupp.degree_eq_zero_iff I).1 (by omega)
        subst this
        simp [coeff_one]
      · obtain ⟨m, hm⟩ := exists_eq_single_of_degree_eq_one I (by omega)
        exact ⟨m, hm.symm⟩
    · exfalso; apply hI
      have := hasOrderAtLeast_finsuppProd_pow 1 c (fun m => hasOrderAtLeast_one_of_constantCoeff_eq_zero (h0 m)) I (Finsupp.single b 1)
        (by simp; omega)
      rw [this, smul_zero]

end

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

noncomputable def renameSumEmpty (n : ℕ) (R : Type u) [CommRing R] : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n) R :=
  fun s => Sum.elim (fun m => X m) (fun z => Fin.elim0 z) s

lemma constantCoeff_renameSumEmpty (R : Type u) [CommRing R] (s : Fin n ⊕ Fin 0) : constantCoeff (renameSumEmpty n R s) = 0 := by
  rcases s with m | z
  · simp [renameSumEmpty]
  · exact Fin.elim0 z

lemma hasSubst_renameSumEmpty (R : Type u) [CommRing R] : HasSubst (renameSumEmpty n R) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_renameSumEmpty R)

noncomputable def modelCoords (Y : TaylorData L) : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q := fun m => subst (renameSumEmpty n E.Q) (Y.c m)

lemma constantCoeff_modelCoords (Y : TaylorData L) (m : Fin n) : constantCoeff (modelCoords Y m) = 0 := by
  unfold modelCoords
  rw [Desingularization.LogResolution.DeckTransformations.RestrictTaylor.constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_renameSumEmpty E.Q), (Y.c_int m).2]

lemma coeffNormLeOne_modelCoords (Y : TaylorData L) (m : Fin n) : CoeffNormLeOne (modelCoords Y m) := by
  intro I
  refine Desingularization.LogResolution.DeckTransformations.RestrictTaylor.norm_coeff_subst_le (fun s => ?_) (constantCoeff_renameSumEmpty E.Q) (Y.c_int m).1 I
  rcases s with l | z
  · intro J; simp only [renameSumEmpty, Sum.elim_inl, coeff_X]; split_ifs <;> simp
  · exact Fin.elim0 z

lemma hasSubst_coordChange (Y : TaylorData L) : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2

lemma hasSubst_X_inl : HasSubst (fun m : Fin n => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) :=
  hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _

theorem expansion_eq_subst_modelCoords [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (Y : TaylorData L) (h : Y.S.M) : Y.Φ h = subst (modelCoords Y) (Y.S.Φ h) := by
  have e := congrArg (subst (renameSumEmpty n E.Q)) (subst_inl_expansion_eq_subst_coordChange hroot Y h)
  rw [subst_comp_subst_apply hasSubst_X_inl (hasSubst_renameSumEmpty E.Q),
    subst_comp_subst_apply (hasSubst_coordChange Y) (hasSubst_renameSumEmpty E.Q)] at e
  have hX : (fun m : Fin n => subst (renameSumEmpty n E.Q) (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) =
      fun m => X m := by
    funext m; rw [subst_X (hasSubst_renameSumEmpty E.Q)]; rfl
  rw [hX, subst_self] at e
  exact e

def baseElement (Y : TaylorData L) (a : Fin j) : Y.S.M := ⟨t (Fin.castLE hj a), Y.S.base_mem ⟨Fin.castLE hj a, a.2⟩⟩

lemma state_seriesMap_baseElement (Y : TaylorData L) (a : Fin j) : Y.S.Φ (baseElement Y a) = baseToAll hj (baseMap Y.S hj a) :=
  Desingularization.LogResolution.AnalyticFrames.FiberAtZero.eq_baseToAll_fiberCoeff_zero_of_varsSubset hj (Y.S.base ⟨Fin.castLE hj a, a.2⟩)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma sum_eq_sum_castLE_of_eq_zero {R : Type*} [AddCommMonoid R] (hj : j ≤ n) (g : Fin n → R)
    (h : ∀ m : Fin n, ¬ (m : ℕ) < j → g m = 0) : ∑ m, g m = ∑ a : Fin j, g (Fin.castLE hj a) := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE hj) (Fin.castLE_injective hj) _ g ?_ (fun _ => rfl)
  intro m hm
  apply h
  intro hlt
  exact hm ⟨⟨m, hlt⟩, rfl⟩

lemma coeff_single_castLE_seriesMap_baseElement (Y : TaylorData L) (a : Fin j) (m : Fin j) :
    coeff (Finsupp.single (Fin.castLE hj m) 1) (Y.S.Φ (baseElement Y a)) =
      coeff (Finsupp.single m 1) (baseMap Y.S hj a) := by
  show _ = coeff (Finsupp.mapDomain (Fin.castLE hj) (Finsupp.single m 1) + Finsupp.mapDomain Subtype.val 0) _
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_zero, add_zero]
  rfl

lemma coeff_single_seriesMap_baseElement_of_le (Y : TaylorData L) (a : Fin j) (m : Fin n) (hm : ¬ (m : ℕ) < j) :
    coeff (Finsupp.single m 1) (Y.S.Φ (baseElement Y a)) = 0 := by
  by_contra hc
  exact hm (Y.S.base ⟨Fin.castLE hj a, a.2⟩ _ hc m (by simp))

theorem det_linearCoeff_baseMap_ne_zero [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hsep : IsSeparatingBasis k t) (Y : TaylorData L) :
    (Matrix.of fun a b : Fin j => coeff (Finsupp.single b 1) (baseMap Y.S hj a)).det ≠ 0 := by
  classical
  have hsm : CardLtResidueField (Set.range L.η) := by
    have hsub : Set.range L.η ⊆ (L.KK : Set E.Q) := by
      rintro _ ⟨h, rfl⟩
      exact Y.L_le h
    exact ⟨(Cardinal.mk_le_mk_of_subset hsub).trans_lt L.small.1, L.small.2⟩
  have hF := ((hVC K E.Q n L.η Y.Φ Y.vc hsm).1 t hsep).et
  intro hd
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hd
  apply hF
  unfold FiberSystems.jacobianAtOrigin
  apply Matrix.exists_vecMul_eq_zero_iff.1
  let y' : Fin n → E.Q := fun i => if h : (i : ℕ) < j then y ⟨i, h⟩ else 0
  refine ⟨y', ?_, ?_⟩
  · intro h0
    apply hy0
    funext a
    have := congrFun h0 (Fin.castLE hj a)
    simpa [y'] using this
  · funext b
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [sum_eq_sum_castLE_of_eq_zero hj _ (fun m hm => by simp [y', hm])]
    have hrow : ∀ a : Fin j, coeff (Finsupp.single b 1) (Y.Φ (t (Fin.castLE hj a))) =
        ∑ m : Fin j, coeff (Finsupp.single m 1) (baseMap Y.S hj a) *
          coeff (Finsupp.single b 1) (modelCoords Y (Fin.castLE hj m)) := by
      intro a
      have e := expansion_eq_subst_modelCoords hroot Y (baseElement Y a)
      have e2 : Y.Φ (t (Fin.castLE hj a)) = Y.Φ ((baseElement Y a : Y.S.M) : K) := rfl
      rw [e2, e, coeff_single_subst _ (constantCoeff_modelCoords Y)]
      rw [sum_eq_sum_castLE_of_eq_zero hj _ (fun m hm => by rw [coeff_single_seriesMap_baseElement_of_le Y a m hm, zero_mul])]
      simp_rw [coeff_single_castLE_seriesMap_baseElement]
    simp only [y', Fin.val_castLE, Fin.is_lt, dif_pos, Fin.eta]
    simp_rw [hrow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    have := congrFun hy m
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, this, zero_mul]

end

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates
