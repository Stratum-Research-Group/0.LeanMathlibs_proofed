import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ImplicitFunctionAtOrigin
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.RestrictedIntegral
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.VariableEmbedding
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq τ] {R : Type u} [NormedField R]

lemma support_eq_one_of_const {g : MvPowerSeries τ R} (h : constantCoeff g = 0) : support 1 g := by
  intro K hK
  have hK0 : K = 0 := (Finsupp.degree_eq_zero_iff K).1 (by omega)
  rw [hK0, coeff_zero_eq_constantCoeff_apply, h]

lemma coeff_subst_single [Finite τ] (c : σ → MvPowerSeries τ R) (h0 : ∀ m, constantCoeff (c m) = 0)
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
      · exfalso
        apply hI
        have hI0 : I = 0 := (Finsupp.degree_eq_zero_iff I).1 (by omega)
        subst hI0
        simp [coeff_one]
      · obtain ⟨m, hm⟩ := degree_eq_one I (by omega)
        exact ⟨m, hm.symm⟩
    · exfalso
      apply hI
      have hz := support_prod 1 c (fun m => support_eq_one_of_const (h0 m)) I (Finsupp.single b 1)
        (by simp; omega)
      rw [hz, smul_zero]

end

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → series j P} {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E}

noncomputable def rootNorm (n : ℕ) (R : Type u) [CommRing R] : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n) R :=
  fun s => Sum.elim (fun m => X m) (fun z => Fin.elim0 z) s

lemma rename_const (R : Type u) [CommRing R] (s : Fin n ⊕ Fin 0) : constantCoeff (rootNorm n R s) = 0 := by
  rcases s with m | z
  · simp [rootNorm]
  · exact Fin.elim0 z

lemma hasSubst_rename (R : Type u) [CommRing R] : HasSubst (rootNorm n R) :=
  hasSubst_of_constantCoeff_zero (rename_const R)

noncomputable def centerCoeff (Y : TowerLayer L) : Fin n → series n E.Q := fun m => subst (rootNorm n E.Q) (Y.c m)

lemma constantCoeff_const (Y : TowerLayer L) (m : Fin n) : constantCoeff (centerCoeff Y m) = 0 := by
  unfold centerCoeff
  rw [Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorPoints.constantCoeff_subst_zero (rename_const E.Q), (Y.c_int m).2]

lemma constantCoeff_mem_integers (Y : TowerLayer L) (m : Fin n) : IntegralityCondition (centerCoeff Y m) := by
  intro I
  refine Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorPoints.coeff_subst_le (fun s => ?_) (rename_const E.Q) (Y.c_int m).1 I
  rcases s with l | z
  · intro J
    simp only [rootNorm, Sum.elim_inl, coeff_X]
    split_ifs <;> simp
  · exact Fin.elim0 z

lemma hasSubst_const (Y : TowerLayer L) : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2

lemma hasSubst_inl : HasSubst (fun m : Fin n => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) :=
  hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _

theorem phi_mem_preimage [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (Y : TowerLayer L) (h : Y.S.M) : Y.Φ h = subst (centerCoeff Y) (Y.S.Φ h) := by
  have e := congrArg (subst (rootNorm n E.Q)) (phi_mem_image hroot Y h)
  rw [subst_comp_subst_apply hasSubst_inl (hasSubst_rename E.Q),
    subst_comp_subst_apply (hasSubst_const Y) (hasSubst_rename E.Q)] at e
  have hX : (fun m : Fin n => subst (rootNorm n E.Q) (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) =
      fun m => X m := by
    funext m
    rw [subst_X (hasSubst_rename E.Q)]
    rfl
  rw [hX, subst_self] at e
  exact e

def translationBound (Y : TowerLayer L) (a : Fin j) : Y.S.M := ⟨t (Fin.castLE hj a), Y.S.base_mem ⟨Fin.castLE hj a, a.2⟩⟩

lemma substitution_eq (Y : TowerLayer L) (a : Fin j) : Y.S.Φ (translationBound Y a) = chartLift hj (beta Y.S hj a) :=
  Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator.eq_embed_of_varsIn hj (Y.S.base ⟨Fin.castLE hj a, a.2⟩)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → series j P} {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E}

lemma sum_castLE {R : Type*} [AddCommMonoid R] (hj : j ≤ n) (g : Fin n → R)
    (h : ∀ m : Fin n, ¬ (m : ℕ) < j → g m = 0) : ∑ m, g m = ∑ a : Fin j, g (Fin.castLE hj a) := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE hj) (Fin.castLE_injective hj) _ g ?_ (fun _ => rfl)
  intro m hm
  apply h
  intro hlt
  exact hm ⟨⟨m, hlt⟩, rfl⟩

lemma coeff_substitution_single (Y : TowerLayer L) (a : Fin j) (m : Fin j) :
    coeff (Finsupp.single (Fin.castLE hj m) 1) (Y.S.Φ (translationBound Y a)) =
      coeff (Finsupp.single m 1) (beta Y.S hj a) := by
  show _ = coeff (Finsupp.mapDomain (Fin.castLE hj) (Finsupp.single m 1) + Finsupp.mapDomain Subtype.val 0) _
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_zero, add_zero]
  rfl

lemma coeff_substitution_of_not_mem (Y : TowerLayer L) (a : Fin j) (m : Fin n) (hm : ¬ (m : ℕ) < j) :
    coeff (Finsupp.single m 1) (Y.S.Φ (translationBound Y a)) = 0 := by
  by_contra hc
  exact hm (Y.S.base ⟨Fin.castLE hj a, a.2⟩ _ hc m (by simp))

theorem det_beta [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (hVC : HullDynamics.valuationCompatibleFiber k p) (hsep : IsSeparatingBasis k t) (Y : TowerLayer L) :
    (Matrix.of fun a b : Fin j => coeff (Finsupp.single b 1) (beta Y.S hj a)).det ≠ 0 := by
  classical
  have hF := ((hVC K E.Q n L.η Y.Φ Y.vc).1 t hsep).et
  intro hd
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hd
  apply hF
  unfold HullDynamics.linearPart
  apply Matrix.exists_vecMul_eq_zero_iff.1
  let y' : Fin n → E.Q := fun i => if h : (i : ℕ) < j then y ⟨i, h⟩ else 0
  refine ⟨y', ?_, ?_⟩
  · intro h0
    apply hy0
    funext a
    have ha := congrFun h0 (Fin.castLE hj a)
    simpa [y'] using ha
  · funext b
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [sum_castLE hj _ (fun m hm => by simp [y', hm])]
    have hrow : ∀ a : Fin j, coeff (Finsupp.single b 1) (Y.Φ (t (Fin.castLE hj a))) =
        ∑ m : Fin j, coeff (Finsupp.single m 1) (beta Y.S hj a) *
          coeff (Finsupp.single b 1) (centerCoeff Y (Fin.castLE hj m)) := by
      intro a
      have e := phi_mem_preimage hroot Y (translationBound Y a)
      have e2 : Y.Φ (t (Fin.castLE hj a)) = Y.Φ ((translationBound Y a : Y.S.M) : K) := rfl
      rw [e2, e, coeff_subst_single _ (constantCoeff_const Y)]
      rw [sum_castLE hj _ (fun m hm => by rw [coeff_substitution_of_not_mem Y a m hm, zero_mul])]
      simp_rw [coeff_substitution_single]
    simp only [y', Fin.val_castLE, Fin.is_lt, dif_pos, Fin.eta]
    simp_rw [hrow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hm := congrFun hy m
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at hm
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, hm, zero_mul]

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution
