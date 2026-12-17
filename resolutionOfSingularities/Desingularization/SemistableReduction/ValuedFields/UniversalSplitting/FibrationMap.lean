import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.SeparatingBasis
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.InitialSection
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TwistedTowers
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EtaleFibration
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

lemma powerSeries_C {P : Type*} [CommRing P] (c : P) :
    (PowerSeries.C c : PowerSeries P) = (MvPowerSeries.C c : MvPowerSeries Unit P) := rfl
lemma powerSeries_X {P : Type*} [CommRing P] :
    (PowerSeries.X : PowerSeries P) = (MvPowerSeries.X () : MvPowerSeries Unit P) := rfl
lemma powerSeries_subst {P : Type*} [CommRing P] {σ : Type*} (a : MvPowerSeries σ P) (f : PowerSeries P) :
    PowerSeries.subst a f = subst (fun _ : Unit => a) f := rfl

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}

def basePoint (hj : j + 1 ≤ n) : Fin (n - j) := ⟨0, by omega⟩

noncomputable def rho (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P) :
    Fin n → MvPowerSeries (Fin (n - j)) P :=
  fun m => if h : (m : ℕ) < j + 1 then embedding (basePoint hj) (u ⟨m, h⟩) else X ⟨m - j, by omega⟩

lemma reduction_const (hj : j + 1 ≤ n) {u : Fin (j + 1) → PowerSeries P}
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (m : Fin n) : constantCoeff (rho hj u m) = 0 := by
  unfold rho; split_ifs
  · exact embedding_const _ (hu _)
  · exact constantCoeff_X _

lemma reduction_mem_integers (hj : j + 1 ≤ n) {u : Fin (j + 1) → PowerSeries P} (hu : ∀ m, IntegralityCondition (u m))
    (m : Fin n) : IntegralityCondition (rho hj u m) := by
  unfold rho; split_ifs
  · exact subst_mem_integers (fun _ => constantCoeff_X _) (fun _ => isIntegral_X _) (hu _)
  · exact isIntegral_X _

lemma embedding_subst {N : ℕ} (z : Fin N) {α : Type} [Finite α] {v : α → PowerSeries P}
    (hv : ∀ l, PowerSeries.constantCoeff (v l) = 0) (g : MvPowerSeries α P) :
    subst (fun l => embedding z (v l)) g = embedding z (subst v g) := by
  unfold embedding
  rw [comp_zero hv (fun _ => constantCoeff_X z)]

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra k P] {M : IntermediateField k K}

noncomputable def PsiModule (Φ : M →ₐ[k] series n P) (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) : M →ₐ[k] series (n - j) P :=
  ((substAlgHom (eval_zero (reduction_const hj hu))).restrictScalars k).comp Φ

lemma fibrationMap_apply (Φ : M →ₐ[k] series n P) (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (h : M) :
    PsiModule Φ hj u hu h = subst (rho hj u) (Φ h) := by
  simp [PsiModule, coe_substAlgHom]

lemma fibrationMap_base (Φ : M →ₐ[k] series n P) (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (w β' : Fin (j + 1) → series (j + 1) P)
    (U : Fin (j + 1) → PowerSeries P) (A : PowerSeries P) (lam : P)
    (hw0 : ∀ l, constantCoeff (w l) = 0) (hU0 : ∀ l, PowerSeries.constantCoeff (U l) = 0)
    (hA0 : PowerSeries.constantCoeff A = 0)
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) = PowerSeries.C (constantCoeff (β' m)) +
      if m = Fin.last j then PowerSeries.C lam * PowerSeries.X else 0)
    (hleaf : ∀ m, (subst u (w m) : PowerSeries P) = PowerSeries.subst A (U m))
    (h : M) (m : Fin (j + 1)) (honly : SupportedIn {m' : Fin n | (m' : ℕ) < j + 1} (Φ h))
    (hβ : AffineSemistableModels.coordinateValuation hj (Φ h) 0 = subst w (β' m)) :
    PsiModule Φ hj u hu h = C (constantCoeff (β' m)) +
      if m = Fin.last j then C lam * embedding (basePoint hj) A else 0 := by
  rw [fibrationMap_apply, subst_reindex (Fin.castLE hj) (Fin.castLE_injective hj) (reduction_const hj hu) (Φ h)
    (AffineSemistableModels.coordinateValuation hj (Φ h) 0)]
  rotate_left
  · intro I
    show coeff (Finsupp.mapDomain (Fin.castLE hj) I + Finsupp.mapDomain Subtype.val 0) (Φ h) = _
    rw [Finsupp.mapDomain_zero, add_zero]
  · intro K hK x hx
    exact ⟨⟨x, honly K hK x hx⟩, Fin.ext rfl⟩
  have hr : (rho hj u ∘ Fin.castLE hj) = fun l => embedding (basePoint hj) (u l) := by
    funext l
    simp only [Function.comp, rho, Fin.val_castLE, dif_pos l.2]
  rw [hr, hβ, embedding_subst _ hu, comp_zero hw0 hu]
  simp only [hleaf, powerSeries_subst]
  rw [← comp_zero hU0 (fun _ => hA0), hline m]
  split_ifs with hm
  · rw [powerSeries_C, powerSeries_C, powerSeries_X, subst_add (fun _ => hA0), subst_mul (fun _ => hA0), subst_C, subst_C,
      subst_X (eval_zero (fun _ => hA0))]
    unfold embedding
    rw [subst_add (fun _ => constantCoeff_X _), subst_mul (fun _ => constantCoeff_X _), subst_C,
      subst_C]
  · rw [powerSeries_C, add_zero, add_zero, subst_C]
    unfold embedding
    rw [subst_C]

lemma fibrationMap_linear (Φ : M →ₐ[k] series n P) (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (h : M) (b : Fin (n - j)) (hb : (b : ℕ) ≠ 0) :
    coeff (Finsupp.single b 1) (PsiModule Φ hj u hu h) =
      coeff (Finsupp.single (⟨j + b, by omega⟩ : Fin n) 1) (Φ h) := by
  classical
  rw [fibrationMap_apply, coeff_linear_subst (reduction_const hj hu), Finset.sum_eq_single (⟨j + b, by omega⟩ : Fin n)]
  · have : rho hj u ⟨j + b, by omega⟩ = X b := by
      unfold rho; rw [dif_neg (by simp; omega)]; congr 1; ext; simp
    rw [this, coeff_X, if_pos rfl, mul_one]
  · intro l _ hl
    have : coeff (Finsupp.single b 1) (rho hj u l) = 0 := by
      unfold rho; split_ifs with h1
      · rw [coeff_embedding_single, if_neg]; intro e; apply hb; rw [e]; rfl
      · rw [coeff_X, if_neg]; intro e
        have e2 := Finsupp.single_left_injective one_ne_zero e
        apply hl; apply Fin.ext; have := congrArg Fin.val e2
        simp only [Fin.val_mk] at this ⊢; omega
    rw [this, mul_zero]
  · simp

noncomputable def fiberPoint (hj : j + 1 ≤ n) (s : M) (yv : valuationVector n (j + 1) → M) : Fin (n - j) → M :=
  fun l => if h : (l : ℕ) = 0 then s else yv ⟨⟨j + l, by omega⟩, by simp; omega⟩

def equiv (hj : j + 1 ≤ n) : Fin (n - j) ≃ Unit ⊕ valuationVector n (j + 1) where
  toFun l := if h : (l : ℕ) = 0 then Sum.inl () else Sum.inr ⟨⟨j + l, by omega⟩, by simp; omega⟩
  invFun := Sum.elim (fun _ => basePoint hj) fun v => ⟨v.1.1 - j, by have := v.1.2; omega⟩
  left_inv l := by
    by_cases h : (l : ℕ) = 0
    · simp only [dif_pos h, Sum.elim_inl]; ext; simp [basePoint, h]
    · simp only [dif_neg h, Sum.elim_inr]; ext; simp
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟨v, hv1⟩, hv2⟩
    · simp [basePoint]
    · have h : ¬ (v - j = 0) := by simp only at hv2; omega
      dsimp only [Sum.elim_inr]
      rw [dif_neg h]
      simp only [Sum.inr.injEq, Subtype.mk.injEq, Fin.mk.injEq]; simp only at hv2; omega

lemma equiv_symm_inr (hj : j + 1 ≤ n) (v : valuationVector n (j + 1)) : ((equiv hj).symm (Sum.inr v) : ℕ) = v.1.1 - j := rfl

lemma fibrationMap_etale (Φ : M →ₐ[k] series n P) (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (A : PowerSeries P) (lam c : P) (hlam : lam ≠ 0)
    (hA1 : PowerSeries.coeff 1 A ≠ 0) (s : M)
    (hs : PsiModule Φ hj u hu s = C c + C lam * embedding (basePoint hj) A) (yv : valuationVector n (j + 1) → M)
    (hdet : (Matrix.of fun a b : valuationVector n (j + 1) => coeff (Finsupp.single b.1 1) (Φ (yv a))).det ≠ 0) :
    linearPart (fun a => PsiModule Φ hj u hu (fiberPoint hj s yv a)) ≠ 0 := by
  classical
  unfold linearPart
  set Mx := Matrix.of fun a b : Fin (n - j) => coeff (Finsupp.single b 1) (PsiModule Φ hj u hu (fiberPoint hj s yv a))
  have hrow : ∀ b, Mx (basePoint hj) b = lam * if b = basePoint hj then PowerSeries.coeff 1 A else 0 := by
    intro b
    have hy : fiberPoint hj s yv (basePoint hj) = s := dif_pos rfl
    simp only [Mx, Matrix.of_apply]
    rw [hy, hs, map_add, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_add, coeff_C_mul,
      coeff_embedding_single]
  rw [← Matrix.det_reindex_self (equiv hj), ← Matrix.fromBlocks_toBlocks (Matrix.reindex (equiv hj) (equiv hj) Mx)]
  have h12 : (Matrix.reindex (equiv hj) (equiv hj) Mx).toBlocks₁₂ = 0 := by
    ext i v
    simp only [Matrix.toBlocks₁₂, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.zero_apply]
    show Mx (basePoint hj) _ = 0
    rw [hrow, if_neg, mul_zero]
    intro e; have := congrArg Fin.val e; simp [equiv, basePoint] at this; have := v.2; simp at this; omega
  rw [h12, Matrix.det_fromBlocks_zero₁₂]
  refine mul_ne_zero ?_ ?_
  · rw [Matrix.det_unique]
    show Mx (basePoint hj) (basePoint hj) ≠ 0
    rw [hrow, if_pos rfl]; exact mul_ne_zero hlam hA1
  · convert hdet using 2
    ext a b
    simp only [Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Mx]
    have hb : ((equiv hj).symm (Sum.inr b) : ℕ) ≠ 0 := by
      have := b.2; simp at this; rw [equiv_symm_inr]; omega
    rw [fibrationMap_linear Φ hj u hu _ _ hb]
    have ha : ((equiv hj).symm (Sum.inr a) : ℕ) ≠ 0 := by
      have := a.2; simp at this; rw [equiv_symm_inr]; omega
    have hb' : (⟨j + ((equiv hj).symm (Sum.inr b) : ℕ), by omega⟩ : Fin n) = b.1 := by
      apply Fin.ext; show j + ((equiv hj).symm (Sum.inr b) : ℕ) = b.1.1
      have e := equiv_symm_inr hj b; have := b.2; omega
    have ha' : fiberPoint hj s yv ((equiv hj).symm (Sum.inr a)) = yv a := by
      simp only [fiberPoint, dif_neg ha]; apply congrArg; apply Subtype.ext; apply Fin.ext
      show j + ((equiv hj).symm (Sum.inr a) : ℕ) = a.1.1
      have e := equiv_symm_inr hj a; have := a.2; omega
    rw [hb', ha']

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EtaleFibration
