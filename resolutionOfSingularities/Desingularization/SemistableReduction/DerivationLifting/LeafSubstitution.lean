import Desingularization.SemistableReduction.DerivationLifting.SeparatingTranscendenceBasis
import Desingularization.SemistableReduction.DerivationLifting.PowerSeriesInVariable
import Desingularization.SemistableReduction.PthRootSeries.ArtinSchreierTowerDefinitions
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.LeafSubstitution
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs

lemma powerSeries_C_eq_mvPowerSeries_C {P : Type*} [CommRing P] (c : P) :
    (PowerSeries.C c : PowerSeries P) = (MvPowerSeries.C c : MvPowerSeries Unit P) := rfl
lemma powerSeries_X_eq_mvPowerSeries_X {P : Type*} [CommRing P] :
    (PowerSeries.X : PowerSeries P) = (MvPowerSeries.X () : MvPowerSeries Unit P) := rfl
lemma powerSeries_subst_eq_subst {P : Type*} [CommRing P] {σ : Type*} (a : MvPowerSeries σ P) (f : PowerSeries P) :
    PowerSeries.subst a f = subst (fun _ : Unit => a) f := rfl

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}

def leafCoordinate (hj : j + 1 ≤ n) : Fin (n - j) := ⟨0, by omega⟩

noncomputable def leafSubstitution (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P) :
    Fin n → MvPowerSeries (Fin (n - j)) P :=
  fun m => if h : (m : ℕ) < j + 1 then powerSeriesInVariable (leafCoordinate hj) (u ⟨m, h⟩) else X ⟨m - j, by omega⟩

lemma constantCoeff_leafSubstitution (hj : j + 1 ≤ n) {u : Fin (j + 1) → PowerSeries P}
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (m : Fin n) : constantCoeff (leafSubstitution hj u m) = 0 := by
  unfold leafSubstitution; split_ifs
  · exact constantCoeff_powerSeriesInVariable _ (hu _)
  · exact constantCoeff_X _

lemma coeffsNormLeOne_leafSubstitution (hj : j + 1 ≤ n) {u : Fin (j + 1) → PowerSeries P} (hu : ∀ m, CoeffsNormLeOne (u m))
    (m : Fin n) : CoeffsNormLeOne (leafSubstitution hj u m) := by
  unfold leafSubstitution; split_ifs
  · exact coeffsNormLeOne_subst (fun _ => constantCoeff_X _) (fun _ => coeffsNormLeOne_X _) (hu _)
  · exact coeffsNormLeOne_X _

lemma subst_powerSeriesInVariable {N : ℕ} (z : Fin N) {α : Type} [Finite α] {v : α → PowerSeries P}
    (hv : ∀ l, PowerSeries.constantCoeff (v l) = 0) (g : MvPowerSeries α P) :
    subst (fun l => powerSeriesInVariable z (v l)) g = powerSeriesInVariable z (subst v g) := by
  unfold powerSeriesInVariable
  rw [subst_subst_of_constantCoeff_eq_zero hv (fun _ => constantCoeff_X z)]

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra k P] {M : IntermediateField k K}

noncomputable def compLeafSubstitution (Φ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P :=
  ((substAlgHom (hasSubst_of_constantCoeff_eq_zero (constantCoeff_leafSubstitution hj hu))).restrictScalars k).comp Φ

lemma compLeafSubstitution_apply (Φ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (h : M) :
    compLeafSubstitution Φ hj u hu h = subst (leafSubstitution hj u) (Φ h) := by
  simp [compLeafSubstitution, coe_substAlgHom]

lemma compLeafSubstitution_eq_C_add_line (Φ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (w β' : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P)
    (U : Fin (j + 1) → PowerSeries P) (A : PowerSeries P) (lam : P)
    (hw0 : ∀ l, constantCoeff (w l) = 0) (hU0 : ∀ l, PowerSeries.constantCoeff (U l) = 0)
    (hA0 : PowerSeries.constantCoeff A = 0)
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) = PowerSeries.C (constantCoeff (β' m)) +
      if m = Fin.last j then PowerSeries.C lam * PowerSeries.X else 0)
    (hleaf : ∀ m, (subst u (w m) : PowerSeries P) = PowerSeries.subst A (U m))
    (h : M) (m : Fin (j + 1)) (honly : Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j + 1} (Φ h))
    (hβ : AffinoidFrames.frameCoeff hj (Φ h) 0 = subst w (β' m)) :
    compLeafSubstitution Φ hj u hu h = C (constantCoeff (β' m)) +
      if m = Fin.last j then C lam * powerSeriesInVariable (leafCoordinate hj) A else 0 := by
  rw [compLeafSubstitution_apply, subst_eq_subst_comp_of_injective (Fin.castLE hj) (Fin.castLE_injective hj) (constantCoeff_leafSubstitution hj hu) (Φ h)
    (AffinoidFrames.frameCoeff hj (Φ h) 0)]
  rotate_left
  · intro I
    show coeff (Finsupp.mapDomain (Fin.castLE hj) I + Finsupp.mapDomain Subtype.val 0) (Φ h) = _
    rw [Finsupp.mapDomain_zero, add_zero]
  · intro K hK x hx
    exact ⟨⟨x, honly K hK x hx⟩, Fin.ext rfl⟩
  have hr : (leafSubstitution hj u ∘ Fin.castLE hj) = fun l => powerSeriesInVariable (leafCoordinate hj) (u l) := by
    funext l
    simp only [Function.comp, leafSubstitution, Fin.val_castLE, dif_pos l.2]
  rw [hr, hβ, subst_powerSeriesInVariable _ hu, subst_subst_of_constantCoeff_eq_zero hw0 hu]
  simp only [hleaf, powerSeries_subst_eq_subst]
  rw [← subst_subst_of_constantCoeff_eq_zero hU0 (fun _ => hA0), hline m]
  split_ifs with hm
  · rw [powerSeries_C_eq_mvPowerSeries_C, powerSeries_C_eq_mvPowerSeries_C, powerSeries_X_eq_mvPowerSeries_X, subst_add_of_constantCoeff_eq_zero (fun _ => hA0), subst_mul_of_constantCoeff_eq_zero (fun _ => hA0), subst_C, subst_C,
      subst_X (hasSubst_of_constantCoeff_eq_zero (fun _ => hA0))]
    unfold powerSeriesInVariable
    rw [subst_add_of_constantCoeff_eq_zero (fun _ => constantCoeff_X _), subst_mul_of_constantCoeff_eq_zero (fun _ => constantCoeff_X _), subst_C,
      subst_C]
  · rw [powerSeries_C_eq_mvPowerSeries_C, add_zero, add_zero, subst_C]
    unfold powerSeriesInVariable
    rw [subst_C]

lemma coeff_single_compLeafSubstitution (Φ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (h : M) (b : Fin (n - j)) (hb : (b : ℕ) ≠ 0) :
    coeff (Finsupp.single b 1) (compLeafSubstitution Φ hj u hu h) =
      coeff (Finsupp.single (⟨j + b, by omega⟩ : Fin n) 1) (Φ h) := by
  classical
  rw [compLeafSubstitution_apply, coeff_single_one_subst (constantCoeff_leafSubstitution hj hu), Finset.sum_eq_single (⟨j + b, by omega⟩ : Fin n)]
  · have : leafSubstitution hj u ⟨j + b, by omega⟩ = X b := by
      unfold leafSubstitution; rw [dif_neg (by simp; omega)]; congr 1; ext; simp
    rw [this, coeff_X, if_pos rfl, mul_one]
  · intro l _ hl
    have : coeff (Finsupp.single b 1) (leafSubstitution hj u l) = 0 := by
      unfold leafSubstitution; split_ifs with h1
      · rw [coeff_single_one_powerSeriesInVariable, if_neg]; intro e; apply hb; rw [e]; rfl
      · rw [coeff_X, if_neg]; intro e
        have e2 := Finsupp.single_left_injective one_ne_zero e
        apply hl; apply Fin.ext; have := congrArg Fin.val e2
        simp only [Fin.val_mk] at this ⊢; omega
    rw [this, mul_zero]
  · simp

noncomputable def separatingBasis (hj : j + 1 ≤ n) (s : M) (yv : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) → M) : Fin (n - j) → M :=
  fun l => if h : (l : ℕ) = 0 then s else yv ⟨⟨j + l, by omega⟩, by simp; omega⟩

def leafVarsEquivSum (hj : j + 1 ≤ n) : Fin (n - j) ≃ Unit ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) where
  toFun l := if h : (l : ℕ) = 0 then Sum.inl () else Sum.inr ⟨⟨j + l, by omega⟩, by simp; omega⟩
  invFun := Sum.elim (fun _ => leafCoordinate hj) fun v => ⟨v.1.1 - j, by have := v.1.2; omega⟩
  left_inv l := by
    by_cases h : (l : ℕ) = 0
    · simp only [dif_pos h, Sum.elim_inl]; ext; simp [leafCoordinate, h]
    · simp only [dif_neg h, Sum.elim_inr]; ext; simp
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟨v, hv1⟩, hv2⟩
    · simp [leafCoordinate]
    · have h : ¬ (v - j = 0) := by simp only at hv2; omega
      dsimp only [Sum.elim_inr]
      rw [dif_neg h]
      simp only [Sum.inr.injEq, Subtype.mk.injEq, Fin.mk.injEq]; simp only at hv2; omega

lemma leafVarsEquivSum_symm_inr (hj : j + 1 ≤ n) (v : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1)) : ((leafVarsEquivSum hj).symm (Sum.inr v) : ℕ) = v.1.1 - j := rfl

lemma jacobianAtOrigin_compLeafSubstitution_ne_zero (Φ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (hj : j + 1 ≤ n) (u : Fin (j + 1) → PowerSeries P)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (A : PowerSeries P) (lam c : P) (hlam : lam ≠ 0)
    (hA1 : PowerSeries.coeff 1 A ≠ 0) (s : M)
    (hs : compLeafSubstitution Φ hj u hu s = C c + C lam * powerSeriesInVariable (leafCoordinate hj) A) (yv : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) → M)
    (hdet : (Matrix.of fun a b : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) => coeff (Finsupp.single b.1 1) (Φ (yv a))).det ≠ 0) :
    jacobianAtOrigin (fun a => compLeafSubstitution Φ hj u hu (separatingBasis hj s yv a)) ≠ 0 := by
  classical
  unfold jacobianAtOrigin
  set Mx := Matrix.of fun a b : Fin (n - j) => coeff (Finsupp.single b 1) (compLeafSubstitution Φ hj u hu (separatingBasis hj s yv a))
  have hrow : ∀ b, Mx (leafCoordinate hj) b = lam * if b = leafCoordinate hj then PowerSeries.coeff 1 A else 0 := by
    intro b
    have hy : separatingBasis hj s yv (leafCoordinate hj) = s := dif_pos rfl
    simp only [Mx, Matrix.of_apply]
    rw [hy, hs, map_add, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_add, coeff_C_mul,
      coeff_single_one_powerSeriesInVariable]
  rw [← Matrix.det_reindex_self (leafVarsEquivSum hj), ← Matrix.fromBlocks_toBlocks (Matrix.reindex (leafVarsEquivSum hj) (leafVarsEquivSum hj) Mx)]
  have h12 : (Matrix.reindex (leafVarsEquivSum hj) (leafVarsEquivSum hj) Mx).toBlocks₁₂ = 0 := by
    ext i v
    simp only [Matrix.toBlocks₁₂, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.zero_apply]
    show Mx (leafCoordinate hj) _ = 0
    rw [hrow, if_neg, mul_zero]
    intro e; have := congrArg Fin.val e; simp [leafVarsEquivSum, leafCoordinate] at this; have := v.2; simp at this; omega
  rw [h12, Matrix.det_fromBlocks_zero₁₂]
  refine mul_ne_zero ?_ ?_
  · rw [Matrix.det_unique]
    show Mx (leafCoordinate hj) (leafCoordinate hj) ≠ 0
    rw [hrow, if_pos rfl]; exact mul_ne_zero hlam hA1
  · convert hdet using 2
    ext a b
    simp only [Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Mx]
    have hb : ((leafVarsEquivSum hj).symm (Sum.inr b) : ℕ) ≠ 0 := by
      have := b.2; simp at this; rw [leafVarsEquivSum_symm_inr]; omega
    rw [coeff_single_compLeafSubstitution Φ hj u hu _ _ hb]
    have ha : ((leafVarsEquivSum hj).symm (Sum.inr a) : ℕ) ≠ 0 := by
      have := a.2; simp at this; rw [leafVarsEquivSum_symm_inr]; omega
    have hb' : (⟨j + ((leafVarsEquivSum hj).symm (Sum.inr b) : ℕ), by omega⟩ : Fin n) = b.1 := by
      apply Fin.ext; show j + ((leafVarsEquivSum hj).symm (Sum.inr b) : ℕ) = b.1.1
      have e := leafVarsEquivSum_symm_inr hj b; have := b.2; omega
    have ha' : separatingBasis hj s yv ((leafVarsEquivSum hj).symm (Sum.inr a)) = yv a := by
      simp only [separatingBasis, dif_neg ha]; apply congrArg; apply Subtype.ext; apply Fin.ext
      show j + ((leafVarsEquivSum hj).symm (Sum.inr a) : ℕ) = a.1.1
      have e := leafVarsEquivSum_symm_inr hj a; have := a.2; omega
    rw [hb', ha']

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.LeafSubstitution
