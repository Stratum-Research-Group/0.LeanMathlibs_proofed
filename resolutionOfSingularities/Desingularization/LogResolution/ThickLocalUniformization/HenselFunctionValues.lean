import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.SetupWithInverseBase
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.AttachedSystemMoves
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
import Desingularization.LogResolution.ThickLocalUniformization.EvaluationAtBase
import Desingularization.LogResolution.HahnFieldEmbeddings.HenselSolutions
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.AdmissibleValueSubring
open Set MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses Desingularization.LogResolution.ThickLocalUniformization.MoveChains
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.LogResolution.AdditiveWords.HenselianValues Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid (algebraicMatroid)
universe u

section
variable {k₁ κ 𝒜 Y Ξ I : Type*} [Field k₁] [Field κ] [Algebra k₁ κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k₁ κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N} (R : S.AdditiveFamily i₀ j₀) {M : ℕ}

def letterStep (α : Fin M → Fin N → κ) (s : κ) (y : Y) : ((I × Bool) × Fin M) ⊕ Bool → Y
  | .inl (l, j) => S.mv l (α j) y
  | .inr b => R.rho (if b then s else -s) y

theorem letterStep_inl (α : Fin M → Fin N → κ) (s : κ) (y : Y) (l : I × Bool) (j : Fin M) :
    letterStep R α s y (.inl (l, j)) = S.mv l (α j) y := rfl

theorem letterStep_inr (α : Fin M → Fin N → κ) (s : κ) (y : Y) (b : Bool) :
    letterStep R α s y (.inr b) = R.rho (if b then s else -s) y := rfl

theorem evalShape_cons (x : ((I × Bool) × Fin M) ⊕ Bool) (l : List (((I × Bool) × Fin M) ⊕ Bool))
    (α : Fin M → Fin N → κ) (s : κ) (y : Y) :
    S.evalShape R (x :: l) α s y = S.evalShape R l α s (letterStep R α s y x) := rfl

theorem isLegalShape_of_cons {x : ((I × Bool) × Fin M) ⊕ Bool} {l : List (((I × Bool) × Fin M) ⊕ Bool)}
    {α : Fin M → Fin N → κ} {s : κ} {y : Y} (h : S.IsLegalShape R (x :: l) α s y) :
    S.IsLegalShape R l α s (letterStep R α s y x) := by
  intro p q l' j e
  have := h (x :: p) q l' j (by rw [e]; rfl)
  rwa [evalShape_cons] at this

theorem move_false_eq_toFun_neg (y : Y) (a : Fin N → κ) (ha : S.IsLegal y a) :
    S.mv (i₀, false) a y = R.rho (-(a j₀)) y := by
  set y' := R.rho (-(a j₀)) y
  have hxi : S.xi y' = S.xi y := R.rho_xi _ _
  have ha' : S.IsLegal y' a := ha.of_index_eq hxi
  have h1 : S.mv (i₀, true) a y' = y := by
    rw [R.rho_mv y' a ha', ← R.rho_add, add_neg_cancel, R.rho_zero]
  have h2 := S.mv_inv i₀ true a y' ha'
  rw [h1] at h2
  exact h2

end

section
variable {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [Algebra k κ] {ι₀ : g →ₐ[k] κ}

def toResidueFieldOfPoint {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : HasResidueMap ι₀ Q) : Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q →+* residueFieldOfPoint h where
  toFun x := ⟨x.1, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def ofResidueFieldOfPoint {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : HasResidueMap ι₀ Q) : residueFieldOfPoint h →+* Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q where
  toFun x := ⟨x.1, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isGenericOver_fieldRange_iff_algebraicIndependent {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : HasResidueMap ι₀ Q) {J : Type*} {a : J → κ} :
    Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (Desingularization.AbsorbingWords.residueFieldImage Q) a ↔ AlgebraicIndependent (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q) a :=
  (Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent (residueFieldOfPoint h)).trans ⟨algebraicIndependent_of_ringHom_compat (toResidueFieldOfPoint h) fun _ => rfl, algebraicIndependent_of_ringHom_compat (ofResidueFieldOfPoint h) fun _ => rfl⟩

noncomputable def residueSubfieldOver {P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : HasResidueMap ι₀ P₀) {n : ℕ} (α₀ : Fin n → κ) :
    IntermediateField ι₀.fieldRange κ :=
  (residueBound P₀ α₀).toSubfield.toIntermediateField fun c =>
    (le_sup_left : Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀ ≤ residueBound P₀ α₀) (mem_residueIntermediateField_of_mem_fieldRange h (c : κ) c.2)

theorem residueBound_subset_closure (P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) {n : ℕ} (α₀ : Fin n → κ) :
    (residueBound P₀ α₀ : Set κ) ⊆ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).closure (Desingularization.AbsorbingWords.residueFieldImage P₀ ∪ range α₀) := by
  have h1 : ∀ c ∈ Desingularization.AbsorbingWords.residueFieldImage P₀ ∪ range α₀,
      c ∈ (IntermediateField.adjoin ι₀.fieldRange (Desingularization.AbsorbingWords.residueFieldImage P₀ ∪ range α₀)).restrictScalars k := fun c hc =>
    (IntermediateField.mem_restrictScalars k).2 (IntermediateField.subset_adjoin ι₀.fieldRange _ hc)
  have h : residueBound P₀ α₀ ≤ (IntermediateField.adjoin ι₀.fieldRange (Desingularization.AbsorbingWords.residueFieldImage P₀ ∪ range α₀)).restrictScalars k :=
    sup_le (fun c hc => h1 c (Or.inl hc)) (IntermediateField.adjoin_le_iff.2 fun c hc => h1 c (Or.inr hc))
  exact subset_trans (SetLike.coe_subset_coe.2 h) (Desingularization.AbsorbingWords.adjoin_subset_algebraicMatroid_closure (k := ι₀.fieldRange) _)

end

section
variable {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [IsScalarTower k g K] [Algebra k κ] {ι₀ : g →ₐ[k] κ}
  {v : AbsoluteValue K ℝ} {I : Type*} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N nS} {i₀ : I} {j₀ : Fin N}
  (R : S.AdditiveFamily i₀ j₀) {M : ℕ}

theorem exists_moveChain_evalShape_of_hasResidueMap (hc : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.IsAttachedSystem T S) {P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP₀g : HasResidueMap ι₀ P₀) (α₀ : Fin (M * N) → κ)
    (dv : Fin N → κ) (hdv : ∀ y : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PointClassOver K v ι₀, S.L (S.xi y) ≤ residueSubfieldOver hP₀g α₀ → S.IsLegal y dv) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hg : HasResidueMap ι₀ Q),
    S.IsLegalShape R l (fun i j => α₀ (finProdFinEquiv (i, j))) (dv j₀) (pointClass v Q hQ hg) →
    S.L (S.xi (pointClass v Q hQ hg)) ≤ residueSubfieldOver hP₀g α₀ →
    ∃ (Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ' : Q' ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hg' : HasResidueMap ι₀ Q'),
      pointClass v Q' hQ' hg' = S.evalShape R l (fun i j => α₀ (finProdFinEquiv (i, j))) (dv j₀) (pointClass v Q hQ hg) ∧
      S.L (S.xi (pointClass v Q' hQ' hg')) ≤ residueSubfieldOver hP₀g α₀ ∧ MoveChain T i₀ α₀ dv (IsOverWithResidueIn (v := v) P₀ α₀) l Q Q'
  | [], Q, hQ, hg, _, hL => ⟨Q, hQ, hg, rfl, hL, rfl⟩
  | x :: l, Q, hQ, hg, hleg, hL => by
    have hok : ∀ Q' (hQ' : Q' ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hg' : HasResidueMap ι₀ Q'), S.L (S.xi (pointClass v Q' hQ' hg')) ≤ residueSubfieldOver hP₀g α₀ →
        IsOverWithResidueIn (v := v) P₀ α₀ Q' := fun Q' hQ' hg' h => ⟨hQ', fun c hc' => by
      rw [← hc.2.1 Q' hQ' hg'] at hc'; exact h hc'⟩
    have hleg' := isLegalShape_of_cons R hleg
    rw [evalShape_cons]
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · have hl0 : S.IsLegal (pointClass v Q hQ hg) fun m => α₀ (finProdFinEquiv (j, m)) := by
        have := hleg [] l (i, b) j rfl
        exact this
      have hl1 : S.IsLegal (pointClass v Q hQ hg) fun m => (Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ (finProdFinEquiv (j, m)))).coeff 0 := by
        simpa only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero] using hl0
      obtain ⟨Q', hQ', hg', hmv, hcl⟩ := hc.2.2.2.2 i b Q hQ hg
        (fun m => Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ (finProdFinEquiv (j, m)))) (fun m => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) hl1
      simp only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero] at hcl
      have hL' : S.L (S.xi (pointClass v Q' hQ' hg')) ≤ residueSubfieldOver hP₀g α₀ := by
        rw [← hcl]
        refine (S.L_mv (i, b) _ (pointClass v Q hQ hg) hl0).trans (sup_le hL ?_)
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ ⟨m, rfl⟩
        exact le_sup_right (a := Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀) (IntermediateField.subset_adjoin k _ ⟨_, rfl⟩)
      rw [letterStep_inl, hcl] at hleg'
      obtain ⟨Q'', hQ'', hg'', e, hL'', hch⟩ := exists_moveChain_evalShape_of_hasResidueMap hc hP₀g α₀ dv hdv l Q' hQ' hg' hleg' hL'
      exact ⟨Q'', hQ'', hg'', e.trans (by rw [letterStep_inl, hcl]), hL'', Q', hok Q' hQ' hg' hL', hmv, hch⟩
    · have hl0 : S.IsLegal (pointClass v Q hQ hg) dv := hdv _ hL
      have hl1 : S.IsLegal (pointClass v Q hQ hg) fun m => (Desingularization.AbsorbingWords.RealHahnSeries.C (dv m)).coeff 0 := by
        simpa only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero] using hl0
      obtain ⟨Q', hQ', hg', hmv, hcl⟩ := hc.2.2.2.2 i₀ b Q hQ hg (fun m => Desingularization.AbsorbingWords.RealHahnSeries.C (dv m))
        (fun m => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) hl1
      simp only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero] at hcl
      have hrho : S.mv (i₀, b) dv (pointClass v Q hQ hg) = R.rho (if b then dv j₀ else -dv j₀) (pointClass v Q hQ hg) := by
        cases b
        · exact move_false_eq_toFun_neg R _ dv hl0
        · exact R.rho_mv _ dv hl0
      have hL' : S.L (S.xi (pointClass v Q' hQ' hg')) ≤ residueSubfieldOver hP₀g α₀ := by
        rw [← hcl, hrho, R.rho_xi]; exact hL
      rw [letterStep_inr, ← hrho, hcl] at hleg'
      obtain ⟨Q'', hQ'', hg'', e, hL'', hch⟩ := exists_moveChain_evalShape_of_hasResidueMap hc hP₀g α₀ dv hdv l Q' hQ' hg' hleg' hL'
      exact ⟨Q'', hQ'', hg'', e.trans (by rw [letterStep_inr, ← hrho, hcl]), hL'', Q', hok Q' hQ' hg' hL', hmv,
        hch⟩

end

section
variable {k g K : Type*} [Field k] [Field g] [Field K] [Algebra k K] [Algebra g K] {v : AbsoluteValue K ℝ}

theorem norm_sub_le_of_isTransformedEmbedding {E F : Type*} [NormedField E] [Algebra k E] [NormedField F] [Algebra k F] {N : ℕ}
    (T : Desingularization.AbsorbingWords.GaussFamily k E v N) {θ : ℝ} (hθ : ∀ c : g, ‖T.Φ (T.ι (algebraMap g K c)) - T.ι (algebraMap g K c)‖ ≤ θ)
    {b : Bool} {a : Fin N → F} {Q Q' : K →ₐ[k] F} (h : T.IsTransformedEmbedding b a Q Q') (c : g) :
    ‖Q' (algebraMap g K c) - Q (algebraMap g K c)‖ ≤ θ := by
  obtain ⟨j, h1, h2, -, h4⟩ := h
  rw [h4, ← h2, ← map_sub, h1]
  cases b
  · show ‖T.Φ.symm _ - _‖ ≤ θ
    rw [← T.norm_Φ, map_sub, AlgEquiv.apply_symm_apply, norm_sub_rev]
    exact hθ c
  · exact hθ c

end

section
variable {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra k K] [Algebra g K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {I : Type*} {N : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N} {i₀ : I} {M : ℕ} {α₀ : Fin (M * N) → κ}
  {dv : Fin N → κ} {OK : (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → Prop}

theorem exists_norm_sub_le_of_moveChain (hθ : ∀ i, ∃ θ : ℝ, θ < 1 ∧ ∀ c : g,
      ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ ≤ θ) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ), MoveChain T i₀ α₀ dv OK l Q Q' →
      ∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖Q' (algebraMap g K c) - Q (algebraMap g K c)‖ ≤ θ
  | [], Q, Q', h => ⟨0, zero_lt_one, fun c => by rw [show Q' = Q from h, sub_self, norm_zero]⟩
  | x :: l, Q, Q', ⟨Q₁, _, hs, hc⟩ => by
    obtain ⟨θ₁, h1, hθ₁⟩ := exists_norm_sub_le_of_moveChain hθ l Q₁ Q' hc
    have h2 : ∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖Q₁ (algebraMap g K c) - Q (algebraMap g K c)‖ ≤ θ := by
      rcases x with ⟨⟨i, b⟩, j⟩ | b
      · obtain ⟨θ, hθ1, hθc⟩ := hθ i
        exact ⟨θ, hθ1, fun c => norm_sub_le_of_isTransformedEmbedding (T i) hθc hs c⟩
      · obtain ⟨θ, hθ1, hθc⟩ := hθ i₀
        exact ⟨θ, hθ1, fun c => norm_sub_le_of_isTransformedEmbedding (T i₀) hθc hs c⟩
    obtain ⟨θ₂, h2, hθ₂⟩ := h2
    refine ⟨max θ₁ θ₂, max_lt h1 h2, fun c => ?_⟩
    have e : Q' (algebraMap g K c) - Q (algebraMap g K c) =
        (Q' (algebraMap g K c) - Q₁ (algebraMap g K c)) + (Q₁ (algebraMap g K c) - Q (algebraMap g K c)) := by
      ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hθ₁ c) (hθ₂ c))

end

theorem map_mem_of_isClosed_of_norm_sub_le {g F : Type u} [Field g] [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {p e : ℕ}
    [Fact p.Prime] [CharP g p] (tay : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) (π χ : g →+* F) (hπ : ∀ c, ‖π c‖ ≤ 1)
    (hχ : ∀ c, ‖χ c‖ ≤ 1) {θ : ℝ} (hθ : θ < 1) (hcl : ∀ c, ‖χ c - π c‖ ≤ θ) (𝒯 : Subring F)
    (hT : IsClosed (𝒯 : Set F)) (hπT : ∀ c, π c ∈ 𝒯) (hs : ∀ b, χ (tay.s b) ∈ 𝒯) (c : g) : χ c ∈ 𝒯 := by
  have : CharP F p := charP_of_injective_ringHom π.injective p
  set σ : Fin e → F := fun b => χ (tay.s b) - π (tay.s b) with hσ
  set r : ℝ := max θ 0 with hr
  have hr0 : 0 ≤ r := le_max_right _ _
  have hr1 : r < 1 := max_lt hθ one_pos
  have hrσ : ∀ b, ‖σ b‖ ≤ r := fun b => (hcl _).trans (le_max_left _ _)
  have hχ'c := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.norm_taylorHom_sub_le tay π σ hπ r hr0 hr1 hrσ
  have hχ'1 : ∀ c, ‖Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorHom tay π σ hπ r hr0 hr1 hrσ c‖ ≤ 1 := fun c => by
    have e : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorHom tay π σ hπ r hr0 hr1 hrσ c =
        (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorHom tay π σ hπ r hr0 hr1 hrσ c - π c) + π c := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hχ'c c).trans hr1.le) (hπ c))
  have hEq : χ = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorHom tay π σ hπ r hr0 hr1 hrσ :=
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorUniqueness.eq_of_eq_on_pBasis_of_norm_sub_le_decidableEq p tay.s tay.pb _ χ hχ'1 hχ
      (fun b => by rw [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorHom_pBasis]; simp only [hσ]; ring) r hr1 fun c => by
        have e : χ c - Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorHom tay π σ hπ r hr0 hr1 hrσ c =
            (χ c - π c) + -(Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorHom tay π σ hπ r hr0 hr1 hrσ c - π c) := by ring
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hcl c).trans (le_max_left _ _)) ?_)
        rw [norm_neg]; exact hχ'c c
  rw [hEq, Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorHom_apply]
  refine tsum_mem hT fun n => ?_
  simp only [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.taylorTerm, Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.monomialValue]
  exact 𝒯.mul_mem (hπT _) (Subring.prod_mem _ fun b _ => Subring.pow_mem _ (𝒯.sub_mem (hs b) (hπT _)) _)

theorem coeff_zero_apply_eq_of_mem_grTrivialAut {k κ : Type*} [Field k] [Field κ] [Algebra k κ] {g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hg : g ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) {z : Desingularization.AbsorbingWords.RealHahnSeries κ} (hz : ‖z‖ ≤ 1) : (g z).coeff 0 = z.coeff 0 := by
  by_cases z0 : z = 0
  · rw [z0, map_zero]
  exact Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_of_norm_sub_lt_one ((hg z z0).trans_le hz)

theorem henselFunctionValueMem : HenselFunctionValueMem.{u} := fun G h1 h2 _ _ _ _ _ hf Q a b s c d =>
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PresentedFunctionMembership.apply_mem_admissibleValueSubring G h1 h2 hf Q a b s c d

section
variable {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra g K]
  [Algebra k K] [Algebra k κ] {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {I : Type*} {N : ℕ} {E : I → Type u}
  [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)]
  {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N} {i₀ : I} {M : ℕ} {dv : Fin N → κ} [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]

theorem integralValuesMem_of_moveChain (G : GaussPointContext k κ v v' (M * N)) (hG : G.γg = (algebraMap g K).fieldRange) (hγ : PushedBall.IsFFiniteSubfield G.γg)
    (hle : G.γg.toSubring ≤ v'.integer) (hH : ∀ i, (T i).HasHenselPresentationOver v' G.γg)
    (hθ : ∀ i, ∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ ≤ θ)
    (ρ ρi : PushedBall.ParametrizedPointMap k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (hgr : ρ.gr = G.γg ∧ ρi.gr = G.γg) {j₀ : Fin N}
    (hρ : ∀ b a' Q Q', Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → (T i₀).IsTransformedEmbedding b a' Q Q' →
      Q' = (if b then ρ else ρi).act Q ![a' j₀]) (hdv : dv j₀ = G.t₀) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ),
      MoveChain T i₀ G.α₀ dv (IsOverWithResidueIn (v := v) G.P₀ G.α₀) l Q Q' → IsOverWithResidueIn (v := v) G.P₀ G.α₀ Q →
        G.IntegralValuesMem Q → G.IsUniformlyLinkedOnGround Q → G.IntegralValuesMem Q'
  | [], Q, Q', h, _, hg, _ => by rw [h]; exact hg
  | x :: l, Q, Q', ⟨Q₁, hOK₁, hs, hc⟩, hQ, hg, hl => by
    have h1 : MoveChain T i₀ G.α₀ dv (IsOverWithResidueIn (v := v) G.P₀ G.α₀) [x] Q Q₁ := ⟨Q₁, hOK₁, hs, rfl⟩
    have hl₁ : G.IsUniformlyLinkedOnGround Q₁ := by
      obtain ⟨θ₁, a₁, b₁⟩ := exists_norm_sub_le_of_moveChain (g := g) hθ [x] Q Q₁ h1
      obtain ⟨θ₂, a₂, b₂⟩ := hl
      refine ⟨max θ₁ θ₂, max_lt a₁ a₂, fun c hc' => ?_⟩
      have hc'' := hc'
      rw [hG] at hc''
      obtain ⟨c₀, rfl⟩ := hc''
      have e : Q₁ (algebraMap g K c₀) - G.P₀ (algebraMap g K c₀) =
          (Q₁ (algebraMap g K c₀) - Q (algebraMap g K c₀)) + (Q (algebraMap g K c₀) - G.P₀ (algebraMap g K c₀)) := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (b₁ c₀) (b₂ _ hc'))
    refine integralValuesMem_of_moveChain G hG hγ hle hH hθ ρ ρi hgr hρ hdv l Q₁ Q' hc hOK₁ ?_ hl₁
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · exact G.integralValuesMem_of_isTransformedEmbedding henselFunctionValueMem hγ hle (T i) (hH i) b hQ.1 hg hl (fun f hf => hQ.2 ⟨f, hf, rfl⟩)
        (fun m => finProdFinEquiv (j, m)) hs
    · have e := hρ b _ Q Q₁ hQ.1 hs
      simp only [hdv] at e
      rw [e]
      refine G.integralValuesMem_act henselFunctionValueMem hγ hle _ ?_ hQ.1 hg hl
      cases b
      · exact hgr.2
      · exact hgr.1
end

end Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves
