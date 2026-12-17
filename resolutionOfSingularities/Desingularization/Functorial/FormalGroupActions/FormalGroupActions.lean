import Desingularization.Functorial.TorusFamilyChains.TorusFamilyChain.TorusFamilyChains
import Desingularization.SemistableReduction.SeriesFamilies.Flatten
import Desingularization.SemistableReduction.PolydiscInvariance.InverseSubstitution
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.Functorial.FormalGroupActions
open Desingularization.SemistableReduction.BallPresentations
universe u

structure FormalGroupLaw (k : Type u) [Field k] (σ : Type) [Fintype σ] where
  mul : σ → MvPowerSeries (σ ⊕ σ) k
  constantCoeff_mul : ∀ i, constantCoeff (mul i) = 0
  unit_right : ∀ i, subst (Sum.elim (fun j => X j) (fun _ => 0) : σ ⊕ σ → MvPowerSeries σ k) (mul i) = X i
  unit_left : ∀ i, subst (Sum.elim (fun _ => 0) (fun j => X j) : σ ⊕ σ → MvPowerSeries σ k) (mul i) = X i
  assoc : ∀ i,
    subst (Sum.elim
        (fun j => subst (Sum.elim (fun l => X (Sum.inl l)) (fun l => X (Sum.inr (Sum.inl l))) :
          σ ⊕ σ → MvPowerSeries (σ ⊕ (σ ⊕ σ)) k) (mul j))
        (fun j => X (Sum.inr (Sum.inr j)))) (mul i) =
    subst (Sum.elim (fun j => X (Sum.inl j))
        (fun j => subst (Sum.elim (fun l => X (Sum.inr (Sum.inl l))) (fun l => X (Sum.inr (Sum.inr l))) :
          σ ⊕ σ → MvPowerSeries (σ ⊕ (σ ⊕ σ)) k) (mul j))) (mul i)

structure FormalGroupAction {k : Type u} [Field k] {σ : Type} [Fintype σ] (μ : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k σ) (K : Type u) [Field K] [Algebra k K] where
  coaction : K →ₐ[k] MvPowerSeries σ K
  constantCoeff_coaction : ∀ f, constantCoeff (coaction f) = f
  coaction_comp : ∀ f, _root_.Desingularization.SemistableReduction.BallPresentations.compExpand coaction coaction f = subst (fun i => map (algebraMap k K) (μ.mul i)) (coaction f)

noncomputable def inclusionVar {k : Type u} [Field k] {σ τ : Type} (ι : τ → σ) (i : σ) : MvPowerSeries τ k := by
  classical exact if h : ∃ j, ι j = i then X h.choose else 0

noncomputable def restrictCoaction {k K : Type u} [Field k] [Field K] [Algebra k K] {σ τ : Type}
    (Φ : K →ₐ[k] MvPowerSeries σ K) (ι : τ → σ) (f : K) : MvPowerSeries τ K :=
  subst (fun i => map (algebraMap k K) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι i)) (Φ f)

section
open Desingularization.SemistableReduction.BallFamilies.FlattenSeries Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem eq_of_dLocal_of_eq_on_C_X {σ τ : Type} [Finite σ] [Finite τ] {φ₁ φ₂ : MvPowerSeries σ K →ₐ[k] MvPowerSeries τ K}
    (h1 : Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution.IsDegreeLocal φ₁) (h2 : Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution.IsDegreeLocal φ₂) (hC : ∀ f, φ₁ (C f) = φ₂ (C f)) (hX : ∀ i, φ₁ (X i) = φ₂ (X i))
    (F : MvPowerSeries σ K) : φ₁ F = φ₂ F := by
  have hpoly : ∀ P : MvPolynomial σ K, φ₁ (P : MvPowerSeries σ K) = φ₂ (P : MvPowerSeries σ K) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa [MvPolynomial.coe_C] using hC a
    | add p q hp hq => simp only [MvPolynomial.coe_add, map_add, hp, hq]
    | mul_X p i hp => simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, hp, hX]
  ext d
  have hd : d.degree < d.degree + 1 := Nat.lt_succ_self _
  have e1 : truncTotal (d.degree + 1) (φ₁ F) =
      truncTotal (d.degree + 1) (φ₁ (truncTotal (d.degree + 1) F : MvPowerSeries σ K)) := h1 _ F
  have e2 : truncTotal (d.degree + 1) (φ₂ F) =
      truncTotal (d.degree + 1) (φ₂ (truncTotal (d.degree + 1) F : MvPowerSeries σ K)) := h2 _ F
  rw [← coeff_truncTotal (φ₁ F) hd, ← coeff_truncTotal (φ₂ F) hd, e1, e2, hpoly]

noncomputable def substAlg {σ τ : Type} {a : σ → MvPowerSeries τ K} (h : HasSubst a) :
    MvPowerSeries σ K →ₐ[k] MvPowerSeries τ K := (substAlgHom h).restrictScalars k

theorem substAlg_apply {σ τ : Type} {a : σ → MvPowerSeries τ K} (h : HasSubst a) (F : MvPowerSeries σ K) :
    Desingularization.Functorial.FormalGroupActions.substAlg (k := k) h F = subst a F := by
  simp only [Desingularization.Functorial.FormalGroupActions.substAlg, AlgHom.restrictScalars_apply,
    substAlgHom_apply]

theorem substAlg_dLocal {σ τ : Type} [Finite σ] [Finite τ] {a : σ → MvPowerSeries τ K} (ha : ∀ i, constantCoeff (a i) = 0) :
    Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution.IsDegreeLocal (Desingularization.Functorial.FormalGroupActions.substAlg (k := k) (hasSubst_of_constantCoeff_zero ha)) := by
  intro n F
  simp only [Desingularization.Functorial.FormalGroupActions.substAlg_apply]
  rw [truncTotal_subst ha, truncTotal_subst ha]
  congr 3
  ext x
  simp only [coeff_truncTotal_eq_ite, MvPolynomial.coeff_coe]
  split_ifs <;> rfl

theorem constantCoeff_X_inl {R : Type*} [CommRing R] {σ₁ σ₂ : Type} (m : σ₁) :
    constantCoeff (X (Sum.inl m) : MvPowerSeries (σ₁ ⊕ σ₂) R) = 0 := by
  simp

theorem constantCoeff_X_inr {R : Type*} [CommRing R] {σ₁ σ₂ : Type} (m : σ₂) :
    constantCoeff (X (Sum.inr m) : MvPowerSeries (σ₁ ⊕ σ₂) R) = 0 := by
  simp

noncomputable def constantSeriesHom (k K : Type u) [Field k] [Field K] [Algebra k K] (σ : Type) : K →ₐ[k] MvPowerSeries σ K :=
  IsScalarTower.toAlgHom k K _

theorem constantSeriesHom_apply {σ : Type} (f : K) : Desingularization.Functorial.FormalGroupActions.constantSeriesHom k K σ f = C f := by
  show algebraMap K (MvPowerSeries σ K) f = C f
  rw [MvPowerSeries.algebraMap_apply]
  rfl

theorem flatten_C_eq {σ₁ σ₂ : Type} [Fintype σ₁] [Fintype σ₂] (G : MvPowerSeries σ₁ K) :
    Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten (C G : MvPowerSeries σ₂ (MvPowerSeries σ₁ K)) =
      subst (fun m => X (Sum.inl m) : σ₁ → MvPowerSeries (σ₁ ⊕ σ₂) K) G := by
  have ha : ∀ m : σ₁, constantCoeff (X (Sum.inl m) : MvPowerSeries (σ₁ ⊕ σ₂) K) = 0 :=
    fun m => Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inl m
  rw [← Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution.flattenConstAlgHom_apply (k := K),
    ← Desingularization.Functorial.FormalGroupActions.substAlg_apply (k := K) (hasSubst_of_constantCoeff_zero ha)]
  refine Desingularization.Functorial.FormalGroupActions.eq_of_dLocal_of_eq_on_C_X
    Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution.isDegreeLocal_flattenConstAlgHom
    (Desingularization.Functorial.FormalGroupActions.substAlg_dLocal ha) ?_ ?_ G
  · intro f
    rw [Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution.flattenConstAlgHom_apply,
      Desingularization.Functorial.FormalGroupActions.substAlg_apply, flatten_C_C, subst_C]
  · intro j
    rw [Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution.flattenConstAlgHom_apply,
      Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution.flatten_C_X,
      Desingularization.Functorial.FormalGroupActions.substAlg_apply, subst_X (hasSubst_of_constantCoeff_zero ha)]

theorem mapSeries_constantSeriesHom {σ₁ σ₂ : Type} [Fintype σ₁] [Fintype σ₂] (G : MvPowerSeries σ₂ K) :
    Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom (Desingularization.Functorial.FormalGroupActions.constantSeriesHom K K σ₁) G = subst (fun m => X (Sum.inr m) : σ₂ → MvPowerSeries (σ₁ ⊕ σ₂) K) G := by
  have ha : ∀ m : σ₂, constantCoeff (X (Sum.inr m) : MvPowerSeries (σ₁ ⊕ σ₂) K) = 0 :=
    fun m => Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inr m
  rw [← Desingularization.Functorial.FormalGroupActions.substAlg_apply (k := K) (hasSubst_of_constantCoeff_zero ha)]
  refine Desingularization.Functorial.FormalGroupActions.eq_of_dLocal_of_eq_on_C_X
    (Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution.isDegreeLocal_flattenMapAlgHom _)
    (Desingularization.Functorial.FormalGroupActions.substAlg_dLocal ha) ?_ ?_ G
  · intro f
    rw [flattenMapAlgHom_C, Desingularization.Functorial.FormalGroupActions.constantSeriesHom_apply,
      flatten_C_C, Desingularization.Functorial.FormalGroupActions.substAlg_apply, subst_C]
  · intro j
    rw [flattenMapAlgHom_X, Desingularization.Functorial.FormalGroupActions.substAlg_apply,
      subst_X (hasSubst_of_constantCoeff_zero ha)]

theorem mapSeries_map_algebraMap {σ₁ σ₂ : Type} [Fintype σ₁] [Fintype σ₂] (Φ : K →ₐ[k] MvPowerSeries σ₁ K)
    (β : MvPowerSeries σ₂ k) :
    Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom Φ (map (algebraMap k K) β) =
      subst (fun m => X (Sum.inr m) : σ₂ → MvPowerSeries (σ₁ ⊕ σ₂) K) (map (algebraMap k K) β) := by
  rw [← Desingularization.Functorial.FormalGroupActions.mapSeries_constantSeriesHom (σ₁ := σ₁)]
  ext d
  rw [coeff_flattenMapAlgHom, coeff_flattenMapAlgHom, coeff_map, AlgHom.commutes,
    MvPowerSeries.algebraMap_apply, Desingularization.Functorial.FormalGroupActions.constantSeriesHom_apply]

theorem constantCoeff_map_eq_zero {σ : Type} {F : MvPowerSeries σ k} (h : constantCoeff F = 0) :
    constantCoeff (map (algebraMap k K) F) = 0 := by
  rw [constantCoeff_map, h, map_zero]

private theorem isDegreeLocal_comp_aux {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    {φ : MvPowerSeries τ K → MvPowerSeries ρ K} {ψ : MvPowerSeries σ K → MvPowerSeries τ K}
    (hφ : Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution.IsDegreeLocal φ)
    (hψ : Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution.IsDegreeLocal ψ) :
    Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution.IsDegreeLocal (φ ∘ ψ) := by
  intro n F
  simp only [Function.comp]
  rw [hφ n (ψ F), hψ n F, ← hφ n]

theorem doubleCoord_subst_right {σ₁ σ₂ ρ : Type} [Fintype σ₁] [Fintype σ₂] [Fintype ρ] (Φ : K →ₐ[k] MvPowerSeries σ₁ K)
    (τ₂ : K → MvPowerSeries σ₂ K) (β : σ₂ → MvPowerSeries ρ k) (hβ : ∀ i, constantCoeff (β i) = 0) (f : K) :
    _root_.Desingularization.SemistableReduction.BallPresentations.compExpand Φ (fun c => subst (fun i => map (algebraMap k K) (β i)) (τ₂ c)) f =
      subst (Sum.elim (fun m => X (Sum.inl m))
        (fun i => subst (fun m => X (Sum.inr m) : ρ → MvPowerSeries (σ₁ ⊕ ρ) K) (map (algebraMap k K) (β i))))
        (_root_.Desingularization.SemistableReduction.BallPresentations.compExpand Φ τ₂ f) := by
  have hb0 : ∀ i, constantCoeff (map (algebraMap k K) (β i)) = 0 :=
    fun i => Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (hβ i)
  have hr : ∀ m : ρ, constantCoeff (X (Sum.inr m) : MvPowerSeries (σ₁ ⊕ ρ) K) = 0 :=
    fun m => Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inr m
  have hl : ∀ m : σ₁, constantCoeff (X (Sum.inl m) : MvPowerSeries (σ₁ ⊕ ρ) K) = 0 :=
    fun m => Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inl m
  have hR : ∀ x : σ₁ ⊕ σ₂, constantCoeff ((Sum.elim (fun m => X (Sum.inl m))
      (fun i => subst (fun m => X (Sum.inr m) : ρ → MvPowerSeries (σ₁ ⊕ ρ) K)
        (map (algebraMap k K) (β i)))) x) = 0 := by
    rintro (m | i)
    · exact hl m
    · exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hr) hr (hb0 i)
  have hB := hasSubst_of_constantCoeff_zero hb0
  have hRs := hasSubst_of_constantCoeff_zero hR
  rw [compExpand_eq_flattenMapAlgHom, compExpand_eq_flattenMapAlgHom]
  rw [← Desingularization.Functorial.FormalGroupActions.substAlg_apply (k := k) hB,
    ← Desingularization.Functorial.FormalGroupActions.substAlg_apply (k := k) hRs]
  change ((flattenMapAlgHom Φ).comp (Desingularization.Functorial.FormalGroupActions.substAlg (k := k) hB)) (τ₂ f) =
    ((Desingularization.Functorial.FormalGroupActions.substAlg (k := k) hRs).comp (flattenMapAlgHom Φ)) (τ₂ f)
  refine Desingularization.Functorial.FormalGroupActions.eq_of_dLocal_of_eq_on_C_X ?_ ?_ ?_ ?_ _
  · rw [AlgHom.coe_comp]
    exact isDegreeLocal_comp_aux
      (Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution.isDegreeLocal_flattenMapAlgHom Φ)
      (Desingularization.Functorial.FormalGroupActions.substAlg_dLocal hb0)
  · rw [AlgHom.coe_comp]
    exact isDegreeLocal_comp_aux (Desingularization.Functorial.FormalGroupActions.substAlg_dLocal hR)
      (Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution.isDegreeLocal_flattenMapAlgHom Φ)
  · intro a
    simp only [AlgHom.comp_apply, Desingularization.Functorial.FormalGroupActions.substAlg_apply, subst_C,
      flattenMapAlgHom_C]
    rw [Desingularization.Functorial.FormalGroupActions.flatten_C_eq,
      Desingularization.Functorial.FormalGroupActions.flatten_C_eq,
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun m =>
        Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inl (σ₂ := σ₂) (R := K) m) hRs]
    congr 1
    funext m
    rw [subst_X hRs, Sum.elim_inl]
  · intro i
    simp only [AlgHom.comp_apply, Desingularization.Functorial.FormalGroupActions.substAlg_apply, subst_X hB,
      flattenMapAlgHom_X, subst_X hRs, Sum.elim_inr]
    exact Desingularization.Functorial.FormalGroupActions.mapSeries_map_algebraMap Φ (β i)

theorem doubleCoord_subst_left {σ₁ σ₂ ρ : Type} [Fintype σ₁] [Fintype σ₂] [Fintype ρ] (Φ : K →ₐ[k] MvPowerSeries σ₁ K)
    (τ₂ : K → MvPowerSeries σ₂ K) (α : σ₁ → MvPowerSeries ρ K) (hα : ∀ i, constantCoeff (α i) = 0) (f : K) :
    _root_.Desingularization.SemistableReduction.BallPresentations.compExpand (fun c => subst α (Φ c)) τ₂ f =
      subst (Sum.elim (fun i => subst (fun m => X (Sum.inl m) : ρ → MvPowerSeries (ρ ⊕ σ₂) K) (α i))
        (fun m => X (Sum.inr m))) (_root_.Desingularization.SemistableReduction.BallPresentations.compExpand Φ τ₂ f) := by
  have hα' := hasSubst_of_constantCoeff_zero hα
  have hl : ∀ m : ρ, constantCoeff (X (Sum.inl m) : MvPowerSeries (ρ ⊕ σ₂) K) = 0 :=
    fun m => Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inl m
  have hl1 : ∀ m : σ₁, constantCoeff (X (Sum.inl m) : MvPowerSeries (σ₁ ⊕ σ₂) K) = 0 :=
    fun m => Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inl m
  have hL : ∀ x : σ₁ ⊕ σ₂, constantCoeff ((Sum.elim (fun i => subst (fun m => X (Sum.inl m) :
      ρ → MvPowerSeries (ρ ⊕ σ₂) K) (α i)) (fun m => X (Sum.inr m))) x) = 0 := by
    rintro (i | m)
    · exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hl) hl (hα i)
    · exact Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inr m
  have hLs := hasSubst_of_constantCoeff_zero hL
  have hΨ : (fun c => subst α (Φ c)) =
      ⇑((Desingularization.Functorial.FormalGroupActions.substAlg (k := k) hα').comp Φ) := by
    funext c
    simp only [AlgHom.comp_apply, Desingularization.Functorial.FormalGroupActions.substAlg_apply]
  rw [hΨ, compExpand_eq_flattenMapAlgHom, compExpand_eq_flattenMapAlgHom,
    ← Desingularization.Functorial.FormalGroupActions.substAlg_apply (k := k) hLs]
  change (flattenMapAlgHom ((Desingularization.Functorial.FormalGroupActions.substAlg (k := k) hα').comp Φ)) (τ₂ f) =
    ((Desingularization.Functorial.FormalGroupActions.substAlg (k := k) hLs).comp (flattenMapAlgHom Φ)) (τ₂ f)
  refine Desingularization.Functorial.FormalGroupActions.eq_of_dLocal_of_eq_on_C_X
    (Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution.isDegreeLocal_flattenMapAlgHom _) ?_ ?_ ?_ _
  · rw [AlgHom.coe_comp]
    exact isDegreeLocal_comp_aux (Desingularization.Functorial.FormalGroupActions.substAlg_dLocal hL)
      (Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution.isDegreeLocal_flattenMapAlgHom Φ)
  · intro a
    simp only [AlgHom.comp_apply, Desingularization.Functorial.FormalGroupActions.substAlg_apply, flattenMapAlgHom_C]
    rw [Desingularization.Functorial.FormalGroupActions.flatten_C_eq,
      Desingularization.Functorial.FormalGroupActions.flatten_C_eq,
      subst_comp_subst_apply hα' (hasSubst_of_constantCoeff_zero hl),
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hl1) hLs]
    congr 1
    funext m
    rw [subst_X hLs, Sum.elim_inl]
  · intro i
    simp only [AlgHom.comp_apply, Desingularization.Functorial.FormalGroupActions.substAlg_apply,
      flattenMapAlgHom_X, subst_X hLs, Sum.elim_inr]
end

section
open Desingularization.SemistableReduction.BallFamilies.FlattenSeries Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} [Fintype σ]

noncomputable def mulPair (μ : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k σ) {ρ₁ ρ₂ : Type} (α : σ → MvPowerSeries ρ₁ k) (β : σ → MvPowerSeries ρ₂ k)
    (i : σ) : MvPowerSeries (ρ₁ ⊕ ρ₂) k :=
  subst (Sum.elim (fun j => subst (fun m => X (Sum.inl m) : ρ₁ → MvPowerSeries (ρ₁ ⊕ ρ₂) k) (α j))
    (fun j => subst (fun m => X (Sum.inr m) : ρ₂ → MvPowerSeries (ρ₁ ⊕ ρ₂) k) (β j))) (μ.mul i)

theorem constantCoeff_mulPair (μ : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k σ) {ρ₁ ρ₂ : Type} [Finite ρ₁] [Finite ρ₂] {α : σ → MvPowerSeries ρ₁ k}
    {β : σ → MvPowerSeries ρ₂ k} (hα : ∀ i, constantCoeff (α i) = 0) (hβ : ∀ i, constantCoeff (β i) = 0) (i : σ) :
    constantCoeff (Desingularization.Functorial.FormalGroupActions.mulPair μ α β i) = 0 := by
  have hl : ∀ m : ρ₁, constantCoeff (X (Sum.inl m) : MvPowerSeries (ρ₁ ⊕ ρ₂) k) = 0 :=
    fun m => Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inl m
  have hr : ∀ m : ρ₂, constantCoeff (X (Sum.inr m) : MvPowerSeries (ρ₁ ⊕ ρ₂) k) = 0 :=
    fun m => Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inr m
  have hb : ∀ x : σ ⊕ σ, constantCoeff ((Sum.elim
      (fun j => subst (fun m => X (Sum.inl m) : ρ₁ → MvPowerSeries (ρ₁ ⊕ ρ₂) k) (α j))
      (fun j => subst (fun m => X (Sum.inr m) : ρ₂ → MvPowerSeries (ρ₁ ⊕ ρ₂) k) (β j))) x) = 0 := by
    rintro (j | j)
    · exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hl) hl (hα j)
    · exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hr) hr (hβ j)
  unfold Desingularization.Functorial.FormalGroupActions.mulPair
  exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hb) hb (μ.constantCoeff_mul i)

theorem doubleCoord_subst_mulPair (μ : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k σ) (A : Desingularization.Functorial.FormalGroupActions.FormalGroupAction μ K) {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
    (α : σ → MvPowerSeries ρ₁ k) (β : σ → MvPowerSeries ρ₂ k)
    (hα : ∀ i, constantCoeff (α i) = 0) (hβ : ∀ i, constantCoeff (β i) = 0) (f : K) :
    _root_.Desingularization.SemistableReduction.BallPresentations.compExpand (fun c => subst (fun i => map (algebraMap k K) (α i)) (A.coaction c))
        (fun c => subst (fun i => map (algebraMap k K) (β i)) (A.coaction c)) f =
      subst (fun i => map (algebraMap k K) (Desingularization.Functorial.FormalGroupActions.mulPair μ α β i)) (A.coaction f) := by
  have hα0 : ∀ i, constantCoeff (map (algebraMap k K) (α i)) = 0 :=
    fun i => Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (hα i)
  have hβ0 : ∀ i, constantCoeff (map (algebraMap k K) (β i)) = 0 :=
    fun i => Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (hβ i)
  have hlK : ∀ m : ρ₁, constantCoeff (X (Sum.inl m) : MvPowerSeries (ρ₁ ⊕ σ) K) = 0 :=
    fun m => Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inl m
  have hrK : ∀ m : ρ₂, constantCoeff (X (Sum.inr m) : MvPowerSeries (ρ₁ ⊕ ρ₂) K) = 0 :=
    fun m => Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inr m
  have hl2K : ∀ m : ρ₁, constantCoeff (X (Sum.inl m) : MvPowerSeries (ρ₁ ⊕ ρ₂) K) = 0 :=
    fun m => Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inl m
  have hlk : ∀ m : ρ₁, constantCoeff (X (Sum.inl m) : MvPowerSeries (ρ₁ ⊕ ρ₂) k) = 0 :=
    fun m => Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inl m
  have hrk : ∀ m : ρ₂, constantCoeff (X (Sum.inr m) : MvPowerSeries (ρ₁ ⊕ ρ₂) k) = 0 :=
    fun m => Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inr m
  have hL : ∀ x : σ ⊕ σ, constantCoeff ((Sum.elim (fun i => subst (fun m => X (Sum.inl m) :
      ρ₁ → MvPowerSeries (ρ₁ ⊕ σ) K) (map (algebraMap k K) (α i))) (fun m => X (Sum.inr m))) x) = 0 := by
    rintro (i | m)
    · exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hlK) hlK (hα0 i)
    · exact Desingularization.Functorial.FormalGroupActions.constantCoeff_X_inr m
  have hR : ∀ x : ρ₁ ⊕ σ, constantCoeff ((Sum.elim (fun m => X (Sum.inl m))
      (fun i => subst (fun m => X (Sum.inr m) : ρ₂ → MvPowerSeries (ρ₁ ⊕ ρ₂) K)
        (map (algebraMap k K) (β i)))) x) = 0 := by
    rintro (m | i)
    · exact hl2K m
    · exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hrK) hrK (hβ0 i)
  have hbk : ∀ x : σ ⊕ σ, constantCoeff ((Sum.elim
      (fun j => subst (fun m => X (Sum.inl m) : ρ₁ → MvPowerSeries (ρ₁ ⊕ ρ₂) k) (α j))
      (fun j => subst (fun m => X (Sum.inr m) : ρ₂ → MvPowerSeries (ρ₁ ⊕ ρ₂) k) (β j))) x) = 0 := by
    rintro (j | j)
    · exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hlk) hlk (hα j)
    · exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hrk) hrk (hβ j)
  have hLs := hasSubst_of_constantCoeff_zero hL
  have hRs := hasSubst_of_constantCoeff_zero hR
  have hM : HasSubst (fun i => map (algebraMap k K) (μ.mul i)) :=
    hasSubst_of_constantCoeff_zero fun i =>
      Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (μ.constantCoeff_mul i)
  have hΨ : (fun c => subst (fun i => map (algebraMap k K) (α i)) (A.coaction c)) =
      ⇑((Desingularization.Functorial.FormalGroupActions.substAlg (k := k)
        (hasSubst_of_constantCoeff_zero hα0)).comp A.coaction) := by
    funext c
    simp only [AlgHom.comp_apply, Desingularization.Functorial.FormalGroupActions.substAlg_apply]
  rw [hΨ, Desingularization.Functorial.FormalGroupActions.doubleCoord_subst_right _ (⇑A.coaction) β hβ f, ← hΨ,
    Desingularization.Functorial.FormalGroupActions.doubleCoord_subst_left A.coaction (⇑A.coaction) _ hα0 f,
    A.coaction_comp f, subst_comp_subst_apply hM hLs, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun s => constantCoeff_subst_eq_zero hLs hL
      (Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (μ.constantCoeff_mul s))) hRs]
  congr 1
  funext i
  unfold Desingularization.Functorial.FormalGroupActions.mulPair
  rw [map_subst (hasSubst_of_constantCoeff_zero hbk), subst_comp_subst_apply hLs hRs]
  congr 1
  funext s
  rcases s with j | j
  · rw [Sum.elim_inl, Sum.elim_inl, map_subst (hasSubst_of_constantCoeff_zero hlk),
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hlK) hRs]
    congr 1
    funext m
    rw [subst_X hRs, Sum.elim_inl, map_X]
  · rw [Sum.elim_inr, Sum.elim_inr, subst_X hRs, Sum.elim_inr, map_subst (hasSubst_of_constantCoeff_zero hrk)]
    congr 1
    funext m
    rw [map_X]
end

section
open Desingularization.SemistableReduction.BallFamilies.FlattenSeries Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} [Fintype σ]

theorem constantCoeff_inclusionVar {τ : Type} (ι : τ → σ) (i : σ) : constantCoeff (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι i) = 0 := by
  unfold Desingularization.Functorial.FormalGroupActions.inclusionVar
  split_ifs <;> simp

theorem absorbs_of_word (μ : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k σ) (A : Desingularization.Functorial.FormalGroupActions.FormalGroupAction μ K) (l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K))
    (ψ : σ → MvPowerSeries (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).σ k) (ψ' : (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).σ → MvPowerSeries σ k)
    (hψ : ∀ i, constantCoeff (ψ i) = 0) (hψ' : ∀ j, constantCoeff (ψ' j) = 0) (hinv : ∀ i, subst ψ' (ψ i) = X i)
    (hW : ∀ f, (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ f = subst (fun i => map (algebraMap k K) (ψ i)) (A.coaction f))
    (p : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) (ι : Fin p.N → σ) (hp : ∀ f, p.τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction A.coaction ι f) : Desingularization.Functorial.TorusFamilyChains.AbsorbsPresentation l p := by
  classical
  haveI : Fintype (composeList l).σ := by
    have := (composeList l).fin
    exact Fintype.ofFinite _
  have hincl : ∀ i, constantCoeff (inclusionVar (k := k) ι i) = 0 :=
    Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar ι
  have hψm : ∀ i, constantCoeff (map (algebraMap k K) (ψ i)) = 0 :=
    fun i => Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (hψ i)
  have hψ'm : ∀ j, constantCoeff (map (algebraMap k K) (ψ' j)) = 0 :=
    fun j => Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (hψ' j)
  have hinvA : ∀ f, A.coaction f =
      subst (fun j => map (algebraMap k K) (ψ' j)) ((composeList l).τ f) := by
    intro f
    rw [hW, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hψm) (hasSubst_of_constantCoeff_zero hψ'm)]
    have hX : (fun s => subst (fun j => map (algebraMap k K) (ψ' j)) (map (algebraMap k K) (ψ s))) = X := by
      funext s
      rw [← map_subst (hasSubst_of_constantCoeff_zero hψ'), hinv, map_X]
    rw [hX, subst_self]
    rfl
  have hWf : (composeList l).τ = fun c => subst (fun i => map (algebraMap k K) (ψ i)) (A.coaction c) :=
    funext hW
  have hpf : (⇑p.τ) = fun c => subst (fun i => map (algebraMap k K) (inclusionVar (k := k) ι i))
      (A.coaction c) := by
    funext c
    rw [hp]
    rfl
  have hbot : ∀ {ρ : Type} (G : MvPowerSeries ρ k),
      HasCoeffsIn ((⊥ : Subalgebra k K) : Set K) (map (algebraMap k K) G) := by
    intro ρ G d
    rw [coeff_map]
    exact Subalgebra.algebraMap_mem _ _
  have c1 := Desingularization.Functorial.FormalGroupActions.constantCoeff_mulPair μ hψ hincl
  have c2 := Desingularization.Functorial.FormalGroupActions.constantCoeff_mulPair μ hincl hψ
  refine ⟨⟨fun j => map (algebraMap k K) (subst (mulPair μ ψ (inclusionVar (k := k) ι)) (ψ' j)),
      fun j => ⟨hbot _, ?_⟩, ?_⟩,
    ⟨fun j => map (algebraMap k K) (subst (mulPair μ (inclusionVar (k := k) ι) ψ) (ψ' j)),
      fun j => ⟨hbot _, ?_⟩, ?_⟩⟩
  · exact Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero
      (constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero c1) c1 (hψ' j))
  · intro f
    have e1 : compExpand (composeList l).τ p.τ f =
        subst (fun i => map (algebraMap k K) (mulPair μ ψ (inclusionVar (k := k) ι) i)) (A.coaction f) := by
      rw [hWf, hpf]
      exact Desingularization.Functorial.FormalGroupActions.doubleCoord_subst_mulPair μ A ψ _ hψ hincl f
    rw [e1, hinvA f, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hψ'm)
      (hasSubst_of_constantCoeff_zero fun i =>
        Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (c1 i))]
    congr 1
    funext j
    rw [map_subst (hasSubst_of_constantCoeff_zero c1)]
  · exact Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero
      (constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero c2) c2 (hψ' j))
  · intro f
    have e1 : compExpand p.τ (composeList l).τ f =
        subst (fun i => map (algebraMap k K) (mulPair μ (inclusionVar (k := k) ι) ψ i)) (A.coaction f) := by
      rw [hWf, hpf]
      exact Desingularization.Functorial.FormalGroupActions.doubleCoord_subst_mulPair μ A _ ψ hincl hψ f
    rw [e1, hinvA f, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hψ'm)
      (hasSubst_of_constantCoeff_zero fun i =>
        Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (c2 i))]
    congr 1
    funext j
    rw [map_subst (hasSubst_of_constantCoeff_zero c2)]
end

section
open Desingularization.SemistableReduction.BallFamilies.FlattenSeries Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} [Fintype σ]

theorem rename_sumComm {σ₁ σ₂ : Type} (F : MvPowerSeries (σ₂ ⊕ σ₁) K) :
    (fun d => F (Finsupp.equivMapDomain (Equiv.sumComm σ₁ σ₂) d)) =
      rename (Equiv.sumComm σ₂ σ₁) F := by
  funext d
  have hd : d = Finsupp.embDomain (Equiv.sumComm σ₂ σ₁).toEmbedding
      (Finsupp.equivMapDomain (Equiv.sumComm σ₁ σ₂) d) := by
    ext x
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    have : (⇑(Equiv.sumComm σ₂ σ₁).toEmbedding ∘ ⇑(Equiv.sumComm σ₁ σ₂)) = id := by
      funext y
      rcases y with y | y <;> rfl
    rw [this, Finsupp.mapDomain_id]
  change coeff (Finsupp.equivMapDomain (Equiv.sumComm σ₁ σ₂) d) F =
    coeff d (rename (Equiv.sumComm σ₂ σ₁) F)
  conv_rhs => rw [hd]
  exact (coeff_embDomain_rename (Equiv.sumComm σ₂ σ₁).toEmbedding F _).symm

theorem commute_of_normal (μ : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k σ) (A : Desingularization.Functorial.FormalGroupActions.FormalGroupAction μ K) {p q : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K} (α : Fin p.N → σ) (β : Fin q.N → σ)
    (hp : ∀ f, p.τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction A.coaction α f) (hq : ∀ f, q.τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction A.coaction β f)
    (γ : Fin q.N → MvPowerSeries (Fin p.N ⊕ Fin q.N) k)
    (hγ1 : ∀ i (d : (Fin p.N ⊕ Fin q.N) →₀ ℕ), (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 →
      coeff d (γ i) = coeff d (X (Sum.inr i)))
    (hγ2 : ∀ i (d : (Fin p.N ⊕ Fin q.N) →₀ ℕ), (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (γ i) = 0)
    (hnorm : ∀ i, subst (fun m => X (Sum.swap m)) (Desingularization.Functorial.FormalGroupActions.mulPair μ (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) β) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) α) i) =
      subst (Sum.elim (fun m => X (Sum.inl m)) γ) (Desingularization.Functorial.FormalGroupActions.mulPair μ (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) α) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) β) i)) :
    _root_.Desingularization.SemistableReduction.BallPresentations.Commutes (⊥ : Subalgebra k K) p q := by
  classical
  have hpf : (⇑p.τ) = fun c => subst (fun i => map (algebraMap k K) (inclusionVar (k := k) α i))
      (A.coaction c) := by
    funext c
    rw [hp]
    rfl
  have hqf : (⇑q.τ) = fun c => subst (fun i => map (algebraMap k K) (inclusionVar (k := k) β i))
      (A.coaction c) := by
    funext c
    rw [hq]
    rfl
  have hγ0 : ∀ i, constantCoeff (γ i) = 0 := fun i => by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact hγ2 i 0 (by simp)
  have hiα := Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar (k := k) α
  have hiβ := Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar (k := k) β
  refine ⟨fun i => map (algebraMap k K) (γ i), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro d
    rw [coeff_map]
    exact Subalgebra.algebraMap_mem _ _
  · intro d hd
    rw [coeff_map, hγ1 i d hd, ← coeff_map, map_X]
  · intro i d hd
    rw [coeff_map, hγ2 i d hd, map_zero]
  · intro f
    have c1 := Desingularization.Functorial.FormalGroupActions.constantCoeff_mulPair μ hiβ hiα
    have c2 := Desingularization.Functorial.FormalGroupActions.constantCoeff_mulPair μ hiα hiβ
    have hG : ∀ x, constantCoeff ((Sum.elim (fun i => X (Sum.inl i))
        (fun i => map (algebraMap k K) (γ i)) : Fin p.N ⊕ Fin q.N → MvPowerSeries (Fin p.N ⊕ Fin q.N) K) x) = 0 := by
      rintro (i | i)
      · simp
      · exact Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (hγ0 i)
    have hGk : ∀ x, constantCoeff ((Sum.elim (fun m => X (Sum.inl m)) γ :
        Fin p.N ⊕ Fin q.N → MvPowerSeries (Fin p.N ⊕ Fin q.N) k) x) = 0 := by
      rintro (m | m)
      · simp
      · exact hγ0 m
    have hsw : ∀ m : Fin q.N ⊕ Fin p.N,
        constantCoeff (X (Sum.swap m) : MvPowerSeries (Fin p.N ⊕ Fin q.N) k) = 0 := by
      intro m
      simp
    rw [Desingularization.Functorial.FormalGroupActions.rename_sumComm, hpf, hqf,
      Desingularization.Functorial.FormalGroupActions.doubleCoord_subst_mulPair μ A _ _ hiβ hiα f,
      Desingularization.Functorial.FormalGroupActions.doubleCoord_subst_mulPair μ A _ _ hiα hiβ f,
      rename_eq_subst,
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun i =>
        Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (c1 i)) (HasSubst.X_comp _),
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun i =>
        Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (c2 i))
        (hasSubst_of_constantCoeff_zero hG)]
    congr 1
    funext i
    have e2 := congrArg (map (algebraMap k K)) (hnorm i)
    rw [map_subst (hasSubst_of_constantCoeff_zero hsw), map_subst (hasSubst_of_constantCoeff_zero hGk)] at e2
    convert e2 using 2
    · funext m
      simp [map_X]
    · funext m
      rcases m with m | m <;> simp [map_X]
end

end Desingularization.Functorial.FormalGroupActions
