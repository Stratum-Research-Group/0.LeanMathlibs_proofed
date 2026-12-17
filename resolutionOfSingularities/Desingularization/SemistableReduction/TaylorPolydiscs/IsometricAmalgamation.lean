import Desingularization.SemistableReduction.TaylorPolydiscs.IsometricGraphPoint
open scoped NNReal TensorProduct
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.GaussValuation

lemma map_map_eq_map_comp {σ : Type} {R H A : Type u} [CommRing R] [CommRing H] [CommRing A] (f : H →+* A)
    (ι : R →+* H) (g : MvPowerSeries σ R) : map f (map ι g) = map (f.comp ι) g := by
  rw [MvPowerSeries.map_comp]; rfl

section
variable {j : ℕ} {P : Type u} [NormedField P] {p : ℕ} {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O}
  {Kh : Subfield G.E} {γ : ℝ} (L : TowerLevel p G β Kh γ)

def PointCountBound (l : ℝ) : Prop :=
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (ι : G.E →+* H)
    (x : Fin j → H), IsIsometric ι → ‖x‖ ≤ l →
    {e | ∃ T, L.IsGraphPoint ι x e T}.encard ≤ (p ^ L.r : ℕ) ∧
    (IsAlgClosed H → {e | ∃ T, L.IsGraphPoint ι x e T}.encard = (p ^ L.r : ℕ))

theorem exists_isGraphPoint_of_isometric_amalgamation {l : ℝ} (hl : 0 ≤ l) (hcount : PointCountBound L l)
    {H₁ H₂ A : Type u} [NormedField H₁] [IsUltrametricDist H₁] [CompleteSpace H₁] [IsAlgClosed H₁]
    [NormedField H₂] [IsUltrametricDist H₂] [CompleteSpace H₂] [IsAlgClosed H₂]
    [NormedField A] [IsUltrametricDist A] [CompleteSpace A]
    (f₁ : H₁ →+* A) (f₂ : H₂ →+* A) (hf₁ : IsIsometric f₁) (hf₂ : IsIsometric f₂) (ι₁ : G.E →+* H₁)
    (ι₂ : G.E →+* H₂) (hι₁ : IsIsometric ι₁) (hι₂ : IsIsometric ι₂) (hι : f₁.comp ι₁ = f₂.comp ι₂)
    (x₁ : Fin j → H₁) (x₂ : Fin j → H₂) (hx₁ : ‖x₁‖ ≤ l) (hx₂ : ‖x₂‖ ≤ l)
    (hx : ∀ m, f₁ (x₁ m) = f₂ (x₂ m)) {e : Fin j → H₁} {T : G.E →+* H₁} (h : L.IsGraphPoint ι₁ x₁ e T) :
    ∃ e' T', L.IsGraphPoint ι₂ x₂ e' T' ∧ f₂.comp T' = f₁.comp T := by
  classical
  have hιA : IsIsometric (f₁.comp ι₁) := fun a => by rw [RingHom.comp_apply, hf₁, hι₁]
  have hxA : ‖(fun m => f₁ (x₁ m))‖ ≤ l := (pi_norm_le_iff_of_nonneg hl).2 fun m => by
    rw [hf₁]; exact (norm_le_pi_norm x₁ m).trans hx₁
  have hA := (hcount A (f₁.comp ι₁) (fun m => f₁ (x₁ m)) hιA hxA).1
  have h1 := (hcount H₁ ι₁ x₁ hι₁ hx₁).2 inferInstance
  have h2 := (hcount H₂ ι₂ x₂ hι₂ hx₂).2 inferInstance
  have hfin : {e | ∃ T, L.IsGraphPoint (f₁.comp ι₁) (fun m => f₁ (x₁ m)) e T}.Finite :=
    Set.finite_of_encard_le_coe hA
  have inj₁ : Function.Injective (fun (e : Fin j → H₁) m => f₁ (e m)) :=
    fun a b hab => funext fun m => f₁.injective (congr_fun hab m)
  have inj₂ : Function.Injective (fun (e : Fin j → H₂) m => f₂ (e m)) :=
    fun a b hab => funext fun m => f₂.injective (congr_fun hab m)
  have sub1 : (fun (e : Fin j → H₁) m => f₁ (e m)) '' {e | ∃ T, L.IsGraphPoint ι₁ x₁ e T} ⊆
      {e | ∃ T, L.IsGraphPoint (f₁.comp ι₁) (fun m => f₁ (x₁ m)) e T} := by
    rintro _ ⟨e, ⟨T, hT⟩, rfl⟩
    exact ⟨_, isGraphPoint_map_of_isIsometric L f₁ hf₁ hT⟩
  have sub2 : (fun (e : Fin j → H₂) m => f₂ (e m)) '' {e | ∃ T, L.IsGraphPoint ι₂ x₂ e T} ⊆
      {e | ∃ T, L.IsGraphPoint (f₁.comp ι₁) (fun m => f₁ (x₁ m)) e T} := by
    rintro _ ⟨e, ⟨T, hT⟩, rfl⟩
    have := isGraphPoint_map_of_isIsometric L f₂ hf₂ hT
    rw [← hι] at this
    have hx' : (fun m => f₂ (x₂ m)) = fun m => f₁ (x₁ m) := funext fun m => (hx m).symm
    rw [hx'] at this
    exact ⟨_, this⟩
  have eq1 := (hfin.subset sub1).eq_of_subset_of_encard_le sub1
    (hA.trans (by rw [inj₁.encard_image, h1]))
  have eq2 := (hfin.subset sub2).eq_of_subset_of_encard_le sub2
    (hA.trans (by rw [inj₂.encard_image, h2]))
  have hmem : (fun m => f₁ (e m)) ∈
      (fun (e : Fin j → H₂) m => f₂ (e m)) '' {e | ∃ T, L.IsGraphPoint ι₂ x₂ e T} := by
    rw [eq2, ← eq1]; exact ⟨e, ⟨T, h⟩, rfl⟩
  obtain ⟨e', ⟨T', hT'⟩, he'⟩ := hmem
  refine ⟨e', T', hT', ?_⟩
  ext a
  simp only [RingHom.comp_apply]
  rw [hT'.2.2 a, h.2.2 a, ← evalAt_map_of_isIsometric f₂ hf₂, ← evalAt_map_of_isIsometric f₁ hf₁, map_map_eq_map_comp, map_map_eq_map_comp, hι]
  exact congrArg (fun y => Desingularization.NonarchimedeanAnalysis.evalTsum y (map (f₂.comp ι₂) (G.taylor a))) he'

end

lemma exists_tensorProduct_hom_tmul_eq_mul {E H : Type u} [Field E] [Field H] (Kh : Subfield E) (ι₁ ι₂ : E →+* H)
    (hag : ∀ a ∈ Kh, ι₁ a = ι₂ a) : ∃ t : E ⊗[Kh] E →+* H, ∀ a b, t (a ⊗ₜ b) = ι₁ a * ι₂ b := by
  let _ : Algebra Kh H := (ι₁.comp Kh.subtype).toAlgebra
  let f : E →ₐ[Kh] H := { ι₁ with commutes' := fun c => rfl }
  let g : E →ₐ[Kh] H := { ι₂ with commutes' := fun c => (hag c c.2).symm }
  refine ⟨(Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).toRingHom, fun a b => ?_⟩
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul]
  rfl

lemma norm_eval₂_le_of_isGaussPoint {j : ℕ} {C H H' : Type u} [CommRing C] [NormedField H] [IsUltrametricDist H]
    [NormedField H'] (t : C →+* H) (t' : C →+* H') (Om' : Subfield H') (ht : ∀ w, ‖t w‖ = ‖t' w‖)
    (hm : ∀ w, t' w ∈ Om') {l : ℝ} (x : Fin j → H) (x' : Fin j → H') (hx : ∀ m, ‖x m‖ = l)
    (hg : IsGaussPoint Om' l x') (F : MvPolynomial (Fin j) C) :
    ‖MvPolynomial.eval₂ t x F‖ ≤ ‖MvPolynomial.eval₂ t' x' F‖ := by
  rw [MvPolynomial.eval₂_eq]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro d _
  have hG := hg.2 (MvPolynomial.map t' F) (fun I => by rw [MvPolynomial.coeff_map]; exact hm _) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval_map] at hG
  rw [norm_mul, norm_prod, ht]
  have : ∏ i ∈ d.support, ‖x i ^ d i‖ = l ^ d.degree := by
    simp only [norm_pow, hx, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]
  rw [this]
  exact hG

end Desingularization.SemistableReduction.UniversalPolydiscs.GaussValuation
