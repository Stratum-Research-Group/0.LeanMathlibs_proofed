import Desingularization.SemistableReduction.InitialFrames.GaussNormReduction
import Desingularization.SemistableReduction.InitialFrames.FiniteTatePresentations
import Desingularization.BoundedPowerSeries.ImagesClosure
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TensorLiftHulls

section
variable {P : Type u} [NormedField P]

lemma supp_finset_prod {σ ι : Type} [DecidableEq σ] [DecidableEq ι] (s : Finset ι) (n : ι → ℕ)
    (g : ι → MvPowerSeries σ P) (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (n i) (g i)) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (∑ i ∈ s, n i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_zero_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem eq_zero_of_subst_eq_zero_of_jacobian_ne_zero {j : ℕ} {τ : Type} {w : Fin j → MvPowerSeries (Fin j) P}
    (hw0 : ∀ i, constantCoeff (w i) = 0) (hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w) ≠ 0)
    {ρ : Fin j → MvPowerSeries τ P} (hρ0 : ∀ l, constantCoeff (ρ l) = 0)
    (hs : ∀ i, subst ρ (w i) = 0) : ρ = 0 := by
  classical
  have ha : HasSubst ρ := hasSubst_of_constantCoeff_zero hρ0
  set L : Matrix (Fin j) (Fin j) P := Matrix.of fun a b => coeff (Finsupp.single b 1) (w a) with hLdef
  have hL : L.det ≠ 0 := by
    have : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w) = L.det := by
      unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
      rw [RingHom.map_det]
      congr 1
      ext a b
      simp [hLdef, RingHom.mapMatrix_apply, Matrix.map_apply, ← coeff_zero_eq_constantCoeff_apply,
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
    rwa [this] at hjac
  suffices H : ∀ d : ℕ, ∀ l J, J.degree = d → coeff J (ρ l) = 0 by
    funext l; ext J; simpa using H _ l J rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro l J hJ
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : J = 0 := (Finsupp.degree_eq_zero_iff J).1 hJ
    subst this
    simpa [coeff_zero_eq_constantCoeff_apply] using hρ0 l
  · have hsupp : ∀ s, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast d (ρ s) := fun s J' hJ' => IH _ hJ' s J' rfl
    have key : ∀ i, ∑ l, L i l * coeff J (ρ l) = 0 := by
      intro i
      have h := congrArg (coeff J) (hs i)
      rw [coeff_subst ha, map_zero] at h
      rw [← h]
      symm
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image fun l => Finsupp.single l 1) ?_]
      · rw [Finset.sum_image (fun a _ b _ hab => Finsupp.single_left_injective one_ne_zero hab)]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [hLdef, Finsupp.prod_single_index, smul_eq_mul]
      · intro D hD
        simp only [Function.mem_support, ne_eq] at hD
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
        rw [Finsupp.range_single_one]
        show D.degree = 1
        by_contra hD1
        apply hD
        rcases Nat.lt_or_gt_of_ne hD1 with h0 | h2
        · have : D = 0 := (Finsupp.degree_eq_zero_iff D).1 (by omega)
          subst this
          simp [coeff_zero_eq_constantCoeff_apply, hw0 i]
        · have hS := supp_finset_prod D.support (fun s => d * D s) (fun s => ρ s ^ D s)
            (fun s _ => (hsupp s).pow (D s))
          rw [← Finset.mul_sum, ← Finsupp.degree_apply] at hS
          have : coeff J (D.prod fun s e => ρ s ^ e) = 0 := hS J (by
            rw [hJ]
            calc d = d * 1 := (mul_one d).symm
              _ < d * D.degree := Nat.mul_lt_mul_of_pos_left h2 hd)
          rw [this, smul_zero]
    have hv := Matrix.eq_zero_of_mulVec_eq_zero hL (v := fun l => coeff J (ρ l))
      (by funext i; simpa [Matrix.mulVec, dotProduct] using key i)
    exact congrFun hv l

end

section
variable {R : Type u} [CommRing R]

theorem subst_eq_subst_restrictFiber {n j : ℕ} {τ : Type} (ρ : Fin n → MvPowerSeries τ R)
    (h0 : ∀ l, constantCoeff (ρ l) = 0) (hb : ∀ l : Fin n, (l : ℕ) < j → ρ l = 0)
    (f : MvPowerSeries (Fin n) R) :
    subst ρ f = subst (fun v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => ρ v.1) (restrictToFrameVariables (j := j) f) := by
  classical
  have ha : HasSubst ρ := hasSubst_of_constantCoeff_zero h0
  have hb' : HasSubst (fun v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => ρ v.1) := hasSubst_of_constantCoeff_zero fun v => h0 _
  ext e
  rw [coeff_subst ha, coeff_subst hb']
  set g := fun D : Fin n →₀ ℕ => coeff D f • coeff e (D.prod fun s k => ρ s ^ k) with hg
  have hinj : Function.Injective (Finsupp.mapDomain (M := ℕ) (Subtype.val : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Fin n)) :=
    Finsupp.mapDomain_injective Subtype.val_injective
  have hsupp : Function.support g ⊆ Set.range (Finsupp.mapDomain (M := ℕ) (Subtype.val : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Fin n)) := by
    intro D hD
    by_contra hnot
    apply hD
    have hns : ¬ ((D.support : Set (Fin n)) ⊆ Set.range (Subtype.val : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Fin n)) :=
      fun hsub => hnot ⟨_, Finsupp.mapDomain_comapDomain _ Subtype.val_injective D hsub⟩
    obtain ⟨s, hs, hsn⟩ := Set.not_subset.1 hns
    have hsj : (s : ℕ) < j := by
      by_contra h; exact hsn ⟨⟨s, not_lt.1 h⟩, rfl⟩
    have hs' : s ∈ D.support := hs
    simp only [hg]
    rw [Finsupp.prod, Finset.prod_eq_zero hs' (by rw [hb s hsj, zero_pow (Finsupp.mem_support_iff.1 hs')]),
      map_zero, smul_zero]
  calc ∑ᶠ D, g D = ∑ᶠ D ∈ Set.univ, g D := (finsum_mem_univ g).symm
    _ = ∑ᶠ D ∈ Set.univ ∩ Function.support g, g D := (finsum_mem_inter_support g _).symm
    _ = ∑ᶠ D ∈ Set.range (Finsupp.mapDomain (M := ℕ) (Subtype.val : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Fin n)) ∩
          Function.support g, g D := by
        rw [Set.univ_inter, Set.inter_eq_right.2 hsupp]
    _ = ∑ᶠ D ∈ Set.range (Finsupp.mapDomain (M := ℕ) (Subtype.val : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Fin n)), g D :=
        finsum_mem_inter_support g _
    _ = ∑ᶠ E, g (Finsupp.mapDomain Subtype.val E) := finsum_mem_range hinj
    _ = _ := by
        refine finsum_congr fun E => ?_
        simp only [hg]
        rw [Finsupp.prod_mapDomain_index_inj Subtype.val_injective]
        rfl

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

theorem isBounded_subst_and_supN_le {ι τ : Type} [Fintype ι] {a : ι → MvPowerSeries τ Q}
    (ha1 : ∀ i, CoeffsNormLeOne (a i)) (ha0 : ∀ i, constantCoeff (a i) = 0) {g : MvPowerSeries ι Q}
    (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst a g) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (subst a g) ≤ Desingularization.NonarchimedeanAnalysis.supNorm g := by
  have h := fun e => Desingularization.PolydiscAutomorphisms.SubstitutionInverse.norm_coeff_subst_le_of_norm_coeff_le_one (fun i I => ha1 i I) ha0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg g)
    (fun I => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hg I) e
  exact ⟨⟨_, h⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg g) h⟩

end
end Desingularization.SemistableReduction.AffinoidFrames.TensorLiftHulls
