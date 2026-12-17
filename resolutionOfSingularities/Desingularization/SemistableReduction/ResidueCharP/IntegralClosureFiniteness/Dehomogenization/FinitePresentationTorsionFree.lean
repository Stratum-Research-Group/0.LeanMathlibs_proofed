import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.Dehomogenization.Dehomogenization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

open MvPolynomial IsLocalRing

section
variable {O : Type*} [CommRing O] {τ ι : Type*}

noncomputable def dehomogenizePi (O : Type*) [CommRing O] (τ ι : Type*) :
    (ι → MvPolynomial (Option τ) O) →ₗ[O] (ι → MvPolynomial τ O) :=
  (dehomogenize O τ).toLinearMap.compLeft ι

theorem dehomogenizePi_apply (f : ι → MvPolynomial (Option τ) O) (i : ι) : dehomogenizePi O τ ι f i = dehomogenize O τ (f i) := rfl

theorem dehomogenizePi_smul (c : MvPolynomial (Option τ) O) (f : ι → MvPolynomial (Option τ) O) :
    dehomogenizePi O τ ι (c • f) = dehomogenize O τ c • dehomogenizePi O τ ι f := by
  funext i
  simp [dehomogenizePi_apply]

noncomputable def homogeneousComapDehomogenize (M : Submodule (MvPolynomial τ O) (ι → MvPolynomial τ O)) (d : ℕ) :
    Submodule O (ι → MvPolynomial (Option τ) O) :=
  Submodule.pi Set.univ (fun _ => homogeneousSubmodule (Option τ) O d) ⊓ (M.restrictScalars O).comap (dehomogenizePi O τ ι)

theorem mem_homogeneousComapDehomogenize {M : Submodule (MvPolynomial τ O) (ι → MvPolynomial τ O)} {d : ℕ} {f : ι → MvPolynomial (Option τ) O} :
    f ∈ homogeneousComapDehomogenize M d ↔ (∀ i, (f i).IsHomogeneous d) ∧ dehomogenizePi O τ ι f ∈ M := by
  simp [homogeneousComapDehomogenize, Submodule.mem_pi]

end

section
variable {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O] {τ ι : Type*}

theorem mem_homogeneousComapDehomogenize_of_smul_mem (M : Submodule (MvPolynomial τ O) (ι → MvPolynomial τ O))
    (hsat : ∀ (a : O) (x : ι → MvPolynomial τ O), a ≠ 0 → a • x ∈ M → x ∈ M) (d : ℕ) (a : O)
    (x : ι → MvPolynomial (Option τ) O) (ha : a ≠ 0) (h : a • x ∈ homogeneousComapDehomogenize M d) : x ∈ homogeneousComapDehomogenize M d := by
  rw [mem_homogeneousComapDehomogenize] at h ⊢
  exact ⟨fun i => isHomogeneous_of_smul_isHomogeneous ha (h.1 i), hsat a _ ha (by rw [← map_smul]; exact h.2)⟩

theorem homogeneousComapDehomogenize_fg [Finite τ] [Finite ι] (M : Submodule (MvPolynomial τ O) (ι → MvPolynomial τ O))
    (hsat : ∀ (a : O) (x : ι → MvPolynomial τ O), a ≠ 0 → a • x ∈ M → x ∈ M) (d : ℕ) : (homogeneousComapDehomogenize M d).FG :=
  fg_of_le_fg_of_saturated _ _ (Submodule.fg_pi fun _ => homogeneousSubmodule_fg (Option τ) O d) inf_le_left (mem_homogeneousComapDehomogenize_of_smul_mem M hsat d)

theorem homogeneousComapDehomogenize_le_span_of_residue_span [Finite τ] [Fintype ι] (M : Submodule (MvPolynomial τ O) (ι → MvPolynomial τ O))
    (hsat : ∀ (a : O) (x : ι → MvPolynomial τ O), a ≠ 0 → a • x ∈ M → x ∈ M)
    (t : Finset (ι → MvPolynomial (Option τ) (ResidueField O)))
    (dg : (ι → MvPolynomial (Option τ) (ResidueField O)) → ℕ)
    (g : (ι → MvPolynomial (Option τ) (ResidueField O)) → ι → MvPolynomial (Option τ) O)
    (hgH : ∀ y ∈ t, g y ∈ homogeneousComapDehomogenize M (dg y)) (hgred : ∀ y ∈ t, (fun i => map (residue O) (g y i)) = y)
    (hspan : ∀ d, ∀ h ∈ homogeneousComapDehomogenize M d, (fun i => map (residue O) (h i)) ∈
      Submodule.span (MvPolynomial (Option τ) (ResidueField O)) (t : Set (ι → MvPolynomial (Option τ) (ResidueField O))))
    (d : ℕ) :
    homogeneousComapDehomogenize M d ≤ (Submodule.span (MvPolynomial (Option τ) O)
      (g '' (t : Set (ι → MvPolynomial (Option τ) (ResidueField O))))).restrictScalars O := by
  classical
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal O) (homogeneousComapDehomogenize_fg M hsat d)
    (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  intro h hh
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (hspan d h hh)
  choose l hl using fun y => MvPolynomial.map_surjective (residue O) IsLocalRing.residue_surjective (c y)
  let r : (ι → MvPolynomial (Option τ) (ResidueField O)) → MvPolynomial (Option τ) O :=
    fun y => if dg y ≤ d then homogeneousComponent (d - dg y) (l y) else 0
  have hr1 : ∀ y, dg y ≤ d → r y = homogeneousComponent (d - dg y) (l y) := fun y hy => if_pos hy
  have hr0 : ∀ y, ¬ dg y ≤ d → r y = 0 := fun y hy => if_neg hy
  have hterm : ∀ y ∈ t, r y • g y ∈ homogeneousComapDehomogenize M d := by
    intro y hy
    have hg := mem_homogeneousComapDehomogenize.1 (hgH y hy)
    by_cases hle : dg y ≤ d
    · rw [mem_homogeneousComapDehomogenize]
      refine ⟨fun i => ?_, ?_⟩
      · have h3 := (homogeneousComponent_isHomogeneous (d - dg y) (l y)).mul (hg.1 i)
        rw [Nat.sub_add_cancel hle] at h3
        rw [Pi.smul_apply, smul_eq_mul, hr1 y hle]
        exact h3
      · rw [dehomogenizePi_smul]; exact M.smul_mem _ hg.2
    · rw [hr0 y hle, zero_smul]; exact zero_mem _
  have hh1H : ∑ y ∈ t, r y • g y ∈ homogeneousComapDehomogenize M d := Submodule.sum_mem _ hterm
  have hh1G : ∑ y ∈ t, r y • g y ∈ (Submodule.span (MvPolynomial (Option τ) O)
      (g '' (t : Set (ι → MvPolynomial (Option τ) (ResidueField O))))).restrictScalars O := by
    rw [Submodule.restrictScalars_mem]
    exact Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem g hy))
  have hdiff : h - ∑ y ∈ t, r y • g y ∈ homogeneousComapDehomogenize M d := Submodule.sub_mem _ hh hh1H
  have hred : ∀ i, map (residue O) ((h - ∑ y ∈ t, r y • g y) i) = 0 := by
    intro i
    have hi : map (residue O) (h i) = ∑ y ∈ t, c y * y i := by
      have h4 := congrFun hc i
      rw [Finset.sum_apply] at h4
      exact h4.symm
    have hhom : (map (residue O) (h i)).IsHomogeneous d := ((mem_homogeneousComapDehomogenize.1 hh).1 i).map _
    have h2 : map (residue O) (h i) = ∑ y ∈ t, map (residue O) (r y) * y i := by
      rw [← homogeneousComponent_eq_self hhom, hi, map_sum]
      apply Finset.sum_congr rfl
      intro y hy
      have hy' : (y i).IsHomogeneous (dg y) := by
        have h5 := ((mem_homogeneousComapDehomogenize.1 (hgH y hy)).1 i).map (residue O)
        rwa [congrFun (hgred y hy) i] at h5
      rw [homogeneousComponent_mul_of_isHomogeneous d (dg y) (c y) (y i) hy']
      by_cases hle : dg y ≤ d
      · rw [if_pos hle, hr1 y hle, map_homogeneousComponent, hl]
      · rw [if_neg hle, hr0 y hle, map_zero, zero_mul]
    rw [Pi.sub_apply, map_sub, h2, Finset.sum_apply, map_sum, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Pi.smul_apply, smul_eq_mul, map_mul, congrFun (hgred y hy) i]
  obtain ⟨a, ham, f', hf'⟩ := exists_mem_maximalIdeal_eq_smul_of_coeff_mem_maximalIdeal (h - ∑ y ∈ t, r y • g y) (fun i m => by
    have h6 := congrArg (coeff m) (hred i)
    rw [coeff_map, MvPolynomial.coeff_zero_apply] at h6
    exact (IsLocalRing.residue_eq_zero_iff _).1 h6)
  have hmem : h - ∑ y ∈ t, r y • g y ∈ maximalIdeal O • homogeneousComapDehomogenize M d := by
    by_cases ha : a = 0
    · rw [hf', ha, zero_smul]; exact zero_mem _
    · rw [hf'] at hdiff ⊢
      exact Submodule.smul_mem_smul ham (mem_homogeneousComapDehomogenize_of_smul_mem M hsat d a f' ha hdiff)
  have hsplit : h = ∑ y ∈ t, r y • g y + (h - ∑ y ∈ t, r y • g y) := by abel
  rw [hsplit]
  exact Submodule.add_mem_sup hh1G hmem

theorem submodule_fg_of_saturated [Finite τ] [Fintype ι] (M : Submodule (MvPolynomial τ O) (ι → MvPolynomial τ O))
    (hsat : ∀ (a : O) (x : ι → MvPolynomial τ O), a ≠ 0 → a • x ∈ M → x ∈ M) : M.FG := by
  classical
  obtain ⟨t, hts, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    {y : ι → MvPolynomial (Option τ) (ResidueField O) | ∃ d, ∃ h ∈ homogeneousComapDehomogenize M d, (fun i => map (residue O) (h i)) = y}).1
    (IsNoetherian.noetherian (Submodule.span (MvPolynomial (Option τ) (ResidueField O)) _))
  have hex : ∀ y, y ∈ t → ∃ d, ∃ h, h ∈ homogeneousComapDehomogenize M d ∧ (fun i => map (residue O) (h i)) = y := fun y hy => by
    obtain ⟨d, h, hh, e⟩ := hts hy
    exact ⟨d, h, hh, e⟩
  choose! dg g hgH hgred using hex
  have key := homogeneousComapDehomogenize_le_span_of_residue_span M hsat t dg g hgH hgred (fun d h hh => by
    rw [← hspan]; exact Submodule.subset_span ⟨d, h, hh, rfl⟩)
  have hmap : ∀ x ∈ Submodule.span (MvPolynomial (Option τ) O) (g '' (t : Set (ι → MvPolynomial (Option τ) (ResidueField O)))),
      dehomogenizePi O τ ι x ∈ Submodule.span (MvPolynomial τ O)
        ((fun y => dehomogenizePi O τ ι (g y)) '' (t : Set (ι → MvPolynomial (Option τ) (ResidueField O)))) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [dehomogenizePi_smul]; exact Submodule.smul_mem _ _ hx
  have hM : M = Submodule.span (MvPolynomial τ O)
      ((fun y => dehomogenizePi O τ ι (g y)) '' (t : Set (ι → MvPolynomial (Option τ) (ResidueField O)))) := by
    apply le_antisymm
    · intro m hm
      obtain ⟨d, h, hh, hδ⟩ := exists_forall_isHomogeneous_dehomogenize_eq m
      have hm' : dehomogenizePi O τ ι h = m := funext hδ
      have hH : h ∈ homogeneousComapDehomogenize M d := mem_homogeneousComapDehomogenize.2 ⟨hh, by rw [hm']; exact hm⟩
      have hG := key d hH
      rw [Submodule.restrictScalars_mem] at hG
      rw [← hm']
      exact hmap h hG
    · rw [Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      exact (mem_homogeneousComapDehomogenize.1 (hgH y hy)).2
  rw [hM]
  exact Submodule.fg_span ((t.finite_toSet).image _)

end

theorem finitePresentation_of_finite_torsionFree_mvPolynomial : FinitePresentationOfFiniteTorsionFreeMvPolynomial.{u} := by
  intro O _ _ _ N Q _ _ _ _ hfin ht
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (MvPolynomial (Fin N) O) Q
  refine Module.finitePresentation_of_surjective f hf (submodule_fg_of_saturated _ ?_)
  intro a x ha hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [LinearMap.map_smul_of_tower] at hx
  exact (ht a _ hx).resolve_left ha

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
