import Desingularization.SemistableReduction.SncBlowups.ConormalMinors
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem one_mem_mulInvIdeal_of_isCutOutByBoundary {ξ R : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {c : ℕ} {y : Fin c → K}
    (hρ : IsResidueMap ξ ρ) (hy : IsMinimalGeneratingSystem ξ y) (hRξ : R ≤ ξ) (hRloc : IsLocalizationOf R ξ) {π : Desingularization.LogRegularModels.IdealSheaf k K}
    (hcut : IsCutOutByBoundary π ξ R 0 c) {R' : Subalgebra k K'} (hRR' : residueImage ρ R ≤ R') :
    (1 : K') ∈ mulInvIdeal R' (conormalMinors ρ y (closureIdeal ξ R)) := by
  classical
  obtain ⟨C, b, -, hr, hcl⟩ := hcut
  have : IsEmpty (Fin C.r) := by rw [hr]; exact Fin.isEmpty'
  rw [Set.range_eq_empty, Set.empty_union] at hcl
  set Y : Fin c → K := fun l => C.y (b l) with hYdef
  have hY : ∀ f ∈ closureIdeal ξ R, ∃ r : Fin c → R, f = ∑ i, (r i : K) * Y i := by
    intro f hf
    rw [hcl] at hf
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hf
    exact ⟨r, by rw [← hr]; simp only [Subalgebra.smul_def, smul_eq_mul, Y]⟩
  have hYcl : ∀ i, Y i ∈ closureIdeal ξ R := fun i => by
    rw [hcl]; exact Submodule.subset_span ⟨i, rfl⟩
  have hYn : ∀ i, Y i ∈ Desingularization.LogRegularModels.nonUnits ξ := fun i => (hYcl i).2 hRξ
  choose G hG using fun i => exists_isResidueCoeffVector ρ hy (hYn i)
  have hmin : ∀ δ ∈ conormalMinors ρ y (closureIdeal ξ R), ∃ M : Matrix (Fin c) (Fin c) K', (∀ i j, M i j ∈ R') ∧
      δ = M.det * (Matrix.of G).det := by
    rintro δ ⟨f, a, hfa, rfl⟩
    choose r hr using fun i => hY (f i) (hfa i).1
    let o : Fin c → Fin c → ξ := fun i j => ⟨r i j, hRξ (r i j).2⟩
    have ha : ∀ i, a i = ∑ j, ρ (o i j) • G j := fun i =>
      isResidueCoeffVector_unique hρ hy (hfa i).2 (by rw [hr i]; exact isResidueCoeffVector_sum Finset.univ (o i) Y G hG)
    refine ⟨Matrix.of fun i j => ρ (o i j), fun i j => hRR' (mem_residueImage _ _ (r i j).2), ?_⟩
    rw [← Matrix.det_mul]; congr 1; ext i l
    simp [Matrix.mul_apply, ha i, Finset.sum_apply]
  have hyY : ∀ l, ∃ h : Fin c → ξ, y l = ∑ i, (h i : K) * Y i := by
    intro l
    obtain ⟨a, ha, b', hb', hb'u, hab⟩ := hRloc.2 (y l) (MulInvIdealMinorsHasCoeffs.mem_nonUnits hy.1 l).1
    have hba : a = b' * y l := by rw [hab, mul_div_cancel₀ _ hb'u.2.1]
    have hacl : a ∈ closureIdeal ξ R := ⟨ha, fun _ => by
      rw [hba]; exact mul_mem_nonUnits (hRξ hb') (MulInvIdealMinorsHasCoeffs.mem_nonUnits hy.1 l)⟩
    obtain ⟨r, hr⟩ := hY a hacl
    refine ⟨fun i => ⟨(r i : K) * b'⁻¹, ξ.mul_mem (hRξ (r i).2) hb'u.2.2⟩, ?_⟩
    rw [hab, hr, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only
    ring
  choose h hh using hyY
  have hHG : (Matrix.of fun l i => ρ (h l i)) * Matrix.of G = 1 := by
    ext l l'
    have e1 : IsResidueCoeffVector ρ y (y l) (fun l' => (1 : Matrix (Fin c) (Fin c) K') l l') :=
      ⟨fun l' => if l = l' then 1 else 0, by
        rw [Finset.sum_eq_single l (fun x _ hx => by simp [Ne.symm hx]) (by simp)]; simp, fun l' => by
        by_cases e : l = l' <;> simp [Matrix.one_apply, e]⟩
    have e2 := isResidueCoeffVector_unique hρ hy e1 (by rw [hh l]; exact isResidueCoeffVector_sum Finset.univ (h l) Y G hG)
    rw [congrFun e2 l']
    simp [Matrix.mul_apply, Finset.sum_apply]
  have hdet : (Matrix.of G).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hHG
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  refine Submodule.subset_span ⟨_, ⟨Y, G, fun i => ⟨hYcl i, hG i⟩, rfl⟩, ((Matrix.of G).det)⁻¹,
    fun δ hδ => ?_, (inv_mul_cancel₀ hdet).symm⟩
  obtain ⟨M, hM, rfl⟩ := hmin δ hδ
  have e : ((Matrix.of G).det)⁻¹ * (M.det * (Matrix.of G).det) = M.det := by field_simp
  rw [e]; exact det_mem M hM

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem spanIn_mono_left {A B : Subalgebra k K} (h : A ≤ B) {S : Set K} : Desingularization.LogRegularModels.spanIn A S ⊆ Desingularization.LogRegularModels.spanIn B S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x x' _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | smul a x _ h1 =>
    have := Submodule.smul_mem (Submodule.span B S) (⟨a, h a.2⟩ : B) h1
    simpa [Subalgebra.smul_def, Desingularization.LogRegularModels.spanIn] using this

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {a x : K} (ha : a ∈ R) (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) :
    a * x ∈ Desingularization.LogRegularModels.spanIn R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨a, ha⟩ : R) hx
  simpa [Subalgebra.smul_def, Desingularization.LogRegularModels.spanIn] using this

theorem spanIn_idem (R : Subalgebra k K) (S : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R S := by
  unfold Desingularization.LogRegularModels.spanIn; rw [Submodule.span_eq]

theorem isCosupportedIn_of_one_mem (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {J π : Desingularization.LogRegularModels.IdealSheaf k K}
    (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal W π) (h : ∀ R ∈ W, (1 : K) ∈ π R → (1 : K) ∈ J R) : Desingularization.LogRegularModels.IsCosupportedIn W J π := by
  intro R hR f hf
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  obtain ⟨Sπ, -, hSπA, -, hSπ⟩ := hπ A hA hAW
  obtain ⟨SJ, -, -, -, hSJ⟩ := hJ A hA hAW
  have hloc : IsLocalizationOf A R := (hB.spec_iff.1 hRA).2
  rw [hSπ R hRA] at hf
  have hfR : f ∈ R := spanIn_subset (fun x hx => hloc.1 (hSπA hx)) hf
  obtain ⟨b, hbA, hbu, hbf⟩ := (hB.span_loc hloc).1 hf
  have hgA : b * f ∈ A := spanIn_subset hSπA hbf
  refine ⟨hfR, ?_⟩
  by_cases hg0 : b * f = 0
  · refine ⟨1, ?_⟩
    have : f = 0 := (mul_eq_zero.1 hg0).resolve_left hbu.2.1
    rw [this, pow_one]; exact Submodule.zero_mem _
  have h1 : ∀ R₂ ∈ Desingularization.LogRegularModels.spec (away A (b * f)), (1 : K) ∈ Desingularization.LogRegularModels.spanIn R₂ SJ := by
    intro R₂ hR₂
    rw [(hB.away_chart hA hgA hg0).2] at hR₂
    obtain ⟨hR₂A, hR₂u⟩ := hR₂
    have hR₂W : R₂ ∈ W := hAW hR₂A
    have hAR₂ : A ≤ R₂ := (hB.spec_iff.1 hR₂A).2.1
    rw [← hSJ R₂ hR₂A]
    refine h R₂ hR₂W ?_
    rw [hSπ R₂ hR₂A]
    have := mul_mem_spanIn hR₂u.2.2 (spanIn_mono_left hAR₂ hbf)
    rwa [inv_mul_cancel₀ hR₂u.2.1] at this
  obtain ⟨n, hn⟩ := (hB.span_away hgA hg0).1 (hB.span_local.2 h1)
  refine ⟨n, ?_⟩
  rw [hSJ R hRA, spanIn_idem]
  rw [mul_one] at hn
  have := mul_mem_spanIn (pow_mem hbu.2.2 n) (spanIn_mono_left hloc.1 hn)
  have e : b⁻¹ ^ n * (b * f) ^ n = f ^ n := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hbu.2.1, one_pow, one_mul]
  rwa [e] at this

theorem isUnitIn_neg {R : Subalgebra k K} {x : K} (h : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R (-x) :=
  ⟨R.neg_mem h.1, neg_ne_zero.2 h.2.1, by rw [inv_neg]; exact R.neg_mem h.2.2⟩

theorem one_mem_of_one_mem_spanIn_residueImageSet (hB : SubalgebraSpectrumProperties k) {ξ R : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ)
    (hRloc : IsLocalSubalgebra R) (hRξ : R ≤ ξ) {I : Set K} (hIdealSubset : I ⊆ R) (hIs : Desingularization.LogRegularModels.spanIn R I = I)
    {R'' : Subalgebra k K'} (hR'' : IsLocalSubalgebra R'') (hdom : Desingularization.LogRegularModels.Dominates R'' (residueImage ρ R))
    (h1 : (1 : K') ∈ Desingularization.LogRegularModels.spanIn R'' (residueImageSet ρ I)) : (1 : K) ∈ I := by
  by_contra hn
  have hsub : residueImageSet ρ I ⊆ Desingularization.LogRegularModels.nonUnits R'' := by
    rintro _ ⟨f, hfI, rfl⟩
    refine hdom.2 ⟨mem_residueImage ρ f.2 (hIdealSubset hfI), fun ⟨_, hne, hinv⟩ => ?_⟩
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 hinv
    have hx' : (x : K) ∈ R := hx
    have hρ1 : ρ (f * x - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hxe]
      exact sub_eq_zero.2 (mul_inv_cancel₀ hne)
    have hnu := (hρ.2 _).1 hρ1
    have hfx : (f : K) * x ∈ I := by
      rw [← hIs, mul_comm]; exact mul_mem_spanIn hx' (hIs.symm ▸ hfI)
    have hnfx : ¬ Desingularization.LogRegularModels.IsUnitIn R ((f : K) * x) := fun hu => hn (by
      have := mul_mem_spanIn hu.2.2 (hIs.symm ▸ hfx)
      rw [inv_mul_cancel₀ hu.2.1, hIs] at this; exact this)
    have h1u : Desingularization.LogRegularModels.IsUnitIn R (1 - (f : K) * x) := (hRloc _ (hIdealSubset hfx)).resolve_left hnfx
    have hξu : Desingularization.LogRegularModels.IsUnitIn ξ (-(1 - (f : K) * x)) :=
      isUnitIn_neg ⟨hRξ h1u.1, h1u.2.1, hRξ h1u.2.2⟩
    exact hnu (by simpa using hξu)
  have : (1 : K') ∈ Desingularization.LogRegularModels.nonUnits R'' := by
    rw [← hB.nonU_add hR'']
    exact Submodule.span_mono hsub h1
  exact this.2 ⟨R''.one_mem, one_ne_zero, by simp [R''.one_mem]⟩

end
end Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction
