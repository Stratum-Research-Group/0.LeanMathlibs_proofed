import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.GradedChartDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.LogChartLocalizationAway
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AwayGradedRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousAwayCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart DirectSum

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

theorem eq_zero_of_sum_mem_piece_eq_zero (G : TorusGrading k K j) {ι : Type*} (T : Finset ι) (deg : ι → Fin j → ℤ)
    (hdeg : Set.InjOn deg T) (z : ι → K) (hz : ∀ i ∈ T, z i ∈ G.pc (deg i)) (hs : ∑ i ∈ T, z i = 0) :
    ∀ i ∈ T, z i = 0 := by
  classical
  intro i hi
  have h1 : z i = -∑ m ∈ T.erase i, z m := by
    rw [← Finset.add_sum_erase T z hi] at hs; linear_combination hs
  have h2 : ∑ m ∈ T.erase i, z m ∈ ⨆ (e) (_ : e ≠ deg i), G.pc e := by
    refine Submodule.sum_mem _ (fun m hm => ?_)
    have hne : deg m ≠ deg i := fun h =>
      (Finset.ne_of_mem_erase hm) (hdeg (Finset.mem_of_mem_erase hm) hi h)
    exact Submodule.mem_iSup_of_mem (deg m)
      (Submodule.mem_iSup_of_mem hne (hz m (Finset.mem_of_mem_erase hm)))
  have hd := G.indep (deg i)
  rw [Submodule.disjoint_def] at hd
  exact hd _ (hz i hi) (by rw [h1]; exact Submodule.neg_mem _ h2)

variable {S : Type*} [CommRing S] {A : Subalgebra k K} (G : TorusGrading k K j) (σ : S →+* A)
  (𝒜 : (Fin j → ℤ) → AddSubgroup S) [GradedRing 𝒜]
  (hσ : ∀ l s, s ∈ 𝒜 l → ((σ s : A) : K) ∈ G.pc l)

include hσ in
theorem presentation_decompose_mul_eq {d : Fin j → ℤ} {w : K} (hw : w ∈ G.pc d) (x y : S)
    (h : ((σ x : A) : K) * w = ((σ y : A) : K)) (l : Fin j → ℤ) :
    ((σ (decompose 𝒜 x l : S) : A) : K) * w = ((σ (decompose 𝒜 y (l + d) : S) : A) : K) := by
  classical
  set T : Finset (Fin j → ℤ) :=
    (decompose 𝒜 x).support ∪ (decompose 𝒜 y).support.image (· - d) ∪ {l} with hT
  have hx : ∑ m ∈ T, (decompose 𝒜 x m : S) = x := by
    rw [← Finset.sum_subset (s₁ := (decompose 𝒜 x).support) (by intro m hm; simp [T, hm])
      (fun m _ hm => by rw [DFinsupp.notMem_support_iff.1 hm]; rfl)]
    exact sum_support_decompose 𝒜 x
  have hy : ∑ m ∈ T, (decompose 𝒜 y (m + d) : S) = y := by
    rw [← Finset.sum_image (s := T) (g := (· + d)) (f := fun e => (decompose 𝒜 y e : S))
      (fun a _ b _ h => add_right_cancel h)]
    rw [← Finset.sum_subset (s₁ := (decompose 𝒜 y).support) ?_ ?_]
    · exact sum_support_decompose 𝒜 y
    · intro e he
      simp only [Finset.mem_image]
      exact ⟨e - d, Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)), by abel⟩
    · intro m _ hm; rw [DFinsupp.notMem_support_iff.1 hm]; rfl
  have hsx : ∑ m ∈ T, ((σ (decompose 𝒜 x m : S) : A) : K) = ((σ x : A) : K) := by
    conv_rhs => rw [← hx]
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  have hsy : ∑ m ∈ T, ((σ (decompose 𝒜 y (m + d) : S) : A) : K) = ((σ y : A) : K) := by
    conv_rhs => rw [← hy]
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  have key := eq_zero_of_sum_mem_piece_eq_zero G T (· + d) (fun a _ b _ h => add_right_cancel h)
    (fun m => ((σ (decompose 𝒜 x m : S) : A) : K) * w - ((σ (decompose 𝒜 y (m + d) : S) : A) : K))
    (fun m _ => Submodule.sub_mem _ (G.mul _ _ _ _ (hσ _ _ (SetLike.coe_mem _)) hw)
      (hσ _ _ (SetLike.coe_mem _)))
    (by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsx, hsy, h, sub_self])
  exact sub_eq_zero.1 (key l (by simp [T]))

include hσ in
theorem exists_homogeneous_mul_eq_of_mem_localizationAt (hsurj : Function.Surjective σ) {q : Ideal A} (hq : q.IsPrime) {d : Fin j → ℤ} {w : K}
    (hw : w ∈ G.pc d) (hwR : w ∈ localizationAt A q) :
    ∃ e, ∃ s ∈ 𝒜 e, ∃ b ∈ 𝒜 (e + d), σ s ∉ q ∧ ((σ s : A) : K) * w = ((σ b : A) : K) := by
  classical
  obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt_iff hq).1 hwR
  obtain ⟨x, hx⟩ := hsurj b
  obtain ⟨y, hy⟩ := hsurj a
  have h0 : (b : K) ≠ 0 := coe_ne_zero_of_not_mem hb
  have hxy : ((σ x : A) : K) * w = ((σ y : A) : K) := by
    rw [hx, hy, hab]; field_simp
  by_contra hne
  push Not at hne
  apply hb
  rw [← hx, ← sum_support_decompose 𝒜 x, map_sum]
  refine Ideal.sum_mem _ (fun l _ => ?_)
  by_contra hl
  exact hne l _ (SetLike.coe_mem _) _ (SetLike.coe_mem _) hl (presentation_decompose_mul_eq G σ 𝒜 hσ hw x y hxy l)

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

theorem pow_mem_piece (G : TorusGrading k K j) {d : Fin j → ℤ} {f : K} (hf : f ∈ G.pc d) (n : ℕ) :
    f ^ n ∈ G.pc (n • d) := by
  induction n with
  | zero => simpa using G.one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ ih hf

theorem isHomogeneous_adjoinInv (G : TorusGrading k K j) {A : Subalgebra k K} (hA : G.IsHomogeneous A) {d : Fin j → ℤ} {f : K} (hfA : f ∈ A)
    (hf : f ∈ G.pc d) (h0 : f ≠ 0) : G.IsHomogeneous (adjoinInv A f) := by
  intro x hx
  obtain ⟨n, hn⟩ := (mem_adjoinInv_iff hfA h0).1 hx
  have hc : (f ^ n)⁻¹ ∈ G.pc (-(n • d)) := G.inv _ _ (pow_mem_piece G hf n)
  have hcA : (f ^ n)⁻¹ ∈ adjoinInv A f := by rw [← inv_pow]; exact pow_mem (inv_mem_adjoinInv A f) n
  have key : ∀ y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A,
      y * (f ^ n)⁻¹ ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule (adjoinInv A f) := by
    intro y hy
    refine Submodule.iSup_induction _ (motive := fun y => y * (f ^ n)⁻¹ ∈ ⨆ l, G.pc l ⊓
      Subalgebra.toSubmodule (adjoinInv A f)) hy ?_ ?_ ?_
    · intro l z hz
      exact Submodule.mem_iSup_of_mem (l + -(n • d))
        (Submodule.mem_inf.2 ⟨G.mul _ _ _ _ (Submodule.mem_inf.1 hz).1 hc,
          (show z * (f ^ n)⁻¹ ∈ adjoinInv A f from
            mul_mem (le_adjoinInv A f (Submodule.mem_inf.1 hz).2) hcA)⟩)
    · rw [zero_mul]; exact zero_mem _
    · intro a b ha hb; rw [add_mul]; exact add_mem ha hb
  have e : x = f ^ n * x * (f ^ n)⁻¹ := by field_simp
  rw [e]; exact key _ (hA hn)

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousAwayCharts
