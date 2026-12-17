import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialIdealRadical
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupMonomiality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 ha

theorem subset_of_isCoherentIdeal (hV : VarietyProperties k) [FaithfulSMul k K] {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) :
    ∀ R ∈ X, J R ⊆ R := by
  intro R hR x hx
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAX
  rw [hS R hRA] at hx
  obtain ⟨p, -, rfl⟩ := hRA
  exact spanIn_subset (fun y hy => Algebra.subset_adjoin (Or.inl (hSA hy))) hx

theorem one_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : (1 : K) ∈ boundaryMonoid π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, mem_spanIn_singleton_iff.2 ⟨⟨f, hπ hf⟩, by simp⟩⟩⟩

theorem prod_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) {ι : Type*} (s : Finset ι) (g : ι → K)
    (hg : ∀ i ∈ s, g i ∈ boundaryMonoid π R) : ∏ i ∈ s, g i ∈ boundaryMonoid π R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_boundaryMonoid hπ
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact mul_mem_boundaryMonoid (hg a (Finset.mem_insert_self a s)) (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem pow_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) {g : K} (hg : g ∈ boundaryMonoid π R) (n : ℕ) :
    g ^ n ∈ boundaryMonoid π R := by
  induction n with
  | zero => simpa using one_mem_boundaryMonoid hπ
  | succ n ih => rw [pow_succ]; exact mul_mem_boundaryMonoid ih hg
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem isLocalSubalgebra_and_dominates_of_mem_prodAffineSpace (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) [FaithfulSMul k K] {X : PointSpace k K} {l : ℕ} {v : Fin l → K'}
    {R' : Subalgebra k K'} (h : R' ∈ prodAffineSpace X v) : IsLocalSubalgebra R' ∧ ∃ R ∈ X, Dominates (comapBase R') R := by
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨A, -, hAX, hs⟩ := h
  obtain ⟨hloc, hle, -⟩ := hB.spec_iff.1 hs
  have h1 : A ≤ comapBase R' := fun a ha => hle (Algebra.subset_adjoin (Or.inl (algebraMap_mem_mapToExtensionField ha)))
  obtain ⟨R, ⟨hR, hd⟩, -⟩ := hB.centre (isLocalSubalgebra_comapBase hloc) h1
  exact ⟨hloc, R, hAX hR, hd⟩

theorem apply_mem_of_mem_prodAffineSpace (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) [FaithfulSMul k K] {X : PointSpace k K} {l : ℕ} {v : Fin l → K'}
    {R' : Subalgebra k K'} (h : R' ∈ prodAffineSpace X v) (i : Fin l) : v i ∈ R' := by
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨A, -, -, hs⟩ := h
  obtain ⟨-, hle, -⟩ := hB.spec_iff.1 hs
  exact hle (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

theorem pullToExtension_subset {X : PointSpace k K} {J : IdealSheaf k K} (hJ : ∀ R ∈ X, J R ⊆ R) (R' : Subalgebra k K') :
    pullToExtension X J R' ⊆ R' := by
  refine spanIn_subset ?_
  rintro _ ⟨f, ⟨R, hR, hd, hf⟩, rfl⟩
  exact hd.1 (hJ R hR hf)

theorem productBoundaryIdeal_subset (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) [FaithfulSMul k K] {X : PointSpace k K} {π : IdealSheaf k K} (hπ : ∀ R ∈ X, π R ⊆ R) {l : ℕ}
    {v : Fin l → K'} {R' : Subalgebra k K'} (h : R' ∈ prodAffineSpace X v) : productBoundaryIdeal X π v R' ⊆ R' := by
  refine spanIn_subset ?_
  rintro _ ⟨g, hg, rfl⟩
  exact R'.mul_mem (pullToExtension_subset hπ R' hg) (Subalgebra.prod_mem _ fun i _ => apply_mem_of_mem_prodAffineSpace hB h i)

theorem algebraMap_mem_boundaryMonoid_of_dominates_base (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) [FaithfulSMul k K] (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ} (w : Fin l → K')
    {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ F₀.X) {R' : Subalgebra k K'} (hR' : R' ∈ prodAffineSpace F₀.X w)
    (hd : Dominates (comapBase R') R₁) {m : K} (hm : m ∈ boundaryMonoid F₀.π R₁) :
    algebraMap K K' m ∈ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π w) R' := by
  obtain ⟨hloc, -⟩ := isLocalSubalgebra_and_dominates_of_mem_prodAffineSpace hB hR'
  have hm' : algebraMap K K' m ∈ R' := hd.1 hm.1
  refine ⟨hm', (map_ne_zero _).2 hm.2.1, ?_⟩
  intro g hg
  refine spanIn_subset_radicalIn_singleton hm' ?_ hg
  rintro _ ⟨g₁, hg₁, rfl⟩
  refine spanIn_subset_radicalIn_singleton hm' ?_ (mul_right_mem_spanIn_image (P := ∏ i, w i) hg₁)
  rintro _ ⟨_, ⟨f, ⟨R₃, hR₃, hd₃, hf⟩, rfl⟩, rfl⟩
  have heq : R₃ = R₁ := hV.dom_eq F₀.var hR₃ hR₁ (isLocalSubalgebra_comapBase hloc) hd₃ hd
  subst heq
  obtain ⟨hfR, n, hn⟩ := hm.2.2 hf
  obtain ⟨c, hc⟩ := mem_spanIn_singleton_iff.1 hn
  have hwR : ∏ i, w i ∈ R' := Subalgebra.prod_mem _ fun i _ => apply_mem_of_mem_prodAffineSpace hB hR' i
  refine ⟨R'.mul_mem (hd.1 hfR) hwR, n, mem_spanIn_singleton_iff.2
    ⟨⟨algebraMap K K' c, hd.1 c.2⟩ * ⟨(∏ i, w i) ^ n, R'.pow_mem hwR n⟩, ?_⟩⟩
  simp only [Subalgebra.coe_mul]
  rw [mul_pow, ← map_pow, ← hc, map_mul]; ring

theorem apply_mem_boundaryMonoid_productBoundaryIdeal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) [FaithfulSMul k K] (F₀ : EquivariantBoundaryVariety k K 0) (hπ : ∀ R ∈ F₀.X, F₀.π R ⊆ R) {l : ℕ}
    (w : Fin l → K') {R' : Subalgebra k K'} (hR' : R' ∈ prodAffineSpace F₀.X w) (j : Fin l) (hw : w j ≠ 0) :
    w j ∈ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π w) R' := by
  classical
  have hj : w j ∈ R' := apply_mem_of_mem_prodAffineSpace hB hR' j
  refine ⟨hj, hw, ?_⟩
  intro g hg
  refine spanIn_subset_radicalIn_singleton hj ?_ hg
  rintro _ ⟨g₁, hg₁, rfl⟩
  have hg₁R := pullToExtension_subset hπ R' hg₁
  have hrest : ∏ i ∈ Finset.univ.erase j, w i ∈ R' := Subalgebra.prod_mem _ fun i _ => apply_mem_of_mem_prodAffineSpace hB hR' i
  refine ⟨R'.mul_mem hg₁R (Subalgebra.prod_mem _ fun i _ => apply_mem_of_mem_prodAffineSpace hB hR' i), 1,
    mem_spanIn_singleton_iff.2 ⟨⟨g₁ * ∏ i ∈ Finset.univ.erase j, w i, R'.mul_mem hg₁R hrest⟩, ?_⟩⟩
  simp only [pow_one]
  rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ j)]; ring
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupMonomiality
