import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LevelFieldTranscendence
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

variable {Λ : Type u} [CommRing Λ] {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L']

theorem finsupp_sum_eq_add_sum_erase {ι : Type*} [DecidableEq ι] (f : ι →₀ L) (h : ι → L → L) (h0 : ∀ i, h i 0 = 0) (a : ι) :
    f.sum h = h a (f a) + ∑ x ∈ f.support.erase a, h x (f x) := by
  by_cases ha : a ∈ f.support
  · rw [Finsupp.sum, ← Finset.add_sum_erase _ _ ha]
  · rw [Finsupp.sum, Finset.erase_eq_of_notMem ha, Finsupp.notMem_support_iff.1 ha, h0, zero_add]

theorem apply_mem_piece_of_forall_generators {j : ℕ} (e : L ≃ₐ[Λ] L') (G : TorusGrading Λ L j) (G' : TorusGrading Λ L' j) (s : Set L)
    (hs : ∀ x ∈ s, ∃ l, x ∈ G.pc l ∧ e x ∈ G'.pc l)
    (hfrac : ∀ z : L, z ≠ 0 → ∃ y ∈ Subring.closure s, ∃ w ∈ Subring.closure s, y / w = z) :
    ∀ l, ∀ z ∈ G.pc l, e z ∈ G'.pc l := by
  classical
  let P : (Fin j → ℤ) → Submodule Λ L := fun l => G.pc l ⊓ (G'.pc l).comap e.toLinearMap
  have hP : ∀ l z, z ∈ P l ↔ z ∈ G.pc l ∧ e z ∈ G'.pc l := fun l z => Iff.rfl
  have hmul : ∀ x ∈ ⨆ l, P l, ∀ y ∈ ⨆ l, P l, x * y ∈ ⨆ l, P l := by
    intro x hx y hy
    refine Submodule.iSup_induction P (motive := fun x => x * y ∈ ⨆ l, P l) hx ?_ ?_ ?_
    · intro l x hx
      refine Submodule.iSup_induction P (motive := fun y => x * y ∈ ⨆ l, P l) hy ?_ ?_ ?_
      · intro m y hy
        rw [hP] at hx hy
        refine Submodule.mem_iSup_of_mem (l + m) ((hP _ _).2 ⟨G.mul _ _ _ _ hx.1 hy.1, ?_⟩)
        rw [map_mul]; exact G'.mul _ _ _ _ hx.2 hy.2
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro y₁ y₂ h₁ h₂; rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro x₁ x₂ h₁ h₂; rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  have hcl : ∀ y ∈ Subring.closure s, y ∈ ⨆ l, P l := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem x hx =>
      obtain ⟨l, h1, h2⟩ := hs x hx
      exact Submodule.mem_iSup_of_mem l ((hP _ _).2 ⟨h1, h2⟩)
    | zero => exact Submodule.zero_mem _
    | one => exact Submodule.mem_iSup_of_mem 0 ((hP _ _).2 ⟨G.one, by rw [map_one]; exact G'.one⟩)
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | neg x _ hx => exact Submodule.neg_mem _ hx
    | mul x y _ _ hx hy => exact hmul x hx y hy
  intro l z hz
  by_cases hz0 : z = 0
  · rw [hz0, map_zero]; exact Submodule.zero_mem _
  obtain ⟨y, hy, w, hw, rfl⟩ := hfrac z hz0
  have hw0 : w ≠ 0 := by rintro rfl; exact hz0 (div_zero y)
  obtain ⟨f, hf, hfy⟩ := (Submodule.mem_iSup_iff_exists_finsupp P y).1 (hcl y hy)
  obtain ⟨g, hg, hgw⟩ := (Submodule.mem_iSup_iff_exists_finsupp P w).1 (hcl w hw)
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, g m₀ ≠ 0 := by
    by_contra hne; push Not at hne
    apply hw0; rw [← hgw, Finsupp.sum]; exact Finset.sum_eq_zero fun m _ => hne m
  set z := y / w with hzdef
  have hzw : z * w = y := by rw [hzdef]; field_simp
  set n₀ := l + m₀
  have hsum : (g.sum fun _ x => z * x) = f.sum fun _ x => x := by
    rw [← Finsupp.mul_sum, hgw, hfy, hzw]
  rw [finsupp_sum_eq_add_sum_erase g _ (fun _ => mul_zero z) m₀, finsupp_sum_eq_add_sum_erase f _ (fun _ => rfl) n₀] at hsum
  have hD : z * g m₀ - f n₀ = 0 := by
    have hmem1 : z * g m₀ - f n₀ ∈ G.pc n₀ :=
      Submodule.sub_mem _ (G.mul _ _ _ _ hz ((hP _ _).1 (hg m₀)).1) ((hP _ _).1 (hf n₀)).1
    have hmem2 : z * g m₀ - f n₀ ∈ ⨆ (k) (_ : k ≠ n₀), G.pc k := by
      have heq : z * g m₀ - f n₀ = (∑ x ∈ f.support.erase n₀, f x) - ∑ x ∈ g.support.erase m₀, z * g x := by
        linear_combination hsum
      rw [heq]
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun n hn => ?_) (Submodule.sum_mem _ fun m hm => ?_)
      · have hn' : n ≠ n₀ := Finset.ne_of_mem_erase hn
        exact (le_iSup₂ (f := fun k (_ : k ≠ n₀) => G.pc k) n hn') ((hP _ _).1 (hf n)).1
      · have hm' : m ≠ m₀ := Finset.ne_of_mem_erase hm
        have hlm : l + m ≠ n₀ := fun h => hm' (add_left_cancel h)
        exact (le_iSup₂ (f := fun k (_ : k ≠ n₀) => G.pc k) (l + m) hlm)
          (G.mul _ _ _ _ hz ((hP _ _).1 (hg m)).1)
    exact Submodule.disjoint_def.1 (G.indep n₀) _ hmem1 hmem2
  have hz' : z = f n₀ / g m₀ := by
    field_simp; linear_combination hD
  rw [hz', map_div₀, div_eq_mul_inv]
  have h1 : e (f n₀) ∈ G'.pc n₀ := ((hP _ _).1 (hf n₀)).2
  have h2 : (e (g m₀))⁻¹ ∈ G'.pc (-m₀) := G'.inv _ _ ((hP _ _).1 (hg m₀)).2
  have hl : l = n₀ + -m₀ := by simp [n₀]
  rw [hl]; exact G'.mul _ _ _ _ h1 h2

theorem isHomogeneous_mapSubalgebra {j : ℕ} (e : L ≃ₐ[Λ] L') {G : TorusGrading Λ L j} {G' : TorusGrading Λ L' j}
    (hpc : ∀ l, ∀ z ∈ G.pc l, e z ∈ G'.pc l) {A : Subalgebra Λ L} (hA : G.IsHomogeneous A) : G'.IsHomogeneous (mapSubalgebra e A) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := hx
  have ha' := hA ha
  refine Submodule.iSup_induction _ (motive := fun a => e a ∈ ⨆ l, G'.pc l ⊓ Subalgebra.toSubmodule (mapSubalgebra e A))
    ha' ?_ ?_ ?_
  · intro l a ha
    exact Submodule.mem_iSup_of_mem l ⟨hpc l a ha.1, (apply_mem_mapSubalgebra_iff e).2 ha.2⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
