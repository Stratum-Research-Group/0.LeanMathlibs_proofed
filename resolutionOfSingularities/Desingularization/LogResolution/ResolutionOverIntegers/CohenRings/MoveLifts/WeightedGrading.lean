import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WeightComponentIndependence
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras MvPolynomial

universe u

variable {k Kb K : Type u} [Field k] [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N j : ℕ}

theorem mul_mem_iSup_weightComponent (ι : Kb →ₐ[k] K) (β : Fin N → K) (G : TorusGrading k Kb j) (w : Fin N → Fin j → ℤ) {x y : K}
    (hx : x ∈ ⨆ l, weightComponent ι β G w l) (hy : y ∈ ⨆ l, weightComponent ι β G w l) : x * y ∈ ⨆ l, weightComponent ι β G w l := by
  refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ ⨆ l, weightComponent ι β G w l) hx ?_ (by simp)
    (fun x x' hx hx' => by rw [add_mul]; exact add_mem hx hx')
  intro l x hx
  refine Submodule.iSup_induction _ (motive := fun y => x * y ∈ ⨆ l, weightComponent ι β G w l) hy ?_ (by simp)
    (fun y y' hy hy' => by rw [mul_add]; exact add_mem hy hy')
  intro l' y hy
  exact Submodule.mem_iSup_of_mem (l + l') (mul_mem_weightComponent l l' x y hx hy)

def homogeneousSubalgebra (ι : Kb →ₐ[k] K) (β : Fin N → K) (G : TorusGrading k Kb j) (w : Fin N → Fin j → ℤ) : Subalgebra k K :=
  { carrier := ((⨆ l, weightComponent ι β G w l : Submodule k K) : Set K)
    mul_mem' := fun hx hy => mul_mem_iSup_weightComponent ι β G w hx hy
    one_mem' := Submodule.mem_iSup_of_mem 0 (one_mem_weightComponent ι β G w)
    add_mem' := fun hx hy => add_mem hx hy
    zero_mem' := zero_mem _
    algebraMap_mem' := fun c => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.mem_iSup_of_mem 0 (one_mem_weightComponent ι β G w)) }

theorem map_mem_homogeneousSubalgebra (ι : Kb →ₐ[k] K) (β : Fin N → K) (G : TorusGrading k Kb j) (w : Fin N → Fin j → ℤ) {a : Kb}
    (ha : a ∈ ⨆ l, G.pc l) : ι a ∈ homogeneousSubalgebra ι β G w := by
  change ι a ∈ ⨆ l, weightComponent ι β G w l
  refine Submodule.iSup_induction _ (motive := fun a => ι a ∈ ⨆ l, weightComponent ι β G w l) ha
    (fun l a ha => Submodule.mem_iSup_of_mem l (map_mem_weightComponent ι β w ha)) (by simp)
    (fun a a' ha ha' => by rw [map_add]; exact add_mem ha ha')

theorem exists_eq_div_mem_iSup_weightComponent (ι : Kb →ₐ[k] K) (β : Fin N → K)
    (hgen : IntermediateField.adjoin k (Set.range ι ∪ Set.range β) = ⊤) (G : TorusGrading k Kb j)
    (w : Fin N → Fin j → ℤ) (x : K) :
    ∃ a ∈ ⨆ l, weightComponent ι β G w l, ∃ b ∈ ⨆ l, weightComponent ι β G w l, b ≠ 0 ∧ x = a / b := by
  have hle : IntermediateField.adjoin k (Set.range ι ∪ Set.range β) ≤ fractionField (homogeneousSubalgebra ι β G w) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨y, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨a, ha, c, hc, hc0, rfl⟩ := G.frac y
      exact ⟨ι a, map_mem_homogeneousSubalgebra ι β G w ha, ι c, map_mem_homogeneousSubalgebra ι β G w hc, by simpa using hc0, by simp⟩
    · exact ⟨β b, Submodule.mem_iSup_of_mem (w b) (var_mem_weightComponent ι β G w b), 1, one_mem _, one_ne_zero, by simp⟩
  exact hle (hgen ▸ IntermediateField.mem_top)

noncomputable def weightedGrading (ι : Kb →ₐ[k] K) (β : Fin N → K) (hind : AlgebraicIndependent ι.fieldRange β)
    (hgen : IntermediateField.adjoin k (Set.range ι ∪ Set.range β) = ⊤) (G : TorusGrading k Kb j)
    (w : Fin N → Fin j → ℤ) : TorusGrading k K j where
  pc := weightComponent ι β G w
  one := one_mem_weightComponent ι β G w
  mul := mul_mem_weightComponent
  inv := inv_mem_weightComponent
  indep := iSupIndep_weightComponent ι β hind G w
  frac := exists_eq_div_mem_iSup_weightComponent ι β hgen G w

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
