import Desingularization.FunctorialResolution.JetTubes.TorusWeights.LaurentSubrings
import Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.CombinationSteps
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.TorusWeights

open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

def torusRegularSubalgebra (r L : ℕ) (B : Subalgebra k K) : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) where
  carrier := {d | ∃ v, RestrictsToTorus d v ∧ v ∈ laurentSubring (r := r) B}
  mul_mem' := by
    rintro _ _ ⟨v, hv, hvB⟩ ⟨v', hv', hvB'⟩
    exact ⟨v * v', hv.mul hv', mul_mem hvB hvB'⟩
  add_mem' := by
    rintro _ _ ⟨v, hv, hvB⟩ ⟨v', hv', hvB'⟩
    exact ⟨v + v', hv.add hv', add_mem hvB hvB'⟩
  algebraMap_mem' c := by
    refine ⟨algebraMap K (_root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K) (algebraMap k K c), ?_, algebraMap_mem_laurentSubring B (algebraMap_mem B c)⟩
    rw [IsScalarTower.algebraMap_apply k K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) c]
    exact restrictsToTorus_algebraMap _

theorem evalTorus_X_mem_laurentSubring (B : Subalgebra k K) (x : Coordinate r L) : restrictToTorus r L K (X x) ∈ laurentSubring (r := r) B := by
  cases x with
  | linear a b =>
    simp only [restrictToTorus, eval₂Hom_X']
    split_ifs
    · exact variable_mem_laurentSubring B _
    · exact zero_mem _
  | firstTorus =>
    simp only [restrictToTorus, eval₂Hom_X']
    exact variable_mem_laurentSubring B _
  | secondTorus =>
    simp only [restrictToTorus, eval₂Hom_X']
    exact variable_mem_laurentSubring B _
  | translation l =>
    simp only [restrictToTorus, eval₂Hom_X']
    exact zero_mem _

theorem evalTorus_det : restrictToTorus r L K (determinant r L K) =
    (∏ a : Fin r, torusFieldMap r K (X (Fin.castAdd 2 a))) * torusFieldMap r K (X (Fin.natAdd r (0 : Fin 2))) *
      torusFieldMap r K (X (Fin.natAdd r (1 : Fin 2))) := by
  have hM : (restrictToTorus r L K).mapMatrix (Matrix.of fun a b => (X (Coordinate.linear a b) : MvPolynomial (Coordinate r L) K)) =
      Matrix.diagonal fun a => torusFieldMap r K (X (Fin.castAdd 2 a)) := by
    ext a b
    rcases eq_or_ne a b with rfl | h
    · simp [restrictToTorus]
    · simp [restrictToTorus, h]
  rw [determinant, map_mul, map_mul, RingHom.map_det, hM, Matrix.det_diagonal]
  simp [restrictToTorus]

theorem inv_laurentMonomial_mem_laurentSubring (B : Subalgebra k K) (l : Fin (r + 2) → ℤ) : (laurentMonomial l)⁻¹ ∈ laurentSubring (r := r) B := by
  rw [laurentMonomial, ← Finset.prod_inv_distrib]
  refine Subring.prod_mem _ fun i _ => ?_
  rw [← zpow_neg]
  exact zpow_mem_of_inv_mem (variable_mem_laurentSubring B i) (inv_X_mem_laurentSubring B i) _

private theorem mem_torusRegularSubalgebra_of (B : Subalgebra k K) {d : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}
    {v : _root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K} (h : RestrictsToTorus d v) (hv : v ∈ laurentSubring (r := r) B) :
    d ∈ torusRegularSubalgebra r L B := by
  show ∃ v, RestrictsToTorus d v ∧ v ∈ laurentSubring (r := r) B
  exact ⟨v, h, hv⟩

theorem regularFunctions_le_torusRegularSubalgebra (B : Subalgebra k K) : coordinateRing r L B ≤ torusRegularSubalgebra r L B := by
  refine Algebra.adjoin_le ?_
  rintro z ((⟨b, hb, rfl⟩ | ⟨x, rfl⟩) | hz)
  · exact mem_torusRegularSubalgebra_of B (restrictsToTorus_algebraMap b) (algebraMap_mem_laurentSubring B hb)
  · exact mem_torusRegularSubalgebra_of B (restrictsToTorus_polynomial (X x)) (evalTorus_X_mem_laurentSubring B x)
  · rw [Set.mem_singleton_iff] at hz
    subst hz
    have hne : restrictToTorus r L K (determinant r L K) ≠ 0 := by
      rw [evalTorus_det]
      refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => torusFieldMap_X_ne_zero _)
        (torusFieldMap_X_ne_zero _)) (torusFieldMap_X_ne_zero _)
    refine mem_torusRegularSubalgebra_of B ((restrictsToTorus_polynomial (determinant r L K)).inv hne) ?_
    rw [evalTorus_det, mul_inv, mul_inv, ← Finset.prod_inv_distrib]
    refine mul_mem (mul_mem (Subring.prod_mem _ fun a _ => inv_X_mem_laurentSubring B _)
      (inv_X_mem_laurentSubring B _)) (inv_X_mem_laurentSubring B _)

theorem away_le_torusRegularSubalgebra (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (G : _root_.Desingularization.LogRegularModels.TorusGrading k K (r + 2))
    (hG : ∀ l f, f ∈ G.pc l ↔ IsWeightVector α l f) (B : Subalgebra k K) {p : K} (hp : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G p) (hpi : p⁻¹ ∈ B) :
    localizedCoordinateRing r L B (α p) ≤ torusRegularSubalgebra r L B := by
  refine Algebra.adjoin_le ?_
  rintro z (hz | hz)
  · exact regularFunctions_le_torusRegularSubalgebra B hz
  · rw [Set.mem_singleton_iff] at hz
    subst hz
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [map_zero, inv_zero]
      exact zero_mem _
    obtain ⟨l, hl⟩ := hp
    have hw := (isWeight_iff α l p).mp ((hG l p).mp hl)
    have hne : algebraMap K (_root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K) p * laurentMonomial l ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).mpr hp0) (laurentMonomial_ne_zero l)
    refine mem_torusRegularSubalgebra_of B (hw.inv hne) ?_
    rw [mul_inv, ← map_inv₀]
    exact mul_mem (algebraMap_mem_laurentSubring B hpi) (inv_laurentMonomial_mem_laurentSubring B l)

theorem exists_homogeneous_generators (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (G : _root_.Desingularization.LogRegularModels.TorusGrading k K (r + 2))
    (hG : ∀ l f, f ∈ G.pc l ↔ IsWeightVector α l f) (B : Subalgebra k K) (p : K) (Sg : Set K) (hB : G.IsInvariant B)
    (hp : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G p) (hpi : p⁻¹ ∈ B) (hSB : Sg ⊆ B) (hfin : Sg.Finite)
    (hst : ∀ s ∈ Sg, IsCombinationOf (localizedCoordinateRing r L B (α p)) Sg (α s)) :
    ∃ G' : Set K, G'.Finite ∧ G' ⊆ B ∧ (∀ f ∈ G', _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f) ∧ _root_.Desingularization.LogRegularModels.spanIn B G' = _root_.Desingularization.LogRegularModels.spanIn B Sg := by
  have hdec : ∀ s ∈ Sg, ∃ c : (Fin (r + 2) → ℤ) →₀ K,
      (∀ l, c l ∈ G.pc l ∧ c l ∈ B) ∧ ∑ l ∈ c.support, c l = s := by
    intro s hs
    have hsB : s ∈ Subalgebra.toSubmodule B := hSB hs
    obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ s).mp (hB hsB)
    exact ⟨c, fun l => hc l, hsum⟩
  choose! c hc hcs using hdec
  have hcomp : ∀ s ∈ Sg, ∀ l, c s l ∈ Submodule.span B Sg := by
    intro s hs l0
    obtain ⟨E, hE, y, d, hy, hd, hz⟩ := hst s hs
    have hreg : ∀ e, ∃ v, RestrictsToTorus (d e) v ∧ v ∈ laurentSubring (r := r) B := fun e =>
      away_le_torusRegularSubalgebra α G hG B hp hpi (hd e)
    choose v hv hvB using hreg
    have h1 : RestrictsToTorus (α s) (∑ e, v e * algebraMap K (_root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K) (y e)) := by
      rw [hz]
      exact RestrictsToTorus.sum _ fun e _ => (hv e).mul (restrictsToTorus_algebraMap (y e))
    have h2 : RestrictsToTorus (α s) (∑ l ∈ (c s).support, algebraMap K (_root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K) (c s l) * laurentMonomial l) := by
      conv_lhs => rw [← hcs s hs, map_sum]
      exact RestrictsToTorus.sum _ fun l _ => (isWeight_iff α l _).mp ((hG l _).mp (hc s hs l).1)
    obtain ⟨b, hb, hcl⟩ := coefficient_mem_span_of_laurent_eq B (c s) y v hvB (h2.unique h1) l0
    rw [hcl]
    refine Submodule.sum_mem _ fun e _ => ?_
    have := Submodule.smul_mem (Submodule.span B Sg) (⟨b e, hb e⟩ : B) (Submodule.subset_span (hy e))
    rwa [Subalgebra.smul_def, smul_eq_mul] at this
  refine ⟨⋃ s ∈ Sg, (fun l => c s l) '' ↑(c s).support, ?_, ?_, ?_, ?_⟩
  · exact hfin.biUnion fun s _ => (Finset.finite_toSet _).image _
  · simp only [Set.iUnion_subset_iff, Set.image_subset_iff]
    intro s hs l _
    exact (hc s hs l).2
  · simp only [Set.mem_iUnion, Set.mem_image]
    rintro f ⟨s, hs, l, _, rfl⟩
    exact ⟨l, (hc s hs l).1⟩
  · unfold _root_.Desingularization.LogRegularModels.spanIn
    congr 1
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · simp only [Set.iUnion_subset_iff, Set.image_subset_iff]
      intro s hs l _
      exact hcomp s hs l
    · intro s hs
      rw [← hcs s hs]
      refine Submodule.sum_mem _ fun l hl => Submodule.subset_span ?_
      exact Set.mem_biUnion hs ⟨l, hl, rfl⟩

end

end Desingularization.FunctorialResolution.JetTubes.TorusWeights
