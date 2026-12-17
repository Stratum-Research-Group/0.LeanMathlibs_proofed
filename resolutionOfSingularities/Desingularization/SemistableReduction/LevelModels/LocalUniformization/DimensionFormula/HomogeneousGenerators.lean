import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.DegreeZeroField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedTranscendenceDegree
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ}

abbrev supportLattice (G : TorusGrading vk K j) : Submodule ℤ (Fin j → ℤ) :=
  Submodule.span ℤ {l : Fin j → ℤ | G.pc l ≠ ⊥}

noncomputable def supportLatticeBasis (G : TorusGrading vk K j) : Module.Basis (Fin G.rank) ℤ (supportLattice G) :=
  Module.finBasis ℤ _

theorem exists_ne_zero_mem_component (G : TorusGrading vk K j) (i : Fin G.rank) :
    ∃ x ∈ G.pc (supportLatticeBasis G i : Fin j → ℤ), x ≠ 0 :=
  (Submodule.ne_bot_iff _).mp (component_ne_bot_of_mem_span G (supportLatticeBasis G i).2)

noncomputable def homogeneousGenerator (G : TorusGrading vk K j) (i : Fin G.rank) : K := Classical.choose (exists_ne_zero_mem_component G i)

theorem homogeneousGenerator_mem_component (G : TorusGrading vk K j) (i : Fin G.rank) : homogeneousGenerator G i ∈ G.pc (supportLatticeBasis G i : Fin j → ℤ) :=
  (Classical.choose_spec (exists_ne_zero_mem_component G i)).1

theorem homogeneousGenerator_ne_zero (G : TorusGrading vk K j) (i : Fin G.rank) : homogeneousGenerator G i ≠ 0 :=
  (Classical.choose_spec (exists_ne_zero_mem_component G i)).2

theorem prod_homogeneousGenerator_zpow_mem_component (G : TorusGrading vk K j) (c : Fin G.rank → ℤ) :
    ∏ i, homogeneousGenerator G i ^ c i ∈ G.pc (∑ i, c i • (supportLatticeBasis G i : Fin j → ℤ)) :=
  prod_mem_component G _ _ _ fun i _ => zpow_mem_component G (homogeneousGenerator_mem_component G i) (c i)

theorem prod_homogeneousGenerator_zpow_ne_zero (G : TorusGrading vk K j) (c : Fin G.rank → ℤ) : ∏ i, homogeneousGenerator G i ^ c i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (homogeneousGenerator_ne_zero G i)

theorem mem_adjoin_homogeneousGenerator_of_mem_component (G : TorusGrading vk K j) {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) :
    x ∈ IntermediateField.adjoin (degreeZeroField G) (Set.range (homogeneousGenerator G)) := by
  by_cases h0 : x = 0
  · rw [h0]; exact zero_mem _
  have hl : l ∈ supportLattice G := Submodule.subset_span ((Submodule.ne_bot_iff _).mpr ⟨x, hx, h0⟩)
  set c := (supportLatticeBasis G).repr ⟨l, hl⟩
  have hsum : (∑ i, c i • (supportLatticeBasis G i : Fin j → ℤ)) = l := by
    have := congrArg Subtype.val ((supportLatticeBasis G).sum_repr ⟨l, hl⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this
  have hy : x * (∏ i, homogeneousGenerator G i ^ c i)⁻¹ ∈ G.pc 0 := by
    have := G.mul _ _ _ _ hx (G.inv _ _ (prod_homogeneousGenerator_zpow_mem_component G c))
    rwa [hsum, add_neg_cancel] at this
  have hx' : x = (x * (∏ i, homogeneousGenerator G i ^ c i)⁻¹) * ∏ i, homogeneousGenerator G i ^ c i := by
    rw [mul_assoc, inv_mul_cancel₀ (prod_homogeneousGenerator_zpow_ne_zero G c), mul_one]
  rw [hx']
  refine mul_mem ?_ ?_
  · exact IntermediateField.algebraMap_mem _ (⟨_, hy⟩ : degreeZeroField G)
  · exact _root_.prod_mem fun i _ =>
      _root_.zpow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) _

theorem adjoin_homogeneousGenerator_eq_top (G : TorusGrading vk K j) :
    IntermediateField.adjoin (degreeZeroField G) (Set.range (homogeneousGenerator G)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac x
  have key : ∀ y ∈ ⨆ l, G.pc l, y ∈ IntermediateField.adjoin (degreeZeroField G) (Set.range (homogeneousGenerator G)) :=
    fun y hy => Submodule.iSup_induction _ (motive := fun y =>
      y ∈ IntermediateField.adjoin (degreeZeroField G) (Set.range (homogeneousGenerator G))) hy
      (fun l y hy => mem_adjoin_homogeneousGenerator_of_mem_component G hy) (zero_mem _) (fun _ _ => add_mem)
  exact div_mem (key a ha) (key b hb)

theorem isAlgebraic_adjoin_homogeneousGenerator (G : TorusGrading vk K j) :
    Algebra.IsAlgebraic (Algebra.adjoin (degreeZeroField G) (Set.range (homogeneousGenerator G))) K := by
  refine ⟨fun x => ?_⟩
  have hx : x ∈ IntermediateField.adjoin (degreeZeroField G) (Set.range (homogeneousGenerator G)) := by
    rw [adjoin_homogeneousGenerator_eq_top]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  by_cases h0 : s = 0
  · rw [h0, div_zero]; exact isAlgebraic_zero
  refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    simp at h1
    exact h0 (congrArg Subtype.val h1)
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    show s * (r / s) - r = 0
    field_simp
    ring

noncomputable def monomialDegree (G : TorusGrading vk K j) (d : Fin G.rank →₀ ℕ) : Fin j → ℤ :=
  ∑ i, ((d i : ℕ) : ℤ) • (supportLatticeBasis G i : Fin j → ℤ)

theorem monomialDegree_injective (G : TorusGrading vk K j) : Function.Injective (monomialDegree G) := by
  intro d d' h
  have h1 : (∑ i, ((d i : ℕ) : ℤ) • supportLatticeBasis G i) = ∑ i, ((d' i : ℕ) : ℤ) • supportLatticeBasis G i := by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    exact h
  have h2 := congrArg (fun x => ⇑((supportLatticeBasis G).repr x)) h1
  simp only [(supportLatticeBasis G).repr_sum_self] at h2
  ext i
  exact_mod_cast congrFun h2 i

theorem algebraicIndependent_homogeneousGenerator (G : TorusGrading vk K j) : AlgebraicIndependent (degreeZeroField G) (homogeneousGenerator G) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hne
  obtain ⟨d0, hd0⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hne)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hp
  let v : p.support → K := fun d =>
    algebraMap (degreeZeroField G) K (p.coeff d) * ∏ i, homogeneousGenerator G i ^ (d : Fin G.rank →₀ ℕ) i
  have hv : ∀ d, v d ∈ G.pc (monomialDegree G d.1) := by
    intro d
    have h1 : algebraMap (degreeZeroField G) K (p.coeff d.1) ∈ G.pc 0 := (p.coeff d.1).2
    have h2 : ∏ i, homogeneousGenerator G i ^ (d : Fin G.rank →₀ ℕ) i ∈ G.pc (monomialDegree G d.1) := by
      have := prod_homogeneousGenerator_zpow_mem_component G (fun i => ((d : Fin G.rank →₀ ℕ) i : ℤ))
      simpa [monomialDegree] using this
    have h3 := G.mul _ _ _ _ h1 h2
    rw [zero_add] at h3
    exact h3
  have hv0 : ∀ d, v d ≠ 0 := by
    intro d
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (homogeneousGenerator_ne_zero G i))
    have := MvPolynomial.mem_support_iff.mp d.2
    intro h; apply this
    exact Subtype.ext h
  have hind : iSupIndep (fun d : p.support => G.pc (monomialDegree G d.1)) :=
    G.indep.comp ((monomialDegree_injective G).comp Subtype.val_injective)
  have hli := iSupIndep.linearIndependent _ hind hv hv0
  have hsum : ∑ d : p.support, v d = 0 :=
    (Finset.sum_coe_sort p.support (fun d =>
      algebraMap (degreeZeroField G) K (p.coeff d) * ∏ i, homogeneousGenerator G i ^ d i)).trans hp
  have := Fintype.linearIndependent_iff.mp hli (fun _ => (1 : k)) (by simpa using hsum)
    ⟨d0, hd0⟩
  exact one_ne_zero this

theorem trdeg_degreeZeroField_eq_rank (G : TorusGrading vk K j) : Algebra.trdeg (degreeZeroField G) K = G.rank := by
  have hb : IsTranscendenceBasis (degreeZeroField G) (homogeneousGenerator G) :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨algebraicIndependent_homogeneousGenerator G, isAlgebraic_adjoin_homogeneousGenerator G⟩
  have h := hb.lift_cardinalMk_eq_trdeg
  rw [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at h
  exact h.symm

theorem trdeg_eq_degreeZeroTrdeg_add_rank (G : TorusGrading vk K j) : Algebra.trdeg k K = G.degreeZeroTrdeg + G.rank := by
  rw [TorusGrading.degreeZeroTrdeg, adjoin_component_zero, ← trdeg_degreeZeroField_eq_rank G]
  exact (trdeg_add_eq (A := K) k (degreeZeroField G)).symm

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedTranscendenceDegree
