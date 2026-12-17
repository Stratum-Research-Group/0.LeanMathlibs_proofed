import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LogChartAlgebra.GradedDegreeZeroField
namespace Desingularization.SemistableReduction.BirationalAlgebra.DegreeZeroField
open Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

abbrev degreeLattice (G : Desingularization.LogRegularModels.TorusGrading k K j) : Submodule ℤ (Fin j → ℤ) :=
  Submodule.span ℤ {l : Fin j → ℤ | G.pc l ≠ ⊥}

noncomputable def degreeLatticeBasis (G : Desingularization.LogRegularModels.TorusGrading k K j) : Module.Basis (Fin G.torusRank) ℤ (degreeLattice G) :=
  Module.finBasis ℤ _

theorem exists_ne_zero_mem_gradedPiece_basis (G : Desingularization.LogRegularModels.TorusGrading k K j) (i : Fin G.torusRank) :
    ∃ x ∈ G.pc (degreeLatticeBasis G i : Fin j → ℤ), x ≠ 0 :=
  (Submodule.ne_bot_iff _).mp (gradedPiece_ne_bot_of_mem_span G (degreeLatticeBasis G i).2)

noncomputable def degreeBasisLift (G : Desingularization.LogRegularModels.TorusGrading k K j) (i : Fin G.torusRank) : K := Classical.choose (exists_ne_zero_mem_gradedPiece_basis G i)

theorem degreeBasisLift_mem (G : Desingularization.LogRegularModels.TorusGrading k K j) (i : Fin G.torusRank) : degreeBasisLift G i ∈ G.pc (degreeLatticeBasis G i : Fin j → ℤ) :=
  (Classical.choose_spec (exists_ne_zero_mem_gradedPiece_basis G i)).1

theorem degreeBasisLift_ne_zero (G : Desingularization.LogRegularModels.TorusGrading k K j) (i : Fin G.torusRank) : degreeBasisLift G i ≠ 0 :=
  (Classical.choose_spec (exists_ne_zero_mem_gradedPiece_basis G i)).2

theorem prod_zpow_degreeBasisLift_mem (G : Desingularization.LogRegularModels.TorusGrading k K j) (c : Fin G.torusRank → ℤ) :
    ∏ i, degreeBasisLift G i ^ c i ∈ G.pc (∑ i, c i • (degreeLatticeBasis G i : Fin j → ℤ)) :=
  prod_mem G _ _ _ fun i _ => zpow_mem G (degreeBasisLift_mem G i) (c i)

theorem prod_zpow_degreeBasisLift_ne_zero (G : Desingularization.LogRegularModels.TorusGrading k K j) (c : Fin G.torusRank → ℤ) : ∏ i, degreeBasisLift G i ^ c i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (degreeBasisLift_ne_zero G i)

theorem mem_adjoin_degreeBasisLift_of_mem (G : Desingularization.LogRegularModels.TorusGrading k K j) {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) :
    x ∈ IntermediateField.adjoin (degreeZeroField G) (Set.range (degreeBasisLift G)) := by
  by_cases h0 : x = 0
  · rw [h0]; exact zero_mem _
  have hl : l ∈ degreeLattice G := Submodule.subset_span ((Submodule.ne_bot_iff _).mpr ⟨x, hx, h0⟩)
  set c := (degreeLatticeBasis G).repr ⟨l, hl⟩
  have hsum : (∑ i, c i • (degreeLatticeBasis G i : Fin j → ℤ)) = l := by
    have := congrArg Subtype.val ((degreeLatticeBasis G).sum_repr ⟨l, hl⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this
  have hy : x * (∏ i, degreeBasisLift G i ^ c i)⁻¹ ∈ G.pc 0 := by
    have := G.mul _ _ _ _ hx (G.inv _ _ (prod_zpow_degreeBasisLift_mem G c))
    rwa [hsum, add_neg_cancel] at this
  have hx' : x = (x * (∏ i, degreeBasisLift G i ^ c i)⁻¹) * ∏ i, degreeBasisLift G i ^ c i := by
    rw [mul_assoc, inv_mul_cancel₀ (prod_zpow_degreeBasisLift_ne_zero G c), mul_one]
  rw [hx']
  refine mul_mem ?_ ?_
  · exact IntermediateField.algebraMap_mem _ (⟨_, hy⟩ : degreeZeroField G)
  · exact _root_.prod_mem fun i _ =>
      _root_.zpow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) _

theorem adjoin_degreeBasisLift_eq_top (G : Desingularization.LogRegularModels.TorusGrading k K j) :
    IntermediateField.adjoin (degreeZeroField G) (Set.range (degreeBasisLift G)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac x
  have key : ∀ y ∈ ⨆ l, G.pc l, y ∈ IntermediateField.adjoin (degreeZeroField G) (Set.range (degreeBasisLift G)) :=
    fun y hy => Submodule.iSup_induction _ (motive := fun y =>
      y ∈ IntermediateField.adjoin (degreeZeroField G) (Set.range (degreeBasisLift G))) hy
      (fun l y hy => mem_adjoin_degreeBasisLift_of_mem G hy) (zero_mem _) (fun _ _ => add_mem)
  exact div_mem (key a ha) (key b hb)

theorem isAlgebraic_adjoin_degreeBasisLift (G : Desingularization.LogRegularModels.TorusGrading k K j) :
    Algebra.IsAlgebraic (Algebra.adjoin (degreeZeroField G) (Set.range (degreeBasisLift G))) K := by
  refine ⟨fun x => ?_⟩
  have hx : x ∈ IntermediateField.adjoin (degreeZeroField G) (Set.range (degreeBasisLift G)) := by
    rw [adjoin_degreeBasisLift_eq_top]; trivial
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

noncomputable def monomialDegree (G : Desingularization.LogRegularModels.TorusGrading k K j) (d : Fin G.torusRank →₀ ℕ) : Fin j → ℤ :=
  ∑ i, ((d i : ℕ) : ℤ) • (degreeLatticeBasis G i : Fin j → ℤ)

theorem monomialDegree_injective (G : Desingularization.LogRegularModels.TorusGrading k K j) : Function.Injective (monomialDegree G) := by
  intro d d' h
  have h1 : (∑ i, ((d i : ℕ) : ℤ) • degreeLatticeBasis G i) = ∑ i, ((d' i : ℕ) : ℤ) • degreeLatticeBasis G i := by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    exact h
  have h2 := congrArg (fun x => ⇑((degreeLatticeBasis G).repr x)) h1
  simp only [(degreeLatticeBasis G).repr_sum_self] at h2
  ext i
  exact_mod_cast congrFun h2 i

theorem algebraicIndependent_degreeBasisLift (G : Desingularization.LogRegularModels.TorusGrading k K j) : AlgebraicIndependent (degreeZeroField G) (degreeBasisLift G) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hne
  obtain ⟨d0, hd0⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hne)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hp
  let v : p.support → K := fun d =>
    algebraMap (degreeZeroField G) K (p.coeff d) * ∏ i, degreeBasisLift G i ^ (d : Fin G.torusRank →₀ ℕ) i
  have hv : ∀ d, v d ∈ G.pc (monomialDegree G d.1) := by
    intro d
    have h1 : algebraMap (degreeZeroField G) K (p.coeff d.1) ∈ G.pc 0 := (p.coeff d.1).2
    have h2 : ∏ i, degreeBasisLift G i ^ (d : Fin G.torusRank →₀ ℕ) i ∈ G.pc (monomialDegree G d.1) := by
      have := prod_zpow_degreeBasisLift_mem G (fun i => ((d : Fin G.torusRank →₀ ℕ) i : ℤ))
      simpa [monomialDegree] using this
    have h3 := G.mul _ _ _ _ h1 h2
    rw [zero_add] at h3
    exact h3
  have hv0 : ∀ d, v d ≠ 0 := by
    intro d
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (degreeBasisLift_ne_zero G i))
    have := MvPolynomial.mem_support_iff.mp d.2
    intro h; apply this
    exact Subtype.ext h
  have hind : iSupIndep (fun d : p.support => G.pc (monomialDegree G d.1)) :=
    G.indep.comp ((monomialDegree_injective G).comp Subtype.val_injective)
  have hli := iSupIndep.linearIndependent _ hind hv hv0
  have hsum : ∑ d : p.support, v d = 0 :=
    (Finset.sum_coe_sort p.support (fun d =>
      algebraMap (degreeZeroField G) K (p.coeff d) * ∏ i, degreeBasisLift G i ^ d i)).trans hp
  have := Fintype.linearIndependent_iff.mp hli (fun _ => (1 : k)) (by simpa using hsum)
    ⟨d0, hd0⟩
  exact one_ne_zero this

theorem trdeg_degreeZeroField_eq_rk (G : Desingularization.LogRegularModels.TorusGrading k K j) : Algebra.trdeg (degreeZeroField G) K = G.torusRank := by
  have hb : IsTranscendenceBasis (degreeZeroField G) (degreeBasisLift G) :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨algebraicIndependent_degreeBasisLift G, isAlgebraic_adjoin_degreeBasisLift G⟩
  have h := hb.lift_cardinalMk_eq_trdeg
  rw [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at h
  exact h.symm

theorem trdeg_eq_eff_add_rk (G : Desingularization.LogRegularModels.TorusGrading k K j) : Algebra.trdeg k K = G.effectiveDim + G.torusRank := by
  rw [Desingularization.LogRegularModels.TorusGrading.effectiveDim, adjoin_gradedPiece_zero_eq_degreeZeroField, ← trdeg_degreeZeroField_eq_rk G]
  exact (trdeg_add_eq (A := K) k (degreeZeroField G)).symm

end Desingularization.SemistableReduction.BirationalAlgebra.DegreeZeroField
