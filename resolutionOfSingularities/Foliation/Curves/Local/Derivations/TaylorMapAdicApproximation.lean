import Foliation.Curves.Local.Derivations.ChartRingToPowerSeries

universe u

open MvPowerSeries

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace TowerChart

variable {c : TowerChart F T} (H : c.PowerSeriesEmbeddingHypotheses)

abbrev RegularParameterIndex (F : MonomialFrame K) (T : BlockTower Ω) := Fin F.valueRank ⊕ T.Index

theorem z_mem_R (e : RegularParameterIndex F T) : c.coords e ∈ c.stageRing T.numBlocks := by
  rcases e with i | p
  · exact c.xp_mem_R i _
  · exact c.u_mem_R p p.1.isLt

noncomputable def regularParameter (e : RegularParameterIndex F T) : c.stageRing T.numBlocks := ⟨c.coords e, z_mem_R e⟩

noncomputable def regularParameterIdeal (c : TowerChart F T) : Ideal (c.stageRing T.numBlocks) := Ideal.span (Set.range (regularParameter (c := c)))

theorem regularParameter_mem_regularParameterIdeal (e : RegularParameterIndex F T) : regularParameter (c := c) e ∈ regularParameterIdeal c :=
  Ideal.subset_span (Set.mem_range_self e)

include H

theorem norm_lt_one_iff_mem_regularParameterIdeal (s : c.stageRing T.numBlocks) : ‖(s : Ω)‖ < 1 ↔ s ∈ regularParameterIdeal c := by
  rw [R_norm_lt_one_iff_mem_span H.chartRingsRegularHenselisation H.isTower H.isChart le_rfl s]
  have : {s' : c.stageRing T.numBlocks | (∃ i, (s' : Ω) = c.monomial i) ∨ ∃ p : T.Index, p.1.val < T.numBlocks ∧ (s' : Ω) = c.normalizedCoord p}
      = Set.range (regularParameter (c := c)) := by
    ext s'
    constructor
    · rintro (⟨i, hi⟩ | ⟨p, -, hp⟩)
      · exact ⟨Sum.inl i, Subtype.ext hi.symm⟩
      · exact ⟨Sum.inr p, Subtype.ext hp.symm⟩
    · rintro ⟨e | p, rfl⟩
      · exact Or.inl ⟨e, rfl⟩
      · exact Or.inr ⟨p, p.1.isLt, rfl⟩
  rw [this]; rfl

theorem regularParameterIdeal_ne_top : regularParameterIdeal c ≠ ⊤ := by
  intro h
  have := (norm_lt_one_iff_mem_regularParameterIdeal H 1).2 (h ▸ Submodule.mem_top)
  simp at this

theorem polyEvalInChartRing_add (Q Q' : MvPolynomial (RegularParameterIndex F T) c.residueField) : polyEvalInChartRing H (Q + Q') = polyEvalInChartRing H Q + polyEvalInChartRing H Q' :=
  Subtype.ext (map_add _ _ _)

theorem polyEvalInChartRing_mul (Q Q' : MvPolynomial (RegularParameterIndex F T) c.residueField) : polyEvalInChartRing H (Q * Q') = polyEvalInChartRing H Q * polyEvalInChartRing H Q' :=
  Subtype.ext (map_mul _ _ _)

theorem polyEvalInChartRing_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (RegularParameterIndex F T) c.residueField) :
    polyEvalInChartRing H (∑ i ∈ s, f i) = ∑ i ∈ s, polyEvalInChartRing H (f i) :=
  Subtype.ext (by simp [polyEvalInChartRing, map_sum])

theorem polyEvalInChartRing_X (e : RegularParameterIndex F T) : polyEvalInChartRing H (MvPolynomial.X e) = regularParameter e :=
  Subtype.ext (MvPolynomial.aeval_X _ _)

theorem polyEvalInChartRing_C (a : c.residueField) : ((polyEvalInChartRing H (MvPolynomial.C a) : c.stageRing T.numBlocks) : Ω) = a :=
  MvPolynomial.aeval_C _ _

theorem polyEvalInChartRing_monomial (m : RegularParameterIndex F T →₀ ℕ) (a : c.residueField) :
    polyEvalInChartRing H (MvPolynomial.monomial m a) =
      (⟨algebraMap c.residueField Ω a, c.kap_subset_R T.numBlocks a.2⟩ : c.stageRing T.numBlocks) *
        ∏ e ∈ m.support, (regularParameter e) ^ m e := by
  apply Subtype.ext
  simp [polyEvalInChartRing, MvPolynomial.aeval_monomial, Finsupp.prod, regularParameter]

theorem polyEvalInChartRing_monomial_mem_regularParameterIdeal_pow (m : RegularParameterIndex F T →₀ ℕ) (a : c.residueField) :
    polyEvalInChartRing H (MvPolynomial.monomial m a) ∈ regularParameterIdeal c ^ m.degree := by
  rw [polyEvalInChartRing_monomial H]
  refine Ideal.mul_mem_left _ _ ?_
  show _ ∈ regularParameterIdeal c ^ (∑ e ∈ m.support, m e)
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (regularParameter_mem_regularParameterIdeal i) _

end TowerChart

end Foliation.Curves.Local.Derivations
