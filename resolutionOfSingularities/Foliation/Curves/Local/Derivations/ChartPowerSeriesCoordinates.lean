import Foliation.Curves.Local.Derivations.BlockEvaluationOfLaurentMultiples
import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian

universe u

open MvPowerSeries

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace TowerChart

variable (c : TowerChart F T)

noncomputable def coords : Fin F.valueRank ⊕ T.Index → Ω := Sum.elim c.monomial c.normalizedCoord

abbrev PowerSeriesRing := MvPowerSeries (Fin F.valueRank ⊕ T.Index) c.residueField

noncomputable abbrev coordPolySubalgebra : Subalgebra c.residueField Ω := Algebra.adjoin c.residueField (Set.range c.coords)

noncomputable abbrev coordPolySubalgebraOverBase : Subalgebra k Ω := Algebra.adjoin k ((c.residueField : Set Ω) ∪ Set.range c.monomial ∪
    {v | ∃ p : T.Index, p.1.val < T.numBlocks ∧ c.normalizedCoord p = v})

theorem kap_mem_coordPolySubalgebra {v : Ω} (hv : v ∈ c.residueField) : v ∈ c.coordPolySubalgebra := by
  have := (c.coordPolySubalgebra).algebraMap_mem (⟨v, hv⟩ : c.residueField)
  exact this

theorem coords_mem_coordPolySubalgebra (e : Fin F.valueRank ⊕ T.Index) : c.coords e ∈ c.coordPolySubalgebra := Algebra.subset_adjoin ⟨e, rfl⟩

theorem mem_coordPolySubalgebra_of_mem_coordPolySubalgebraOverBase {v : Ω} (hv : v ∈ c.coordPolySubalgebraOverBase) : v ∈ c.coordPolySubalgebra := by
  have hle : c.coordPolySubalgebraOverBase ≤ c.coordPolySubalgebra.restrictScalars k := by
    rw [Algebra.adjoin_le_iff]
    intro v hv
    rcases hv with (hv | ⟨i, rfl⟩) | ⟨p, -, rfl⟩
    · exact c.kap_mem_coordPolySubalgebra hv
    · exact c.coords_mem_coordPolySubalgebra (Sum.inl i)
    · exact c.coords_mem_coordPolySubalgebra (Sum.inr p)
  exact hle hv

theorem mem_coordPolySubalgebraOverBase_of_mem_coordPolySubalgebra {v : Ω} (hv : v ∈ c.coordPolySubalgebra) : v ∈ c.coordPolySubalgebraOverBase := by
  induction hv using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨e | p, rfl⟩ := hx
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨e, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨p, p.1.isLt, rfl⟩)
  | algebraMap r => exact Algebra.subset_adjoin (Or.inl (Or.inl r.2))
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

theorem aeval_coords_mem_coordPolySubalgebra (Q : MvPolynomial (Fin F.valueRank ⊕ T.Index) c.residueField) :
    MvPolynomial.aeval c.coords Q ∈ c.coordPolySubalgebra := by
  show MvPolynomial.aeval c.coords Q ∈ Algebra.adjoin c.residueField (Set.range c.coords)
  rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q, rfl⟩

theorem aeval_coords_mem_coordPolySubalgebraOverBase (Q : MvPolynomial (Fin F.valueRank ⊕ T.Index) c.residueField) :
    MvPolynomial.aeval c.coords Q ∈ c.coordPolySubalgebraOverBase := c.mem_coordPolySubalgebraOverBase_of_mem_coordPolySubalgebra (c.aeval_coords_mem_coordPolySubalgebra Q)

variable {c} (hind : AlgebraicIndependent c.residueField c.coords)

noncomputable def toPowerSeries : c.coordPolySubalgebraOverBase →ₐ[k] c.PowerSeriesRing where
  toFun s := ((hind.aevalEquiv.symm ⟨s.1, c.mem_coordPolySubalgebra_of_mem_coordPolySubalgebraOverBase s.2⟩ :
    MvPolynomial (Fin F.valueRank ⊕ T.Index) c.residueField) : MvPowerSeries (Fin F.valueRank ⊕ T.Index) c.residueField)
  map_one' := by
    have : (⟨(1 : c.coordPolySubalgebraOverBase).1, c.mem_coordPolySubalgebra_of_mem_coordPolySubalgebraOverBase (1 : c.coordPolySubalgebraOverBase).2⟩ : c.coordPolySubalgebra) = 1 := rfl
    rw [this, map_one, MvPolynomial.coe_one]
  map_mul' a b := by
    have : (⟨(a * b : c.coordPolySubalgebraOverBase).1, c.mem_coordPolySubalgebra_of_mem_coordPolySubalgebraOverBase (a * b : c.coordPolySubalgebraOverBase).2⟩ : c.coordPolySubalgebra) =
      ⟨a.1, c.mem_coordPolySubalgebra_of_mem_coordPolySubalgebraOverBase a.2⟩ * ⟨b.1, c.mem_coordPolySubalgebra_of_mem_coordPolySubalgebraOverBase b.2⟩ := rfl
    rw [this, map_mul, MvPolynomial.coe_mul]
  map_zero' := by
    have : (⟨(0 : c.coordPolySubalgebraOverBase).1, c.mem_coordPolySubalgebra_of_mem_coordPolySubalgebraOverBase (0 : c.coordPolySubalgebraOverBase).2⟩ : c.coordPolySubalgebra) = 0 := rfl
    rw [this, map_zero, MvPolynomial.coe_zero]
  map_add' a b := by
    have : (⟨(a + b : c.coordPolySubalgebraOverBase).1, c.mem_coordPolySubalgebra_of_mem_coordPolySubalgebraOverBase (a + b : c.coordPolySubalgebraOverBase).2⟩ : c.coordPolySubalgebra) =
      ⟨a.1, c.mem_coordPolySubalgebra_of_mem_coordPolySubalgebraOverBase a.2⟩ + ⟨b.1, c.mem_coordPolySubalgebra_of_mem_coordPolySubalgebraOverBase b.2⟩ := rfl
    rw [this, map_add, MvPolynomial.coe_add]
  commutes' r := by
    have : (⟨(algebraMap k c.coordPolySubalgebraOverBase r).1, c.mem_coordPolySubalgebra_of_mem_coordPolySubalgebraOverBase (algebraMap k c.coordPolySubalgebraOverBase r).2⟩ : c.coordPolySubalgebra) =
      algebraMap c.residueField c.coordPolySubalgebra (algebraMap k c.residueField r) :=
      Subtype.ext (IsScalarTower.algebraMap_apply k c.residueField Ω r)
    change ((hind.aevalEquiv.symm _ : MvPolynomial (Fin F.valueRank ⊕ T.Index) c.residueField) :
      MvPowerSeries (Fin F.valueRank ⊕ T.Index) c.residueField) = _
    rw [this, AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.coe_C,
      MvPowerSeries.algebraMap_apply]

theorem toPowerSeries_apply (s : c.coordPolySubalgebraOverBase) : toPowerSeries hind s = ((hind.aevalEquiv.symm ⟨s.1, c.mem_coordPolySubalgebra_of_mem_coordPolySubalgebraOverBase s.2⟩ :
    MvPolynomial (Fin F.valueRank ⊕ T.Index) c.residueField) : MvPowerSeries (Fin F.valueRank ⊕ T.Index) c.residueField) := rfl

theorem toPowerSeries_aeval_coords (Q : MvPolynomial (Fin F.valueRank ⊕ T.Index) c.residueField) :
    toPowerSeries hind ⟨MvPolynomial.aeval c.coords Q, c.aeval_coords_mem_coordPolySubalgebraOverBase Q⟩ =
      (Q : MvPowerSeries (Fin F.valueRank ⊕ T.Index) c.residueField) := by
  rw [toPowerSeries_apply]
  have : (⟨MvPolynomial.aeval c.coords Q, c.mem_coordPolySubalgebra_of_mem_coordPolySubalgebraOverBase (c.aeval_coords_mem_coordPolySubalgebraOverBase Q)⟩ : c.coordPolySubalgebra) =
    hind.aevalEquiv Q := Subtype.ext (hind.aevalEquiv_apply_coe Q).symm
  simp only
  rw [this, AlgEquiv.symm_apply_apply]

end TowerChart

end Foliation.Curves.Local.Derivations
