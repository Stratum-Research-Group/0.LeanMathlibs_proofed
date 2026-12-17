import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ConnectednessViaDenseRange
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgClosedHenselian
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselianTower
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.GaloisPGroup
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness

variable {p : ℕ} [hp : Fact p.Prime]

theorem pow_eq_one_of_isAlgebraic {S : Type u} [Field S] [Algebra (ZMod p) S] {t : S}
    (ht : IsAlgebraic (ZMod p) t) (h0 : t ≠ 0) : ∃ n, 0 < n ∧ t ^ n = 1 := by
  let K := IntermediateField.adjoin (ZMod p) {t}
  haveI : FiniteDimensional (ZMod p) K := IntermediateField.adjoin.finiteDimensional ht.isIntegral
  haveI : Finite K := Module.finite_of_finite (ZMod p)
  letI : Fintype K := Fintype.ofFinite K
  let t' : K := IntermediateField.AdjoinSimple.gen (ZMod p) t
  have ht' : t' ≠ 0 := fun h => h0 (by simpa [t'] using congrArg Subtype.val h)
  have h1 := FiniteField.pow_card_sub_one_eq_one t' ht'
  have hc : 1 < Fintype.card K := Fintype.one_lt_card
  refine ⟨Fintype.card K - 1, by omega, ?_⟩
  simpa [t'] using congrArg Subtype.val h1

theorem norm_eq_one_of_isAlgebraic {S : Type u} [NormedField S] [Algebra (ZMod p) S] {t : S}
    (ht : IsAlgebraic (ZMod p) t) (h0 : t ≠ 0) : ‖t‖ = 1 := by
  obtain ⟨n, hn, h⟩ := pow_eq_one_of_isAlgebraic ht h0
  have : ‖t‖ ^ n = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg t) hn.ne').mp this

theorem norm_trivial_on_algebraicClosure {S : Type u} [NormedField S] [IsUltrametricDist S] [Algebra (ZMod p) S] :
    Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.trivialValuation (_root_.algebraicClosure (ZMod p) S) S NormedField.valuation := by
  refine Or.inl fun c hc => ?_
  have h0 : (c : S) ≠ 0 := fun h => hc (Subtype.ext h)
  have := norm_eq_one_of_isAlgebraic (p := p) (mem_algebraicClosure_iff.mp c.2) h0
  ext; simpa using this

theorem mem_range_of_isAlgebraic {C S : Type u} [Field C] [Field S] [IsAlgClosed C] [Algebra (ZMod p) C]
    [Algebra (ZMod p) S] (φ : C →+* S) {t : S} (ht : IsAlgebraic (ZMod p) t) :
    t ∈ φ.range := by
  have hm : minpoly (ZMod p) t ≠ 0 := minpoly.ne_zero ht.isIntegral
  set mC := (minpoly (ZMod p) t).map (algebraMap (ZMod p) C)
  have hmC : mC ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap (ZMod p) C).injective).mpr hm
  have hroots := roots_map_of_injective_of_card_eq_natDegree φ.injective
    (IsAlgClosed.card_roots_eq_natDegree (p := mC))
  have hcomp : φ.comp (algebraMap (ZMod p) C) = algebraMap (ZMod p) S := Subsingleton.elim _ _
  have hmS : mC.map φ = (minpoly (ZMod p) t).map (algebraMap (ZMod p) S) := by
    rw [Polynomial.map_map, hcomp]
  have hmem : t ∈ (mC.map φ).roots := by
    rw [mem_roots (Polynomial.map_ne_zero_iff φ.injective |>.mpr hmC), hmS, IsRoot,
      eval_map_algebraMap, minpoly.aeval]
  rw [← hroots] at hmem
  obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp hmem
  exact ⟨r, hr⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
