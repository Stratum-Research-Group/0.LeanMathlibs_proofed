import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Mathlib.FieldTheory.FinTrdeg
namespace Desingularization.LogResolution.FFiniteRings.PDegree
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

theorem IsPDegree.unique {K : Type u} [Field K] {n m : ℕ} (h : HasPDegree (ringExpChar K) K n)
    (h' : HasPDegree (ringExpChar K) K m) : n = m := by
  obtain ⟨hp, hc⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K h.1
  have : Fact (ringExpChar K).Prime := ⟨hp⟩
  exact (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite (ringExpChar K) K
    (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.frobeniusFiniteOfHasPDegree (ringExpChar K) K n h.2)).2 n m h.2 h'.2

theorem exists_hasPDegree (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : ∃ e, HasPDegree (ringExpChar k) k e := by
  obtain ⟨hp, hc⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  have : Fact (ringExpChar k).Prime := ⟨hp⟩
  obtain ⟨e, he⟩ :=
    (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite (ringExpChar k) k (Desingularization.LogResolution.FrobeniusFinite.finite_frobenius_of_charP k _)).1
  exact ⟨e, Desingularization.LogResolution.FFiniteCharPos.pos, he⟩

noncomputable def pDegree (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : ℕ := (exists_hasPDegree k).choose

theorem hasPDegree_pDegree (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : HasPDegree (ringExpChar k) k (pDegree k) :=
  (exists_hasPDegree k).choose_spec

def PDegreeEqTrdegAddPDegree (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : Prop := ∀ (L : Type u) [Field L] [Algebra k L]
  [Algebra.EssFiniteType k L] (d : ℕ), Algebra.trdeg k L = d → HasPDegree (ringExpChar L) L (d + pDegree k)

theorem pDegreeEqTrdegAddPDegree_of_pDegreeAddTrdeg (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
    (h : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PDegreeAddTrdeg.{u} p) : PDegreeEqTrdegAddPDegree k := by
  intro L _ _ _ d hd
  obtain ⟨hp, hc⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  have : Fact (ringExpChar k).Prime := ⟨hp⟩
  have hL : CharP L (ringExpChar k) := (Algebra.charP_iff k L _).1 hc
  rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k L, add_comm]
  exact ⟨Desingularization.LogResolution.FFiniteCharPos.pos, h _ k L _ d (hasPDegree_pDegree k).2 hd⟩

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem essFiniteType_of_fg_of_isFractionSubalgebra {A : Subalgebra k K} (hA : A.FG) (hf : IsFractionSubalgebra A) :
    Algebra.EssFiniteType k K := by
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA
  have : IsFractionRing A K := IsFractionRing.of_field A K fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hf z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  have : Algebra.EssFiniteType A K :=
    Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  exact Algebra.EssFiniteType.comp k A K

theorem exists_trdeg_eq_natCast [Algebra.EssFiniteType k K] : ∃ d : ℕ, Algebra.trdeg k K = d :=
  Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k K)

variable [Desingularization.LogResolution.FFiniteCharPos k]

theorem PDegreeEqTrdegAddPDegree.hasPDegree_iff_exists_trdeg_eq (h : PDegreeEqTrdegAddPDegree k) [Algebra.EssFiniteType k K] {n : ℕ} :
    HasPDegree (ringExpChar K) K n ↔ ∃ d : ℕ, Algebra.trdeg k K = d ∧ n = d + pDegree k := by
  obtain ⟨d, hd⟩ := exists_trdeg_eq_natCast (k := k) (K := K)
  refine ⟨fun hn => ⟨d, hd, IsPDegree.unique hn (h K d hd)⟩, ?_⟩
  rintro ⟨d', hd', rfl⟩
  exact h K d' hd'

theorem PDegreeEqTrdegAddPDegree.hasPDegree_add_iff_of_trdeg_eq_add (h : PDegreeEqTrdegAddPDegree k) {K' : Type u} [Field K'] [Algebra k K']
    [Algebra.EssFiniteType k K]
    [Algebra.EssFiniteType k K'] {m n : ℕ} (e : Algebra.trdeg k K = (m : ℕ) + Algebra.trdeg k K') :
    HasPDegree (ringExpChar K) K (m + n) ↔ HasPDegree (ringExpChar K') K' n := by
  obtain ⟨d', hd'⟩ := exists_trdeg_eq_natCast (k := k) (K := K')
  have hd : Algebra.trdeg k K = (m + d' : ℕ) := by rw [e, hd', Nat.cast_add]
  have h1 := h K _ hd
  have h2 := h K' _ hd'
  constructor
  · intro hn
    have := IsPDegree.unique hn h1
    rwa [show n = d' + pDegree k by omega]
  · intro hn
    have := IsPDegree.unique hn h2
    rwa [show m + n = m + d' + pDegree k by omega]

end
end Desingularization.LogResolution.FFiniteRings.PDegree
