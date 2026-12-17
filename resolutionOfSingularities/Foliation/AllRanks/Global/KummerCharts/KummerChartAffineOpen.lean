import Foliation.AllRanks.Global.KummerCharts.KummerGroupActionOnChart
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank

namespace Foliation.AllRanks.Global.KummerCharts
open Polynomial Statement.RationalCharts

universe u

section K3

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def denominatorIdeal (A' D : Subalgebra k E) (hA'D : A' ≤ D) (x : E) : Ideal A' where
  carrier := {d | (d : E) * x ∈ D}
  add_mem' := by
    intro a b ha hb
    show ((a + b : A') : E) * x ∈ D
    push_cast; rw [add_mul]; exact add_mem ha hb
  zero_mem' := by show ((0 : A') : E) * x ∈ D; simp
  smul_mem' := by
    intro c d hd
    show ((c * d : A') : E) * x ∈ D
    push_cast; rw [mul_assoc]; exact mul_mem (hA'D c.2) hd

theorem mem_of_forall_maximal_exists_mul_mem (A' D : Subalgebra k E) (hA'D : A' ≤ D) (x : E)
    (H : ∀ P : Ideal A', P.IsMaximal → ∃ d : A', d ∉ P ∧ (d : E) * x ∈ D) : x ∈ D := by
  by_cases hJ : denominatorIdeal A' D hA'D x = ⊤
  · have h1 : (1 : A') ∈ denominatorIdeal A' D hA'D x := by rw [hJ]; trivial
    have : ((1 : A') : E) * x ∈ D := h1
    simpa using this
  · obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal _ hJ
    obtain ⟨d, hdP, hd⟩ := H P hP
    exact absurd (hJP hd) hdP

theorem isKummerDatum_of_affineOpen (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (hD : IsKummerDatum K A piA G m h e)
    (A' : Subalgebra k E) (hAA' : A ≤ A') (hA'K : ∀ a ∈ A', a ∈ K) (hfg : A'.FG)
    (hloc : ∀ P : Ideal A', P.IsPrime → localizationAt A' P = localizationAt A (P.comap (Subalgebra.inclusion hAA'))) :
    IsKummerDatum K A' (piA.map (Subalgebra.inclusion hAA')) G m h e := by
  have hnorm : IsIntegrallyClosed A' := by
    rw [isIntegrallyClosed_subalgebra_iff]
    rintro x hx ⟨a, ha, b, hb, hb0, rfl⟩
    refine mem_of_forall_maximal_exists_mul_mem A' A' le_rfl _ (fun P hP => ?_)
    have hPp : P.IsPrime := hP.isPrime
    have hpp : (P.comap (Subalgebra.inclusion hAA')).IsPrime := Ideal.comap_isPrime _ _
    have hic : IsIntegrallyClosed (localizationAt A (P.comap (Subalgebra.inclusion hAA'))) :=
      Local.Slicing.isIntegrallyClosed_localizationAt A _ hpp hD.isIntegrallyClosed
    rw [← hloc P hPp] at hic
    have hle : A' ≤ localizationAt A' P := Local.Slicing.le_localizationAt A' P hPp
    have hmem : a / b ∈ localizationAt A' P :=
      (isIntegrallyClosed_subalgebra_iff (localizationAt A' P)).1 hic _ (isIntegral_mono_subalgebra hle hx) ⟨a, hle ha, b, hle hb, hb0, rfl⟩
    obtain ⟨c, d, hd, hcd⟩ := exists_eq_div_of_mem_localizationAt A' P hPp hmem
    refine ⟨d, hd, ?_⟩
    have hd0 : (d : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime A' P hPp hd
    rw [hcd, mul_div_cancel₀ _ hd0]
    exact c.2
  exact
    { isAlgClosed_base := hD.isAlgClosed_base
      charZero_base := hD.charZero_base
      isAlgClosed_ambient := hD.isAlgClosed_ambient
      fg := hfg
      isIntegrallyClosed := hnorm
      mem_functionField := hA'K
      exists_eq_div := fun x hx => by
        obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hD.exists_eq_div x hx
        exact ⟨a, hAA' ha, b, hAA' hb, hb0, rfl⟩
      rootDegree_pos := hD.rootDegree_pos
      equationOrder_pos := hD.equationOrder_pos
      frame_mem_ne_zero := hD.frame_mem_ne_zero
      equation_mem_ne_zero := hD.equation_mem_ne_zero
      isUnit_localizationAt_of_not_le := fun P hP hPZ => by
        have hPZ' : ¬ piA ≤ P.comap (Subalgebra.inclusion hAA') := fun h' =>
          hPZ (Ideal.map_le_iff_le_comap.2 h')
        rw [hloc P hP]
        exact hD.isUnit_localizationAt_of_not_le _ (Ideal.comap_isPrime _ _) hPZ' }

theorem kummerChart_affineOpen_eq_sup (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (hD : IsKummerDatum K A piA G m h e)
    (A' : Subalgebra k E) (hAA' : A ≤ A') (hA'K : ∀ a ∈ A', a ∈ K)
    (hloc : ∀ P : Ideal A', P.IsPrime → localizationAt A' P = localizationAt A (P.comap (Subalgebra.inclusion hAA'))) :
    kummerChart K A' G m h e = kummerChart K A G m h e ⊔ A' := by
  apply le_antisymm
  · intro x hx
    have hA'D : A' ≤ kummerChart K A G m h e ⊔ A' := le_sup_right
    refine mem_of_forall_maximal_exists_mul_mem A' _ hA'D x (fun P hP => ?_)
    have hPp : P.IsPrime := hP.isPrime
    set p := P.comap (Subalgebra.inclusion hAA') with hpdef
    have hpp : p.IsPrime := Ideal.comap_isPrime _ _
    have hle : A' ≤ localizationAt A' P := Local.Slicing.le_localizationAt A' P hPp
    have hxR : IsIntegral (localizationAt A p) x := by
      rw [← hloc P hPp]; exact isIntegral_mono_subalgebra hle hx.1
    letI : Algebra A (localizationAt A p) := (Subalgebra.inclusion (Local.Slicing.le_localizationAt A p hpp)).toRingHom.toAlgebra
    haveI := Local.Slicing.isLocalization_localizationAt A p hpp
    haveI : IsScalarTower A (localizationAt A p) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    obtain ⟨⟨s, hs⟩, hsx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hxR
    rw [Submonoid.smul_def, Algebra.smul_def] at hsx
    have hsC : (s : E) * x ∈ kummerChart K A G m h e :=
      ⟨hsx, mul_mem (mem_kummerField_of_mem K G m h e (hD.mem_functionField _ s.2)) hx.2⟩
    refine ⟨⟨s, hAA' s.2⟩, ?_, le_sup_left (a := kummerChart K A G m h e) hsC⟩
    intro hsP
    exact hs (show s ∈ p from hsP)
  · refine sup_le (fun x hx => ⟨isIntegral_mono_subalgebra hAA' hx.1, hx.2⟩) (le_kummerChart K A' G m h e hA'K)

theorem kummerChartBaseChangeOpen (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) : KummerChartBaseChangeOpen K A piA G m h e := by
  intro hD A' hAA' hA'K hfg hloc
  exact ⟨isKummerDatum_of_affineOpen K A piA G m h e hD A' hAA' hA'K hfg hloc,
    kummerChart_affineOpen_eq_sup K A piA G m h e hD A' hAA' hA'K hloc⟩

end K3

end Foliation.AllRanks.Global.KummerCharts
