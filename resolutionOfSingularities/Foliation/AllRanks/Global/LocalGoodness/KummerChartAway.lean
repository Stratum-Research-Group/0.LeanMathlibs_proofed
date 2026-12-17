import Foliation.AllRanks.Global.LocalGoodness.PiGeneratorsAway
import Foliation.AllRanks.Global.KummerCharts.KummerChartAffineOpen
import Foliation.AllRanks.Global.KummerCharts.KummerChartAdmissibleCover

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem awayIn_eq_sup {A : Subalgebra k K} {f : K} {C : Subalgebra k E} (hAC : Statement.mapToExtension K A ≤ C) :
    InvariantIdeals.awayIn C (f : E) = C ⊔ Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f) := by
  have hfinv : ((f : E))⁻¹ ∈ Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f) :=
    Subalgebra.mem_map.2 ⟨f⁻¹, Algebra.subset_adjoin (Or.inr rfl), map_inv₀ K.val f⟩
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact (le_sup_left : C ≤ C ⊔ Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) hx
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact (le_sup_right : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f) ≤ C ⊔ Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) hfinv
  · refine sup_le (KummerCharts.le_awayIn C (f : E)) ?_
    show Subalgebra.map K.val (Desingularization.SemistableReduction.BirationalAlgebra.away A f) ≤ InvariantIdeals.awayIn C (f : E)
    rw [Subalgebra.map_le]
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact KummerCharts.le_awayIn C (f : E) (hAC (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩))
    · rw [Set.mem_singleton_iff] at hx; subst hx
      show K.val f⁻¹ ∈ InvariantIdeals.awayIn C (f : E)
      rw [map_inv₀]
      exact KummerCharts.inv_mem_awayIn C (f : E)

theorem localizationAt_away_eq [Desingularization.PerfectBaseField k] {A : Subalgebra k K} {f : K} (hfA : f ∈ A) (hf0 : f ≠ 0)
    (hle : Statement.mapToExtension K A ≤ Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) (P : Ideal (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f))) (hP : P.IsPrime) :
    Statement.RationalCharts.localizationAt (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) P = Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) (P.comap (Subalgebra.inclusion hle)) := by
  have hfE : (f : E) ≠ 0 := fun h => hf0 (Subtype.ext h)
  have hfinv : ((f : E))⁻¹ ∈ Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f) :=
    Subalgebra.mem_map.2 ⟨f⁻¹, Algebra.subset_adjoin (Or.inr rfl), map_inv₀ K.val f⟩
  have hfA1 : (f : E) ∈ Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f) :=
    Subalgebra.mem_map.2 ⟨f, Algebra.subset_adjoin (Or.inl hfA), rfl⟩
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro z ⟨a, b, hbP, rfl⟩
    obtain ⟨a', ha', hae⟩ := Subalgebra.mem_map.1 a.2
    obtain ⟨b', hb', hbe⟩ := Subalgebra.mem_map.1 b.2
    obtain ⟨n, hn⟩ := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).mem_away hfA hf0).1 ha'
    obtain ⟨m, hm⟩ := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).mem_away hfA hf0).1 hb'
    have hx0 : f ^ n * a' * f ^ m ∈ A := A.mul_mem hn (A.pow_mem hfA m)
    have hy0 : f ^ m * b' * f ^ n ∈ A := A.mul_mem hm (A.pow_mem hfA n)
    let x0 : Statement.mapToExtension K A := ⟨K.val (f ^ n * a' * f ^ m), Subalgebra.mem_map.2 ⟨_, hx0, rfl⟩⟩
    let y0 : Statement.mapToExtension K A := ⟨K.val (f ^ m * b' * f ^ n), Subalgebra.mem_map.2 ⟨_, hy0, rfl⟩⟩
    have hae' : (a : E) = (a' : E) := hae.symm
    have hbe' : (b : E) = (b' : E) := hbe.symm
    have hb0 : (b : E) ≠ 0 := by
      intro h0
      apply hbP
      have : b = 0 := Subtype.ext h0
      rw [this]; exact P.zero_mem
    have hy0Q : y0 ∉ P.comap (Subalgebra.inclusion hle) := by
      intro hQ
      apply hbP
      have hmem : Subalgebra.inclusion hle y0 ∈ P := Ideal.mem_comap.1 hQ
      let v : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f) := ⟨((f : E))⁻¹ ^ (m + n), Subalgebra.pow_mem _ hfinv _⟩
      have hbv : b = Subalgebra.inclusion hle y0 * v := by
        apply Subtype.ext
        show (b : E) = (K.val (f ^ m * b' * f ^ n)) * ((f : E))⁻¹ ^ (m + n)
        rw [hbe']
        simp only [map_mul, map_pow, IntermediateField.val_mk]
        show (b' : E) = ((f : E) ^ m * (b' : E) * (f : E) ^ n) * ((f : E))⁻¹ ^ (m + n)
        rw [inv_pow, pow_add]
        field_simp
      rw [hbv]
      exact P.mul_mem_right v hmem
    refine Algebra.subset_adjoin ⟨x0, y0, hy0Q, ?_⟩
    show (a : E) / (b : E) = K.val (f ^ n * a' * f ^ m) / K.val (f ^ m * b' * f ^ n)
    have hb'0 : (b' : E) ≠ 0 := by rw [← hbe']; exact hb0
    rw [hae', hbe']
    simp only [map_mul, map_pow]
    show (a' : E) / (b' : E) = ((f : E) ^ n * (a' : E) * (f : E) ^ m) / ((f : E) ^ m * (b' : E) * (f : E) ^ n)
    field_simp
  · apply Algebra.adjoin_le
    rintro z ⟨a, b, hbQ, rfl⟩
    exact Algebra.subset_adjoin ⟨Subalgebra.inclusion hle a, Subalgebra.inclusion hle b, hbQ, rfl⟩

theorem kummerChartAwayEq_of_trivializedAffineKummerData (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (hKD : TrivializedAffineKummerData K F X π) : KummerChartAwayEq K F X π := by
  intro hS ff V La A h hL hAh f hfA hf0
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hAle : A ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A f := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hle : Statement.mapToExtension K A ≤ Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f) := Subalgebra.map_mono hAle
  have hch : IsAffineChart (Desingularization.SemistableReduction.BirationalAlgebra.away A f) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).away_chart hAh.1 hfA hf0).1
  have hk3 := KummerCharts.kummerChartBaseChangeOpen K (Statement.mapToExtension K A) (InvariantIdeals.boundaryIdeal (Statement.mapToExtension K A) (piGens K X π A)) (toEFamily ff.equations) ff.rootDegree
    (toEFamily h) La.order (hKD hS ff V La A h hL hAh) (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) hle (mem_of_mem_toE K _) (hch.1.map _)
    (fun P hP => localizationAt_away_eq hfA hf0 hle P hP)
  show KummerCharts.kummerChart K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order =
    InvariantIdeals.awayIn (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) (f : E)
  rw [hk3.2, awayIn_eq_sup (fun x hx => KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ (mem_of_mem_toE K A) hx)]

end Foliation.AllRanks.Global.LocalGoodness
