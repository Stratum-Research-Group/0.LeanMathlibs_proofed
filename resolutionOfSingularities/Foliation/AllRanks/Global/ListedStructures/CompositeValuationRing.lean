import Foliation.AllRanks.Global.ListedStructures.GenericPointsInChart
import Foliation.Compat.Algebra.RealValuation
import Foliation.Compat.Algebra.ValuationSubalgebras

namespace Foliation.AllRanks.Global.ListedStructures
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Classical

universe u

variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem add_mem_nonUnits {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {a b : K} (ha : a ∈ nonUnits R) (hb : b ∈ nonUnits R) :
    a + b ∈ nonUnits R := by
  rw [← (ChartProperties.subalgebraSpectrumProperties k).nonU_add hR]
  exact Submodule.add_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)

theorem mul_mem_nonUnits {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {a b : K} (ha : a ∈ R) (hb : b ∈ nonUnits R) :
    a * b ∈ nonUnits R := by
  rw [← (ChartProperties.subalgebraSpectrumProperties k).nonU_add hR]
  have := Submodule.smul_mem (Submodule.span R (nonUnits R)) (⟨a, ha⟩ : R) (Submodule.subset_span hb)
  rwa [Subalgebra.smul_def] at this

theorem zero_mem_nonUnits (R : Subalgebra k K) : (0 : K) ∈ nonUnits R := ⟨R.zero_mem, fun h => h.2.1 rfl⟩

theorem exists_valuation_dominates_le {R V : Subalgebra k K} (hR : IsLocalSubalgebra R) (hV : IsValuationSubalgebra V) (hRV : R ≤ V) :
    ∃ O : Subalgebra k K, IsValuationSubalgebra O ∧ O ≤ V ∧ Dominates O R := by
  have hVl : IsLocalSubalgebra V := AwaySubalgebras.isLocalSubalgebra_of_isValuationSubalgebra hV
  let T : Subring K :=
    { carrier := {x | ∃ r ∈ R, ∃ m ∈ nonUnits V, x = r + m}
      mul_mem' := by
        rintro _ _ ⟨r, hr, m, hm, rfl⟩ ⟨r', hr', m', hm', rfl⟩
        refine ⟨r * r', R.mul_mem hr hr', r * m' + r' * m + m * m', ?_, by ring⟩
        exact add_mem_nonUnits hVl (add_mem_nonUnits hVl (mul_mem_nonUnits hVl (hRV hr) hm') (mul_mem_nonUnits hVl (hRV hr') hm))
          (mul_mem_nonUnits hVl hm.1 hm')
      one_mem' := ⟨1, R.one_mem, 0, zero_mem_nonUnits V, by ring⟩
      add_mem' := by
        rintro _ _ ⟨r, hr, m, hm, rfl⟩ ⟨r', hr', m', hm', rfl⟩
        exact ⟨r + r', R.add_mem hr hr', m + m', add_mem_nonUnits hVl hm hm', by ring⟩
      zero_mem' := ⟨0, R.zero_mem, 0, zero_mem_nonUnits V, by ring⟩
      neg_mem' := by
        rintro _ ⟨r, hr, m, hm, rfl⟩
        refine ⟨-r, R.neg_mem hr, (-1) * m, mul_mem_nonUnits hVl (V.neg_mem V.one_mem) hm, by ring⟩ }
  let I : Ideal T :=
    { carrier := {x | ∃ r ∈ nonUnits R, ∃ m ∈ nonUnits V, (x : K) = r + m}
      add_mem' := by
        rintro x y ⟨r, hr, m, hm, e⟩ ⟨r', hr', m', hm', e'⟩
        refine ⟨r + r', add_mem_nonUnits hR hr hr', m + m', add_mem_nonUnits hVl hm hm', ?_⟩
        show (x : K) + (y : K) = _
        rw [e, e']; ring
      zero_mem' := ⟨0, zero_mem_nonUnits R, 0, zero_mem_nonUnits V, by show (0 : K) = 0 + 0; ring⟩
      smul_mem' := by
        rintro ⟨c, r₀, hr₀, m₀, hm₀, rfl⟩ x ⟨r, hr, m, hm, e⟩
        refine ⟨r₀ * r, mul_mem_nonUnits hR hr₀ hr, r₀ * m + m₀ * r + m₀ * m, ?_, ?_⟩
        · exact add_mem_nonUnits hVl (add_mem_nonUnits hVl (mul_mem_nonUnits hVl (hRV hr₀) hm)
            (by rw [mul_comm]; exact mul_mem_nonUnits hVl (hRV hr.1) hm₀)) (mul_mem_nonUnits hVl hm₀.1 hm)
        · show (r₀ + m₀) * (x : K) = _
          rw [e]; ring }
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : T) ∈ I := h ▸ Submodule.mem_top
    obtain ⟨r, hr, m, hm, e⟩ := h1
    have e' : (1 : K) = r + m := e
    have hm' : m = 1 - r := by rw [e']; ring
    rcases hR r hr.1 with hu | hu
    · exact hr.2 hu
    · apply hm.2
      rw [hm']
      exact ⟨hRV hu.1, hu.2.1, hRV hu.2.2⟩
  obtain ⟨B, hTB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hTB' : ∀ x ∈ T, x ∈ B := fun x hx => hTB hx
  have hkB : ∀ c : k, algebraMap k K c ∈ B :=
    fun c => hTB' _ ⟨algebraMap k K c, R.algebraMap_mem c, 0, zero_mem_nonUnits V, by ring⟩
  have hnu : ∀ x : K, x ∈ nonUnits R ∨ x ∈ nonUnits V → x = 0 ∨ x⁻¹ ∉ B := by
    intro x hx
    have hxT : x ∈ T := by
      rcases hx with hx | hx
      · exact ⟨x, hx.1, 0, zero_mem_nonUnits V, by ring⟩
      · exact ⟨0, R.zero_mem, x, hx, by ring⟩
    have hxI : (⟨x, hxT⟩ : T) ∈ I := by
      rcases hx with hx | hx
      · exact ⟨x, hx, 0, zero_mem_nonUnits V, by show x = x + 0; ring⟩
      · exact ⟨0, zero_mem_nonUnits R, x, hx, by show x = 0 + x; ring⟩
    exact B.mem_nonunits_iff_or.1 (hIB ⟨⟨x, hxT⟩, hxI, rfl⟩)
  refine ⟨ValuativeCriterion.toSubalgebra B hkB, ValuativeCriterion.toSubalgebra_isValuationSubalgebra B hkB, ?_, ?_, ?_⟩
  · intro x hx
    have hxB : x ∈ B := hx
    by_contra hxV
    rcases hV x with h | h
    · exact hxV h
    · have hx0 : x ≠ 0 := fun h0 => hxV (h0 ▸ V.zero_mem)
      have hnV : x⁻¹ ∈ nonUnits V := ⟨h, fun hu => hxV (by simpa using hu.2.2)⟩
      rcases hnu x⁻¹ (Or.inr hnV) with h0 | h0
      · exact hx0 (inv_eq_zero.1 h0)
      · exact h0 (by simpa using hxB)
  · intro x hx
    exact hTB' x ⟨x, hx, 0, zero_mem_nonUnits V, by ring⟩
  · intro x hx
    refine ⟨hTB' x ⟨x, hx.1, 0, zero_mem_nonUnits V, by ring⟩, ?_⟩
    rintro ⟨-, hx0, hxi⟩
    rcases hnu x (Or.inl hx) with h0 | h0
    · exact hx0 h0
    · exact h0 hxi

end Foliation.AllRanks.Global.ListedStructures
