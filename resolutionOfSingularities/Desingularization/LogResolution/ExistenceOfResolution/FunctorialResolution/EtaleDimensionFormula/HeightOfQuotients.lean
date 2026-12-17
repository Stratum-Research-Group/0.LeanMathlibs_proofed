import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.HeightOfQuotients
universe u

section

open Ideal

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.height_eq_height_map_quotient_add_one {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] {r : R} (hr : r ≠ 0)
    (Q : Ideal R) [hQ : Q.IsPrime] (hrQ : r ∈ Q) :
    Q.height = (Q.map (Ideal.Quotient.mk (Ideal.span {r}))).height + 1 := by
  refine le_antisymm (height_le_height_add_one_of_mem hrQ) ?_
  set mk := Ideal.Quotient.mk (Ideal.span {r})
  have hker : RingHom.ker mk ≤ Q := by
    rw [Ideal.mk_ker, Ideal.span_le, Set.singleton_subset_iff]; exact hrQ
  have hQb : (Q.map mk).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  obtain ⟨l, hl, hlen⟩ := (Q.map mk).exists_ltSeries_length_eq_height
  let l' : LTSeries (PrimeSpectrum R) := l.map (PrimeSpectrum.comap mk)
    (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
  have hhead : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) < l'.head := by
    refine lt_of_le_of_ne bot_le (fun h => hr ?_)
    have : r ∈ l'.head.asIdeal := by
      simp only [l', LTSeries.head_map, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self r)]
      exact Ideal.zero_mem _
    rw [← h] at this
    exact this
  let l'' := l'.cons _ hhead
  have hlast : l''.last = ⟨Q, hQ⟩ := by
    simp only [l'', RelSeries.last_cons, l', LTSeries.last_map, hl]
    ext1
    simp only [PrimeSpectrum.comap_asIdeal]
    exact Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective _ |>.trans (sup_eq_left.mpr hker)
  have hlen'' : l''.length = l.length + 1 := by simp [l'', l']
  rw [(⟨Q, hQ⟩ : PrimeSpectrum R).height_eq_orderHeight.symm.trans rfl |>.symm.trans rfl, ← hlen]
  have := Order.length_le_height (p := l'') (x := (⟨Q, hQ⟩ : PrimeSpectrum R)) hlast.le
  rw [hlen''] at this
  exact_mod_cast this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.HeightOfQuotients
