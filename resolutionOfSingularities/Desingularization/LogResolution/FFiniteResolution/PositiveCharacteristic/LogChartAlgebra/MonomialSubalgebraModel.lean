import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.MonomialSubalgebras

section
variable {r : ℕ}

theorem exists_add_mem_of_closure_eq_top {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (a : Fin r → ℤ) : ∃ b ∈ Q, a + b ∈ Q := by
  have ha : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := hQ ▸ AddSubgroup.mem_top a
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨0, Q.zero_mem, by simpa using hx⟩
  | zero => exact ⟨0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, hxb⟩ := hx
    obtain ⟨c, hc, hyc⟩ := hy
    refine ⟨b + c, Q.add_mem hb hc, ?_⟩
    have := Q.add_mem hxb hyc
    convert this using 1
    abel
  | neg x _ hx =>
    obtain ⟨b, hb, hxb⟩ := hx
    exact ⟨x + b, hxb, by simpa using hb⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.MonomialSubalgebras
