import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.UnitMonomialExponents
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace UnitExponents

theorem exists_eq_sub_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (a : Fin r → ℤ) : ∃ a1 ∈ Q, ∃ a2 ∈ Q, a = a1 - a2 := by
  have ha : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := hQ ▸ AddSubgroup.mem_top a
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, by simp⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b1, hb1, b2, hb2, rfl⟩ := hx
    obtain ⟨c1, hc1, c2, hc2, rfl⟩ := hy
    exact ⟨b1 + c1, Q.add_mem hb1 hc1, b2 + c2, Q.add_mem hb2 hc2, by abel⟩
  | neg x _ hx =>
    obtain ⟨b1, hb1, b2, hb2, rfl⟩ := hx
    exact ⟨b2, hb2, b1, hb1, by abel⟩

end UnitExponents
open Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialSpanIdeals Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitExponents

theorem monomialUnitExponentZero_of_existsLogChartNearPoint (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hG : ExistsLogChartNearPoint k) :
    MonomialUnitExponentZero k := by
  intro K _ _ π R hR C a ha
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨a₀, ha₀, hord, hrad⟩ := C.bdry
  set g : K := laurentMonomial C.e a₀ with hgdef
  have hg : g ∈ R := laurentMonomial_mem C ha₀
  obtain ⟨f, hfA, hfU, hgf⟩ := hB.spread (T := {g}) hRA (Set.finite_singleton g)
    (Set.singleton_subset_iff.2 hg)
  obtain ⟨hA1, hspec1⟩ := hB.away_chart hA hfA hfU.2.1
  have hRA1 : R ∈ Desingularization.LogRegularModels.spec (away A f) := by rw [hspec1]; exact ⟨hRA, hfU⟩
  let π' : Desingularization.LogRegularModels.IdealSheaf k K := fun R' => Desingularization.LogRegularModels.spanIn R' {g}
  have hgen : IsGeneratedOn (away A f) π' {g} := ⟨hgf, fun _ _ => rfl⟩
  let C' : Desingularization.LogRegularModels.LogCoordinates R (π' R) := { C with
    bdry := ⟨a₀, ha₀, hord, by
      change Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R {g}) = Desingularization.LogRegularModels.radical R {g}
      unfold Desingularization.LogRegularModels.radical; rw [spanIn_idem]⟩ }
  obtain ⟨s, hsA, hsU, a₁, hLC⟩ := hG K π' (away A f) R hA1 hRA1 ⟨{g}, Set.finite_singleton g, hgen⟩ C'
  obtain ⟨_, hspec2⟩ := hB.away_chart hA1 hsA hsU.2.1
  have hRA2 : R ∈ Desingularization.LogRegularModels.spec (away (away A f) s) := by rw [hspec2]; exact ⟨hRA1, hsU⟩
  obtain ⟨_, hAR, hloc⟩ := hB.spec_iff.1 hRA2
  obtain ⟨hPA, hEt⟩ := hLC.2.2.2.2.1
  have hInd := hLC.2.2.2.2.2.1
  obtain ⟨a1, h1, a2, h2, rfl⟩ := exists_eq_sub_of_closure_eq_top C.gen a
  obtain ⟨α, hα, β, hβ, hβU, hx⟩ := hloc _ ha.1
  have key : β * laurentMonomial C.e a1 = α * laurentMonomial C.e a2 := by
    have : laurentMonomial C.e a1 = laurentMonomial C.e (a1 - a2) * laurentMonomial C.e a2 := by rw [← laurentMonomial_add]; simp
    rw [this, hx]; field_simp [hβU.2.1]
  have hmemP : ∀ b ∈ C.Q, laurentMonomial C.e b ∈ monomialSubalgebra (k := k) C.e C.Q C.y C.W :=
    fun b hb => Algebra.subset_adjoin (Or.inl (Or.inl ⟨b, hb, rfl⟩))
  obtain ⟨t, ht, htU, h', hh', heq⟩ := exists_unit_mul_eq_of_isEtaleInclusion hPA hAR hEt C.maxl (hmemP a1 h1) (hmemP a2 h2) hα hβ hβU key
  obtain ⟨q, hq, hq'⟩ := exists_eq_add_of_unit_mul_laurentMonomial_eq hInd (hPA.trans hAR) C.maxl (fun q hq h0 => laurentMonomial_mem_nonUnits C hq h0) h1 h2 ht htU
    hh' heq
  have hdiff : a1 - a2 = q := by rw [hq']; abel
  by_contra h0
  rw [hdiff] at ha h0
  exact (laurentMonomial_mem_nonUnits C hq h0).2 ha

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
