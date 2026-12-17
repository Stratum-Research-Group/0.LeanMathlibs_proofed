import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem localSeminorm_ext {g g' : LocalSeminorm k K} (hR : g.R = g'.R) (hv : ∀ f, g.v f = g'.v f) : g = g' := by
  cases g; cases g'
  simp only at hR hv
  subst hR
  have : ‹K → ℝ› = ‹K → ℝ› := rfl
  congr
  funext f; exact hv f

theorem toFun_ne_zero_of_point_eq_top {g : LocalSeminorm k K} (hg : g.R = ⊤) {x : K} (hx : x ≠ 0) : g.v x ≠ 0 := by
  have hxR : x ∈ g.R := by rw [hg]; trivial
  intro h
  have := (g.supp x hxR).1 h
  apply this
  refine ⟨hxR, hx, ?_⟩
  rw [hg]; trivial

theorem toFun_div_of_point_eq_top {g : LocalSeminorm k K} (hg : g.R = ⊤) {a b : K} (hb : b ≠ 0) : g.v (a / b) = g.v a / g.v b := by
  have hm := g.mul (a / b) (by rw [hg]; trivial) b (by rw [hg]; trivial)
  rw [div_mul_cancel₀ a hb] at hm
  rw [hm, mul_div_assoc, div_self (toFun_ne_zero_of_point_eq_top hg hb), mul_one]

theorem eq_of_toFun_eq_on_mem_spec (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) [FaithfulSMul k K] {g g' : LocalSeminorm k K} (hg : g.R = ⊤) (hg' : g'.R = ⊤)
    {A R : Subalgebra k K} (hA : IsNormalAffineChart A) (hR : R ∈ spec A) (h : ∀ f ∈ R, g.v f = g'.v f) : g = g' := by
  have hAR : A ≤ R := ((hB.spec_iff).1 hR).2.1
  refine localSeminorm_ext (hg.trans hg'.symm) fun x => ?_
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
  rw [toFun_div_of_point_eq_top hg hb0, toFun_div_of_point_eq_top hg' hb0, h a (hAR ha), h b (hAR hb)]
end

theorem sSup_biUnion_eq_of_forall_sSup_eq {ι : Type*} {S : ι → Set ℝ} {I : Set ι} {c : ℝ} (hI : I.Nonempty)
    (hne : ∀ i ∈ I, (S i).Nonempty) (hbdd : ∀ i ∈ I, BddAbove (S i)) (hc : ∀ i ∈ I, sSup (S i) = c) :
    sSup {t | ∃ i ∈ I, t ∈ S i} = c := by
  obtain ⟨i₀, hi₀⟩ := hI
  have hub : ∀ t ∈ {t | ∃ i ∈ I, t ∈ S i}, t ≤ c := by
    rintro t ⟨i, hi, ht⟩
    rw [← hc i hi]
    exact le_csSup (hbdd i hi) ht
  have hT : BddAbove {t | ∃ i ∈ I, t ∈ S i} := ⟨c, hub⟩
  apply le_antisymm
  · obtain ⟨t, ht⟩ := hne i₀ hi₀
    exact csSup_le ⟨t, i₀, hi₀, ht⟩ hub
  · rw [← hc i₀ hi₀]
    exact csSup_le_csSup hT (hne i₀ hi₀) fun t ht => ⟨i₀, hi₀, ht⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence
