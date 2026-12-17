import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.ValuationPoints
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Mathlib.RingTheory.Etale.StandardEtale
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.HenselianSections
open Polynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_root_sub_algebraMap_mem {L C : Type u} [CommRing L] [Nontrivial L] [CommRing C] [Algebra L C]
    (hroot : ∀ f : L[X], f.Monic → 0 < f.natDegree → ∃ x, f.eval x = 0)
    (Q : Ideal C) [hQ : Q.IsPrime] (x : C) :
    ∀ (n : ℕ) (f : L[X]), f.Monic → f.natDegree = n → aeval x f ∈ Q →
      ∃ r, f.eval r = 0 ∧ x - algebraMap L C r ∈ Q := by
  intro n
  induction n with
  | zero =>
    intro f hf hn hx
    rw [eq_one_of_monic_natDegree_zero hf hn, map_one] at hx
    exact absurd ((Ideal.eq_top_iff_one Q).2 hx) hQ.ne_top
  | succ n ih =>
    intro f hf hn hx
    obtain ⟨a, ha⟩ := hroot f hf (by omega)
    set q := f /ₘ (X - Polynomial.C a) with hq
    have hfq : (X - Polynomial.C a) * q = f := mul_divByMonic_eq_iff_isRoot.2 ha
    have hqm : q.Monic := (monic_X_sub_C a).of_mul_monic_left (hfq.symm ▸ hf)
    have hqn : q.natDegree = n := by
      rw [hq, natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C, hn]; rfl
    rw [← hfq, map_mul] at hx
    simp only [map_sub, aeval_X, aeval_C] at hx
    rcases hQ.mem_or_mem hx with h | h
    · exact ⟨a, ha, h⟩
    · obtain ⟨r, hr, hxr⟩ := ih q hqm hqn h
      refine ⟨r, ?_, hxr⟩
      rw [← hfq, eval_mul, hr, mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.nonempty_section_of_standardEtale {L C : Type u} [CommRing L] [Nontrivial L] [CommRing C] [Algebra L C] [Algebra.IsStandardEtale L C]
    (m : Ideal L) (hloc : ∀ a, a ∉ m → IsUnit a)
    (hroot : ∀ f : L[X], f.Monic → 0 < f.natDegree → ∃ x, f.eval x = 0)
    (Q : Ideal C) [hQ : Q.IsPrime] (hmQ : m ≤ Q.comap (algebraMap L C)) : Nonempty (C →ₐ[L] L) := by
  let P : StandardEtalePresentation L C := Algebra.IsStandardEtale.nonempty_standardEtalePresentation.some
  have hx := P.hasMap
  have hf0 : aeval P.x P.f ∈ Q := by rw [hx.1]; exact Q.zero_mem
  obtain ⟨r, hr, hxr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_root_sub_algebraMap_mem hroot Q P.x _ P.f P.monic_f rfl hf0
  have hg : IsUnit (P.g.eval r) := by
    apply hloc
    intro hgm
    have h1 : algebraMap L C (P.g.eval r) ∈ Q := hmQ hgm
    have h2 : P.x - algebraMap L C r ∣ (P.g.map (algebraMap L C)).eval P.x -
        (P.g.map (algebraMap L C)).eval (algebraMap L C r) := sub_dvd_eval_sub _ _ _
    rw [eval_map_algebraMap, eval_map, eval₂_hom] at h2
    have h3 : aeval P.x P.g ∈ Q := by
      have h4 := Q.mem_of_dvd h2 hxr
      have := Q.add_mem h4 h1
      simpa using this
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 (by
      obtain ⟨u, hu⟩ := hx.2
      have := Q.mul_mem_left (↑u⁻¹ : C) (hu ▸ h3)
      rwa [Units.inv_mul] at this))
  have hmap : P.P.HasMap r := ⟨by simpa [aeval_def] using hr, by simpa [aeval_def] using hg⟩
  exact ⟨(P.P.lift r hmap).comp P.equivRing.toAlgHom⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.HenselianSections
