import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SpanSubring
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.EtaleGenerator
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}

lemma mem_set_iff (T : ReductionSetting p η n n' j) {M m : ℕ} (x : Fin M → P) (y : Fin m → K)
    (yt : Fin m → MvPolynomial (Fin M) T.K')
    (hyt : ∀ l, MvPolynomial.eval₂ T.K'.subtype x (yt l) = η (y l)) (G : Set K)
    (hG : ∀ g ∈ G, η g ∈ Submodule.span T.K' (Set.range x))
    (hpres : ∀ g ∈ Algebra.adjoin T.B₀ G, ∃ (s : ℕ) (c : Fin s → T.B₀) (J : Fin s → Fin m → Fin p)
      (r : Fin s → K), (∀ i, r i ∈ Algebra.adjoin T.B₀ G) ∧ g = ∑ i, c i • (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial y (J i) * r i ^ p))
    (g : K) (hg : g ∈ Algebra.adjoin T.B₀ G) :
    η g ∈ termSet p T.K'.subtype x T.u yt := by
  obtain ⟨s, c, J, r, hr, rfl⟩ := hpres g hg
  rw [map_sum]
  apply seriesMap_sum
  intro i _
  obtain ⟨Q, hQ⟩ := adjoin_polynomial T x G hG (r i) (hr i)
  have hc : η (algebraMap T.B₀ K (c i)) ∈ T.K' := T.B₀_le _ (by simp)
  rw [Algebra.smul_def, map_mul, map_mul, map_pow, ← hQ]
  apply seriesMap_mul
  · have h1 := seriesMap_C (ι := T.K'.subtype) (x := x) (u := T.u) (yt := yt) (p := p) T.opb.1
      ⟨_, hc⟩
    simpa using h1
  · have h2 := seriesMap_single (ι := T.K'.subtype) (x := x) (u := T.u) (yt := yt) (p := p)
      (fun _ => 0) (fun l => (J i l : ℕ)) Q
    convert h2 using 2
    simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial, map_prod, hyt]

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals
