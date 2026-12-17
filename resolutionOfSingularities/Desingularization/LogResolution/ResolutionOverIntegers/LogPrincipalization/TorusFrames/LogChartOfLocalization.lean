import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LocalizedUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PrincipalPullback
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Mathlib
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AwayPullbackSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace PresentationSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isOpenSubspace_self {X : PointSpace Λ K} (hX : IsNormalVariety X) : IsOpenSubspace X X := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hch, hXe⟩, -⟩ := hX
  rw [hXe] at hR
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hch A hAs, hRA, hXe ▸ Set.subset_biUnion_of_mem hAs⟩

theorem exists_eq_mul_of_mem_spanIn_singleton {R : Subalgebra Λ K} {x y : K} (h : x ∈ spanIn R {y}) : ∃ r ∈ R, x = r * y := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem spanIn_singleton_mul_subset {R : Subalgebra Λ K} {y z : K} (hz : z ∈ R) :
    spanIn R {y * z} ⊆ spanIn R {y} := by
  intro x hx
  obtain ⟨r, hr, rfl⟩ := exists_eq_mul_of_mem_spanIn_singleton hx
  have : r * (y * z) = (⟨r * z, R.mul_mem hr hz⟩ : R) • y := by
    rw [Subalgebra.smul_def]; simp only; ring
  rw [this]
  exact (Submodule.span R {y}).smul_mem _ (Submodule.subset_span rfl)

theorem spanIn_subset_spanIn {R : Subalgebra Λ K} {S T : Set K} (h : S ⊆ spanIn R T) :
    spanIn R S ⊆ spanIn R T := by
  unfold spanIn
  exact Submodule.span_le.2 h

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem seminorm_lt_one_of_mem_spanIn (w : LocalSeminorm Λ K) {R : Subalgebra Λ K} (hc : w.IsCentredAt R) {S : Set K} (hS : S ⊆ R)
    (hlt : ∀ f ∈ S, w.v f < 1) : ∀ x ∈ spanIn R S, w.v x < 1 := by
  intro x hx
  have key : x ∈ R ∧ w.v x < 1 := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨hS hx, hlt x hx⟩
    | zero =>
      refine ⟨R.zero_mem, ?_⟩
      rw [(w.supp 0 (hc.1 R.zero_mem)).2 (fun h => h.2.1 rfl)]
      exact zero_lt_one
    | add x y _ _ hx hy =>
      exact ⟨R.add_mem hx.1 hy.1,
        lt_of_le_of_lt (w.add x (hc.1 hx.1) y (hc.1 hy.1)) (max_lt hx.2 hy.2)⟩
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨R.mul_mem r.2 hx.1, ?_⟩
      rw [w.mul _ (hc.1 r.2) _ (hc.1 hx.1)]
      calc w.v r * w.v x ≤ 1 * w.v x := mul_le_mul_of_nonneg_right (hc.2 r r.2).1 (w.nonneg x)
        _ = w.v x := one_mul _
        _ < 1 := hx.2
  exact key.2

theorem isCentredAt_of_dominates {w : LocalSeminorm Λ K} {R R0 : Subalgebra Λ K} (hc : w.IsCentredAt R) (hd : Dominates R R0) :
    w.IsCentredAt R0 := by
  refine ⟨le_trans hd.1 hc.1, fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := hc.2 f (hd.1 hf)
  refine ⟨h1, h2.trans ⟨fun hn hu => hn ⟨hd.1 hf, hu.2.1, hd.1 hu.2.2⟩, fun hn hu => ?_⟩⟩
  exact (hd.2 ⟨hf, hn⟩).2 hu

theorem lt_one_of_mem_pullback_of_idealNorm_lt_one {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (w : LocalSeminorm Λ K) (hw : idealNorm F.X F.π w < 1) {R' : Subalgebra Λ K}
    (hc : w.IsCentredAt R') : ∀ f ∈ pullback F.X F.π R', w.v f < 1 := by
  have hsub : ∀ R0 ∈ F.X, F.π R0 ⊆ R0 := fun R0 h0 => idealSheaf_subset_of_isOpenSubspace (isOpenSubspace_self F.var) F.idl h0
  apply seminorm_lt_one_of_mem_spanIn w hc
  · rintro f ⟨R0, h0, hd, hf⟩
    exact hd.1 (hsub R0 h0 hf)
  · rintro f ⟨R0, h0, hd, hf⟩
    have hc0 := isCentredAt_of_dominates hc hd
    have hb : BddAbove {t | ∃ R ∈ F.X, w.IsCentredAt R ∧ ∃ f ∈ F.π R, t = w.v f} := by
      refine ⟨1, ?_⟩
      rintro t ⟨R1, h1, hc1, g, hg, rfl⟩
      exact (hc1.2 g (hsub R1 h1 hg)).1
    unfold idealNorm at hw
    exact lt_of_le_of_lt (le_csSup hb ⟨R0, h0, hc0, f, hf, rfl⟩) hw

end

end PresentationSeminorm

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
