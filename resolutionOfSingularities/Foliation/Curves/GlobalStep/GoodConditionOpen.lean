import Foliation.Curves.GlobalStep.RegularParametersOpen

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels Compat.Patching

universe u

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

def IsGoodLogRegularPoint (θ : Derivation k L L) {r : ℕ} (n : Fin r → L) (R : Subalgebra k L) : Prop :=
  IsRegularLocalRing R ∧ NonunitsIndependentModSq R n ∧ (∀ s ∈ R, θ s ∈ R) ∧ (∀ i, ∃ c ∈ R, θ (n i) = n i * c) ∧ IsLogCanonicalAt k R θ

variable [CharZero k] [Desingularization.PerfectBaseField k]

theorem holdsNear_isGoodLogRegularPoint {B R0 : Subalgebra k L} (hB : IsAffineChart B) (hR0 : R0 ∈ spec B) (θ : Derivation k L L) {r : ℕ}
    (n : Fin r → L) (hnB : ∀ i, n i ∈ B) (hn0 : ∀ i, n i ≠ 0) (hg : IsGoodLogRegularPoint θ n R0) :
    HoldsNear B R0 (IsGoodLogRegularPoint θ n) := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨hreg, hv2, hθ, hlog, hgood⟩ := hg
  have h1 : HoldsNear B R0 (fun R => IsRegularLocalRing R) := holdsNear_isRegularLocalRing hB hR0 hreg
  have h2 : HoldsNear B R0 (fun R => ∀ s ∈ R, θ s ∈ R) := holdsNear_derivation_stable hB hR0 θ hθ
  have h3 : HoldsNear B R0 (fun R => Set.range (fun i => θ (n i) / n i) ⊆ R) :=
    holdsNear_finite_subset hB hR0 (Set.finite_range _) (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨c, hc, he⟩ := hlog i
      show θ (n i) / n i ∈ R0
      rw [he, mul_div_cancel_left₀ _ (hn0 i)]; exact hc)
  have h123 := holdsNear_and hB (holdsNear_and hB h1 h2) h3
  obtain ⟨e2, he2, he2U, hP2⟩ := h2
  obtain ⟨hC', hspec'⟩ := hb.away_chart hB he2 he2U.2.1
  have hR0C' : R0 ∈ spec (away B e2) := by rw [hspec']; exact ⟨hR0, he2U⟩
  haveI := hreg
  obtain ⟨s3, hs3, hs3U, hC, N, x, bx, hbx⟩ := exists_away_etale_coordinates_of_isRegularLocalRing (away B e2) R0 hC' hR0C'
  have hspecC := (hb.away_chart hC' hs3 hs3U.2.1).2
  have hR0C : R0 ∈ spec (away (away B e2) s3) := by rw [hspecC]; exact ⟨hR0C', hs3U⟩
  have hθC : ∀ a ∈ away (away B e2) s3, θ a ∈ away (away B e2) s3 := by
    intro a ha
    rw [hb.mem_local]
    intro R hR
    have hR' : R ∈ spec (away B e2) := by rw [hspecC] at hR; exact hR.1
    exact hP2 R hR' a (Localizations.le_of_mem_spec hR ha)
  have hBC : ∀ z ∈ B, z ∈ away (away B e2) s3 := fun z hz =>
    subalgebra_le_away _ _ (subalgebra_le_away _ _ hz)
  have h4 := holdsNear_isLogCanonicalAt hC hR0C x bx hbx θ hθC hgood
  have h5 := holdsNear_nonunitsIndependentModSq hC hR0C x bx hbx (fun i => (⟨n i, hBC _ (hnB i)⟩ : away (away B e2) s3)) hv2
  have h45 := holdsNear_of_chart_through hB hC hR0 hR0C (holdsNear_and hC h4 h5)
  refine holdsNear_mono ?_ (holdsNear_and hB h123 h45)
  rintro R ⟨⟨⟨hr, hd⟩, hm⟩, hgd, hv⟩
  exact ⟨hr, hv, hd, fun i => ⟨θ (n i) / n i, hm ⟨i, rfl⟩, by field_simp [hn0 i]⟩, hgd⟩

end

end Foliation.Curves.GlobalStep
