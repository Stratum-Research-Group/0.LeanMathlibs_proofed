import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.CokernelBoundOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FiniteBoundaryChartCover
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem cokernelBoundOnChart_mono {S : EmbeddedPointData.{u} Λ p e t} {j : ℕ} {H : BundledBoundaryVariety.{u} Λ p t j} {ym : EquivariantMapToProductAffineSpace S H}
    {b : Fin (S.N + 1)} {a a' : ℕ} (haa : a ≤ a') {ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p H.F.π H.F.X}
    (h : CokernelBoundOnChart Λ p s t ym b a ch) : CokernelBoundOnChart Λ p s t ym b a' ch := by
  obtain ⟨Lt, Yt, Tt, h1, h2, h3, h4⟩ := h
  refine ⟨Lt, Yt, Tt, h1, h2, h3, fun v => ?_⟩
  have hmem := Submodule.smul_mem _
    ((Ideal.Quotient.mk (Ideal.span {ch.C.definingEquation p}) ch.C.monomial) ^ (a' - a)) (h4 v)
  rwa [smul_smul, ← pow_add, Nat.sub_add_cancel haa] at hmem

theorem existsUniformCokernelBound_of_existsChartContainingCoordinates (hCh : ExistsChartContainingCoordinates Λ p κ red s t φ) (hLF : LocalFractionOfCoordinateImage Λ p κ red s t φ) :
    ExistsUniformCokernelBound Λ p κ red s t φ := by
  classical
  intro hB S c fd XT j H ym xm C hst b
  by_cases hex : ∃ x₀ ∈ H.F.X, (1 : H.K) ∉ H.F.π x₀ ∧
      ∀ i, ∃ y : ym.η, (y : S.KY) = S.s i / S.s b ∧ ym.ρ y ∈ x₀
  swap
  · exact ⟨0, fun x hx hZx hρ => absurd ⟨x, hx, hZx, hρ⟩ hex⟩
  obtain ⟨x₀, -, -, h0⟩ := hex
  choose yb hyb _ using h0
  have hrel : ∀ x : Subalgebra Λ H.K, (∀ i, ∃ y : ym.η, (y : S.KY) = S.s i / S.s b ∧ ym.ρ y ∈ x) →
      ∀ i, ym.ρ (yb i) ∈ x := by
    intro x hx i
    obtain ⟨y, hy, hyx⟩ := hx i
    have hyeq : y = yb i := Subtype.ext (hy.trans (hyb i).symm)
    rwa [← hyeq]
  let Rel : Subalgebra Λ H.K → Prop :=
    fun x => x ∈ H.F.X ∧ (1 : H.K) ∉ H.F.π x ∧ ∀ i, ym.ρ (yb i) ∈ x
  have hG : ∀ x, Rel x → ∃ ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p H.F.π H.F.X, x ∈ spec ch.A ∧
      ∃ a' : ℕ, CokernelBoundOnChart Λ p s t ym b a' ch := by
    intro x hx
    obtain ⟨ch, hxch, hY, hT⟩ := hCh hB S c fd XT j H ym xm C hst b yb hyb x hx.1 hx.2.1 hx.2.2
    exact ⟨ch, hxch, exists_cokernelBoundOnChart hB ym b yb hyb ch hY hT
      (hLF hB S c fd XT j H ym xm C hst b yb hyb ch hY hT)⟩
  choose Gch hGx Ga hGa using hG
  let U : Subalgebra Λ H.K → Subalgebra Λ H.K := fun x => if hx : Rel x then (Gch x hx).A else ⊤
  haveI := hB.noeth
  obtain ⟨sQ, hs, hcov⟩ := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.boundaryPointsFiniteChartCover Λ inferInstance H.K j H.F (S.N + 1)
    (fun i => ym.ρ (yb i)) U (by
      intro x hx hZx hρ
      have hR : Rel x := ⟨hx, hZx, hρ⟩
      simp only [U, dif_pos hR]
      exact ⟨(Gch x hR).chart, (Gch x hR).sub, hGx x hR⟩)
  let f : Subalgebra Λ H.K → ℕ := fun y => if hy : Rel y then Ga y hy else 0
  refine ⟨sQ.sup f, fun x hx hZx hρ => ?_⟩
  obtain ⟨y, hys, hxy⟩ := hcov x hx hZx (hrel x hρ)
  have hy : Rel y := hs y hys
  have hUy : U y = (Gch y hy).A := by simp only [U, dif_pos hy]
  rw [hUy] at hxy
  have hle : Ga y hy ≤ sQ.sup f := by
    have hsup := Finset.le_sup (f := f) hys
    simp only [f, dif_pos hy] at hsup
    exact hsup
  exact ⟨Gch y hy, hxy, cokernelBoundOnChart_mono hle (hGa y hy)⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound
