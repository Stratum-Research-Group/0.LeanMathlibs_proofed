import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UnitsInAway
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem one_mem_radicalIn {R : Subalgebra k K} {T : Set K} (h : (1 : K) ∈ T) : (1 : K) ∈ radicalIn R T :=
  ⟨R.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h⟩

theorem coherentIdeal_eq_of_one_mem (hB : ChartAxioms k) {W : PointSpace k K} {J : IdealSheaf k K} (hW : IsNormalVariety W) (hJ : IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) (h1 : (1 : K) ∈ J R) : J R = (R : Set K) := by
  obtain ⟨⟨s, -, -, hch, hWs⟩, -⟩ := hW
  have hR' := hR
  rw [hWs] at hR'
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 hR'
  have hAW : spec A ⊆ W := by rw [hWs]; exact Set.subset_biUnion_of_mem hAs
  obtain ⟨S, -, hSA, -, hsp⟩ := hJ A (hch A hAs) hAW
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  rw [hsp R hRA] at h1 ⊢
  ext x
  constructor
  · intro hx
    unfold spanIn at hx
    rw [SetLike.mem_coe] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hAR (hSA hy)
    | zero => exact R.zero_mem
    | add a b _ _ ha hb => exact R.add_mem ha hb
    | smul a y _ hy => exact R.mul_mem a.2 hy
  · intro hx
    unfold spanIn at h1 ⊢
    rw [SetLike.mem_coe] at h1 ⊢
    have e : x = (⟨x, hx⟩ : R) • (1 : K) := by
      show x = x * 1; rw [mul_one]
    rw [e]; exact Submodule.smul_mem _ _ h1

theorem isLogRegular_of_one_mem_pullback (hB : ChartAxioms k) (hMo : ModelProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W : PointSpace k K} (hW : F.IsBlowupModel W)
    {R : Subalgebra k K} (hR : R ∈ W) (h1 : (1 : K) ∈ pullback F.X F.π R) : IsLogRegular (pullback F.X F.π) R := by
  obtain ⟨hWv, -, -, hQ, -, hiff⟩ := hMo.var hW
  obtain ⟨hRX, h1X⟩ := (hiff R).1 ⟨hR, h1⟩
  have hG := F.reg R hRX h1X
  have e1 : F.π R = (R : Set K) := coherentIdeal_eq_of_one_mem hB F.var F.idl hRX h1X
  have e2 : pullback F.X F.π R = (R : Set K) := coherentIdeal_eq_of_one_mem hB hWv hQ.1 hR h1
  unfold IsLogRegular at hG ⊢
  rw [e2]; rw [e1] at hG; exact hG

theorem isSncAt_of_one_mem_pullback (hB : ChartAxioms k) (hMo : ModelProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W : PointSpace k K} (hW : F.IsBlowupModel W)
    {R : Subalgebra k K} (hR : R ∈ W) (h1 : (1 : K) ∈ pullback F.X F.π R) : IsSncAt (pullback F.X F.π) R :=
  isSncAt_of_isLogRegular_of_one_mem_radicalIn (isLogRegular_of_one_mem_pullback hB hMo hW hR h1) (one_mem_radicalIn h1)

theorem exists_chart_isGeneratedOn (hMo : ModelProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W : PointSpace k K} (hW : F.IsBlowupModel W)
    {R : Subalgebra k K} (hR : R ∈ W) : ∃ A S, IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W ∧ S.Finite ∧
      IsGeneratedOn A (pullback F.X F.π) S := by
  obtain ⟨-, hInv, -, hQ, -, -⟩ := hMo.var hW
  obtain ⟨A, hA, -, hRA, hAW⟩ := hInv R hR
  obtain ⟨S, hSf, hSA, -, hsp⟩ := hQ.1 A hA hAW
  exact ⟨A, S, hA, hRA, hAW, hSf, hSA, hsp⟩

theorem isGeneratedOn_away (hB : ChartAxioms k) {A : Subalgebra k K} {π : IdealSheaf k K} {S : Set K} {s : K} (hA : IsNormalAffineChart A)
    (hs : s ∈ A) (hs0 : s ≠ 0) (hg : IsGeneratedOn A π S) : IsGeneratedOn (away A s) π S := by
  refine ⟨fun x hx => le_away A s (hg.1 hx), fun R' hR' => ?_⟩
  rw [(hB.away_chart hA hs hs0).2] at hR'
  exact hg.2 R' hR'.1

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus
