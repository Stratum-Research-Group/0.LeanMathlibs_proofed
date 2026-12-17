import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormCenteredWithBoundaryNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc NNReal
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_dominates_of_mem_normalizedBlowup {W : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ normalizedBlowup W J) :
    ∃ R₀ ∈ W, Dominates R R₀ := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R₀, hR₀, hd⟩

theorem toFun_pow_of_mem (w : LocalSeminorm k K) {y : K} (hy : y ∈ w.R) (n : ℕ) : w.v (y ^ n) = w.v y ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hy n) _ hy, ih, pow_succ]

theorem one_not_mem_pullback_of_toFun_le (hP : ValuativePointProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) (π : IdealSheaf k K) {w : LocalSeminorm k K}
    {R R₀ : Subalgebra k K} (hc : w.IsCentredAt R) (hR₀ : R₀ ∈ X) (hc₀ : w.IsCentredAt R₀) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < 1) (hπ : ∀ f ∈ π R₀, f ∈ R ∧ w.v f ≤ t) : (1 : K) ∉ pullback X π R := by
  intro h1
  have key : ∀ f ∈ {f | ∃ R' ∈ X, Dominates R R' ∧ f ∈ π R'}, f ∈ R ∧ w.v f ≤ t := by
    rintro f ⟨R', hR', hd, hf⟩
    have e := hP.cen_uniq hX hR' hR₀ (isCentredAt_of_dominates hc hd) hc₀
    rw [e] at hf
    exact hπ f hf
  have := (toFun_le_of_mem_span hc (fun f hf => (key f hf).1) ht0 (fun f hf => (key f hf).2) 1 h1).2
  rw [w.one] at this
  linarith

theorem idealNorm_pos_of_mem (hP : ValuativePointProperties k) (hI : IdealSheafProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) (hWo : IsOpenSubspace W W)
    {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {w : LocalSeminorm k K} {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ W) (hc : w.IsCentredAt R₀)
    {f : K} (hf : f ∈ J R₀) (hv : 0 < w.v f) : 0 < idealNorm W J w := by
  obtain ⟨hJR, -, T, hT, ⟨g, hgT, -⟩, hJT⟩ := hI.at_pt hWo hJ hR₀
  have hTR : T ⊆ R₀ := fun x hx => hJR (by rw [hJT]; exact Submodule.subset_span hx)
  exact hv.trans_le ((hP.norm hW hR₀ hc hT ⟨g, hgT⟩ hTR hJT).2 f hf)

theorem exists_pow_mem_of_isCosupportedIn (hI : IdealSheafProperties k) {W : PointSpace k K} (hWo : IsOpenSubspace W W) {J π : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    (hcos : IsCosupportedIn W J π) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ W) {g : K} (hg : g ∈ π R₀) :
    ∃ n : ℕ, g ^ n ∈ J R₀ := by
  obtain ⟨-, hsp, -⟩ := hI.at_pt hWo hJ hR₀
  obtain ⟨-, n, hn⟩ := hcos R₀ hR₀ hg
  exact ⟨n, by rw [← hsp]; exact hn⟩

theorem le_of_dominates_of_le (hB : ChartAxioms k) (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X)
    {R₁ R₂ R₀₁ R₀₂ : Subalgebra k K} (hle : R₁ ≤ R₂) (hloc : IsLocalSubalgebra R₂) (h₁ : R₀₁ ∈ X) (h₂ : R₀₂ ∈ X)
    (hd₁ : Dominates R₁ R₀₁) (hd₂ : Dominates R₂ R₀₂) : R₀₁ ≤ R₀₂ := by
  obtain ⟨R, ⟨hR, hdR⟩, -⟩ := hB.centre hloc (hd₁.1.trans hle)
  have hRX := (hV.gen hX h₁).1 hR
  have e := hV.dom_eq hX hRX.1 h₂ hloc hdR hd₂
  rw [← e]
  exact hRX.2

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts
