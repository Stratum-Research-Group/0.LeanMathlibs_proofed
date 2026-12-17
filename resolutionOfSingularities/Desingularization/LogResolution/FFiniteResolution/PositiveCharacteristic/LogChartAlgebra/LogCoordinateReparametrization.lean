import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TruncatedSubstitution
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) : spanIn R T ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT hy
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx =>
    have : a • x = (a : K) * x := by simp [Algebra.smul_def]
    rw [this]; exact R.mul_mem a.2 hx

theorem coefIn_subst (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) {R : Subalgebra k K} {σ σ' : Type} [Finite σ]
    (c : σ → MvPowerSeries σ' K) (hc : ∀ i, HasCoeffsIn (R : Set K) (c i) ∧ constantCoeff (c i) = 0)
    (F : MvPowerSeries σ K) (hF : HasCoeffsIn (R : Set K) F) : HasCoeffsIn (R : Set K) (subst c F) := by
  have h1 : HasCoeffsIn (spanIn R (R : Set K)) F := fun d => Submodule.subset_span (hF d)
  have := hSA.coefIn_subst (R := R) (S := (R : Set K)) (c := c) (F := F) hc h1
  exact fun d => spanIn_subset (le_refl _) (this d)

theorem coefIn_of_isLogTaylorTranslation (hTP : TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R) (C : LogCoordinates R (π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTaylorTranslation C 1 τ) : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  obtain ⟨hex, huniq⟩ := hTP K π R hpt C
  obtain ⟨τ1, h01, hT1, hk1⟩ := hex 1
  have : τ = τ1 := huniq τ τ1 h0 h01 (fun i => (hT.1 i).trans (hT1.1 i).symm)
    (fun i => (hT.2.1 i).trans (hT1.2.1 i).symm) (fun i => (hT.2.2 i).trans (hT1.2.2 i).symm)
  subst this
  exact hk1 R.one_mem

theorem exists_logCoordinates_isReparametrization_of_mem_spec (hCG : LogChartPointHasLogCoord k) (hTP : TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ}
    {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hLC : IsLogChart π A e Q y W a₀) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K)
    (hτ : IsTaylorMap (k := k) e y W 1 τ) (R : Subalgebra k K) (hR : R ∈ spec A) :
    ∃ (CR : LogCoordinates R (π R)) (τR : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin CR.r ⊕ Fin CR.c ⊕ Fin CR.d) K),
      (∀ f, constantCoeff (τR f) = f) ∧ IsLogTaylorTranslation CR 1 τR ∧ (∀ f ∈ R, HasCoeffsIn (R : Set K) (τR f)) ∧
      ∃ cc : (Fin CR.r ⊕ Fin CR.c ⊕ Fin CR.d) → MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K,
        IsReparametrization R cc ∧ ∀ f, τ f = subst cc (τR f) := by
  obtain ⟨CR, φ, -, -, -, -, hrel⟩ := hCG K π A r c d e Q y W a₀ hLC R hR
  have hpt : IsPoint R := ⟨A, hLC.1, hR⟩
  obtain ⟨τR, h0R, hTR, hkR⟩ := (hTP K π R hpt CR).1 1
  obtain ⟨cc, hcc, hrel'⟩ := hrel τ τR hτ ⟨h0R, hTR⟩
  exact ⟨CR, τR, h0R, hTR, hkR R.one_mem, cc, hcc, hrel'⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder
