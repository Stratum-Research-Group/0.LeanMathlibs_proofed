import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorMapExtension
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace TaylorMaps
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}
  {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}

noncomputable def monomialsInChart (A : Subalgebra k K) (hPA : monomialSubalgebra (k := k) e Q y W ≤ A) : Multiplicative ↥Q →* A where
  toFun q := ⟨laurentMonomial e (q.toAdd : Fin r → ℤ), hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, q.toAdd.2, rfl⟩)))⟩
  map_one' := Subtype.ext (by simp [laurentMonomial_zero])
  map_mul' a b := Subtype.ext (by simp [laurentMonomial_add])

def variablesInChart (A : Subalgebra k K) (hPA : monomialSubalgebra (k := k) e Q y W ≤ A) : Fin c ⊕ Fin d → A := fun j =>
  ⟨Sum.elim y W j, hPA (Algebra.subset_adjoin (by
    rcases j with j | j
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
    · exact Or.inr ⟨j, rfl⟩))⟩

theorem hasCoeffsIn_of_isEtaleInclusion [Algebra.FormallyEtale (monomialSubalgebra (k := k) e Q y W) K] (hLI : MonomialsLinearIndependent (k := k) e Q y W)
    (A : Subalgebra k K) (hPA : monomialSubalgebra (k := k) e Q y W ≤ A) (hEt : IsEtaleInclusion (monomialSubalgebra (k := k) e Q y W) A hPA)
    (T : K) (hT : T ∈ A) (τ : K →ₐ[k] MvPowerSeries (TaylorVars r c d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hτ : ∀ p : monomialSubalgebra (k := k) e Q y W, τ p = taylorMap hLI T p) : ∀ f ∈ A, HasCoeffsIn A (τ f) := by
  let _ : Algebra (monomialSubalgebra (k := k) e Q y W) A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  have _ : Algebra.Etale (monomialSubalgebra (k := k) e Q y W) A := hEt
  let φA : monomialSubalgebra (k := k) e Q y W →ₐ[k] MvPowerSeries (TaylorVars r c d) A :=
    (taylorMonomialAlgebra k (⟨T, hT⟩ : A) (monomialsInChart A hPA) (variablesInChart A hPA)).comp (monomialAlgebraEquiv hLI).symm.toAlgHom
  have hmap : ∀ p, MvPowerSeries.map (A.val : A →+* K) (φA p) = taylorMap hLI T p := fun p =>
    congrArg (fun F => F ((monomialAlgebraEquiv hLI).symm p))
      (mapAlgHom_comp_taylorMonomialAlgebra k A.val (⟨T, hT⟩ : A) (monomialsInChart A hPA) (variablesInChart A hPA) (laurentMonomialHom e Q) (Sum.elim y W) (fun q => rfl)
        (fun j => rfl))
  have hc : ∀ p, constantCoeff (φA.toRingHom p) = algebraMap (monomialSubalgebra (k := k) e Q y W) A p := by
    intro p
    apply Subtype.ext
    show ((constantCoeff (φA p) : A) : K) = (p : K)
    rw [← constantCoeff_taylorMap hLI T p, ← hmap p, MvPowerSeries.constantCoeff_map]
    rfl
  obtain ⟨ψA, hψA, h0A⟩ := exists_powerSeries_lift_of_formallyEtale (P := monomialSubalgebra (k := k) e Q y W) (S := A) φA.toRingHom (RingHom.id A) hc
  have huniq : (MvPowerSeries.map (A.val : A →+* K)).comp ψA = (τ : K →+* MvPowerSeries (TaylorVars r c d) K).comp
      (A.val : A →+* K) :=
    powerSeries_ringHom_ext_of_formallyUnramified (P := monomialSubalgebra (k := k) e Q y W) (S := A) _ _ (RingHom.ext fun p => by
      have h1 := RingHom.congr_fun hψA p
      rw [RingHom.comp_apply] at h1
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, h1]
      exact (hmap p).trans (hτ p).symm) (fun s => by
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPowerSeries.constantCoeff_map, h0A]
      exact (h0 _).symm)
  intro f hf dd
  have h1 := RingHom.congr_fun huniq ⟨f, hf⟩
  simp only [RingHom.comp_apply] at h1
  have h2 : coeff dd (τ f) = ((coeff dd (ψA ⟨f, hf⟩) : A) : K) := by
    have h3 := congrArg (coeff dd) h1.symm
    rw [MvPowerSeries.coeff_map] at h3
    exact h3
  rw [h2]
  exact (coeff dd (ψA ⟨f, hf⟩)).2

end
end TaylorMaps

theorem logChartTaylorExistsUnique_of_subalgebraSpectrumProperties (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) : LogChartTaylorExistsUnique k := by
  intro K _ _ π A r c d e Q y W a₀ hL
  obtain ⟨hCh, -, -, hcl, ⟨hPA, hEt⟩, hLI, -⟩ := hL
  let _ : Algebra (monomialSubalgebra (k := k) e Q y W) A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  have _ : Algebra.Etale (monomialSubalgebra (k := k) e Q y W) A := hEt
  have _ : IsFractionRing A K := TaylorMaps.isFractionRing_of_forall_eq_div A hCh.2.1
  have _ : Algebra.FormallyEtale A K := Algebra.FormallyEtale.of_isLocalization (M := nonZeroDivisors A)
  have _ : IsScalarTower (monomialSubalgebra (k := k) e Q y W) A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : Algebra.FormallyEtale (monomialSubalgebra (k := k) e Q y W) K := Algebra.FormallyEtale.comp _ A K
  refine ⟨fun T => ?_, fun τ τ' h0 h0' he hy hW => TaylorMaps.powerSeries_algHom_ext_of_formallyEtale (e := e) (Q := Q) (y := y) (W := W) τ τ' h0 h0' he hy hW⟩
  obtain ⟨τ, h0, hτ⟩ := TaylorMaps.exists_algHom_extend_taylorMap hLI T
  exact ⟨τ, TaylorMaps.isTaylorMap_of_extend_taylorMap hLI hcl T τ h0 hτ,
    fun hT f hf => TaylorMaps.hasCoeffsIn_of_isEtaleInclusion hLI A hPA hEt T hT τ h0 hτ f hf⟩

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
