import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapUniqueness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace TaylorMaps
section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r c d : ℕ}
  {e : Fin r → Kˣ} {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K} {W : Fin d → K}

theorem exists_ringHom_lift_of_map_coeff {P : Type*} [CommRing P] {σ : Type} (A : Subalgebra vk.integer K) (φ : P →+* MvPowerSeries σ K)
    (h : ∀ p, ∃ F : MvPowerSeries σ A, MvPowerSeries.map (A.val : A →+* K) F = φ p) :
    ∃ φA : P →+* MvPowerSeries σ A, ∀ p, MvPowerSeries.map (A.val : A →+* K) (φA p) = φ p := by
  have hinj : Function.Injective (MvPowerSeries.map (σ := σ) (A.val : A →+* K)) := fun F G hFG => by
    ext n
    have h1 := congrArg (coeff n) hFG
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at h1
    exact h1
  choose g hg using h
  exact ⟨{ toFun := g
           map_one' := hinj (by rw [hg, map_one, map_one])
           map_mul' := fun a b => hinj (by rw [hg, map_mul, map_mul, hg, hg])
           map_zero' := hinj (by rw [hg, map_zero, map_zero])
           map_add' := fun a b => hinj (by rw [hg, RingHom.map_add, RingHom.map_add, hg, hg]) }, hg⟩

theorem exists_map_eq_taylorMapIntegralCoeff_of_generator (hQ : IsPolytopeMonoid vk Q) (hLI : LogMonomialsLinearIndependent (k := k) e Q y W) (A : Subalgebra vk.integer K) (hPA : monoidTermAlgebra (vk := vk) e Q y W ≤ A)
    (T : K) (hT : T ∈ A) (x : K) (hx : x ∈ ({f | ∃ q ∈ Q, f = monomialTerm e q} ∪ Set.range y ∪ Set.range W : Set K)) (h : x ∈ monoidTermAlgebra (vk := vk) e Q y W) :
    ∃ F : MvPowerSeries (TaylorVariables r c d) A, MvPowerSeries.map (A.val : A →+* K) F = taylorMapIntegralCoeff hQ hLI T ⟨x, h⟩ := by
  have hv : ∀ (j : Fin c ⊕ Fin d) (h : Sum.elim y W j ∈ monoidTermAlgebra (vk := vk) e Q y W),
      ∃ F : MvPowerSeries (TaylorVariables r c d) A, MvPowerSeries.map (A.val : A →+* K) F = taylorMapIntegralCoeff hQ hLI T ⟨Sum.elim y W j, h⟩ := fun j h => by
    refine ⟨C ⟨Sum.elim y W j, hPA h⟩ + C ⟨T, hT⟩ * X (Sum.inr j), ?_⟩
    rw [taylorMapIntegralCoeff_variable hQ hLI T j h, RingHom.map_add, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_C, MvPowerSeries.map_X]
    rfl
  rcases hx with (⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · refine ⟨C ⟨monomialTerm e q, hPA h⟩ * Units.val (prodZPowHom (oneAddUnit (c := c) (d := d) (⟨T, hT⟩ : A)) q.2).toMul, ?_⟩
    rw [taylorMapIntegralCoeff_monomialTerm hQ hLI T q hq h, map_mul, MvPowerSeries.map_C, map_prodZPowHom_oneAddUnit]
    rfl
  · exact hv (Sum.inl i) h
  · exact hv (Sum.inr i) h

theorem exists_map_eq_taylorMapIntegralCoeff (hQ : IsPolytopeMonoid vk Q) (hLI : LogMonomialsLinearIndependent (k := k) e Q y W) (A : Subalgebra vk.integer K) (hPA : monoidTermAlgebra (vk := vk) e Q y W ≤ A)
    (T : K) (hT : T ∈ A) (p : monoidTermAlgebra (vk := vk) e Q y W) : ∃ F : MvPowerSeries (TaylorVariables r c d) A, MvPowerSeries.map (A.val : A →+* K) F = taylorMapIntegralCoeff hQ hLI T p := by
  let S : Subalgebra vk.integer (MvPowerSeries (TaylorVariables r c d) K) :=
    { (MvPowerSeries.map (σ := TaylorVariables r c d) (A.val : A →+* K)).rangeS with
      algebraMap_mem' := fun a => RingHom.mem_rangeS.2 ⟨C (algebraMap vk.integer A a), by
        rw [MvPowerSeries.map_C, IsScalarTower.algebraMap_apply vk.integer k (MvPowerSeries (TaylorVariables r c d) K) a,
          MvPowerSeries.algebraMap_apply]
        rfl⟩ }
  have hle : monoidTermAlgebra (vk := vk) e Q y W ≤ (S.comap (taylorMapIntegralCoeff hQ hLI T)).map (monoidTermAlgebra (vk := vk) e Q y W).val := by
    refine Algebra.adjoin_le ?_
    intro x hx
    have h : x ∈ monoidTermAlgebra (vk := vk) e Q y W := Algebra.subset_adjoin hx
    exact Subalgebra.mem_map.2 ⟨⟨x, h⟩, (Subalgebra.mem_comap _ _ _).2 (RingHom.mem_rangeS.2 (exists_map_eq_taylorMapIntegralCoeff_of_generator hQ hLI A hPA T hT x hx h)), rfl⟩
  obtain ⟨p', hp', hpp⟩ := Subalgebra.mem_map.1 (hle p.2)
  have hp : p' = p := Subtype.ext hpp
  rw [← hp]
  exact RingHom.mem_rangeS.1 hp'

theorem hasCoeffsIn_of_eq_taylorMapIntegralCoeff [Algebra.FormallyEtale (monoidTermAlgebra (vk := vk) e Q y W) K] (hQ : IsPolytopeMonoid vk Q) (hLI : LogMonomialsLinearIndependent (k := k) e Q y W)
    (A : Subalgebra vk.integer K) (hPA : monoidTermAlgebra (vk := vk) e Q y W ≤ A) (hEt : IsEtaleInclusion (monoidTermAlgebra (vk := vk) e Q y W) A hPA)
    (T : K) (hT : T ∈ A) (τ : K →ₐ[k] MvPowerSeries (TaylorVariables r c d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hτ : ∀ p : monoidTermAlgebra (vk := vk) e Q y W, τ p = taylorMapIntegralCoeff hQ hLI T p) : ∀ f ∈ A, HasCoeffsIn A (τ f) := by
  let _ : Algebra (monoidTermAlgebra (vk := vk) e Q y W) A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  have _ : Algebra.Etale (monoidTermAlgebra (vk := vk) e Q y W) A := hEt
  obtain ⟨φA, hmap⟩ := exists_ringHom_lift_of_map_coeff A (taylorMapIntegralCoeff hQ hLI T).toRingHom (fun p => exists_map_eq_taylorMapIntegralCoeff hQ hLI A hPA T hT p)
  have hmap : ∀ p, MvPowerSeries.map (A.val : A →+* K) (φA p) = taylorMapIntegralCoeff hQ hLI T p := hmap
  have hc : ∀ p, constantCoeff (φA p) = algebraMap (monoidTermAlgebra (vk := vk) e Q y W) A p := by
    intro p
    apply Subtype.ext
    show ((constantCoeff (φA p) : A) : K) = (p : K)
    rw [← constantCoeff_taylorMapIntegralCoeff hQ hLI T p, ← hmap p, MvPowerSeries.constantCoeff_map]
    rfl
  obtain ⟨ψA, hψA, h0A⟩ := exists_ringHom_lift_of_formallyEtale (P := monoidTermAlgebra (vk := vk) e Q y W) (S := A) φA (RingHom.id A) hc
  have huniq : (MvPowerSeries.map (A.val : A →+* K)).comp ψA = (τ : K →+* MvPowerSeries (TaylorVariables r c d) K).comp
      (A.val : A →+* K) :=
    ringHom_ext_of_formallyUnramified (P := monoidTermAlgebra (vk := vk) e Q y W) (S := A) _ _ (RingHom.ext fun p => by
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

theorem logChartTaylorExistsUnique_of_specLocalizationProperties (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) : LogChartTaylorExistsUnique vk := by
  intro K _ _ π A r c d e Q y W a₀ hL
  obtain ⟨hCh, hQ, ⟨hPA, hEt⟩, hLI, -⟩ := hL
  let _ : Algebra (monoidTermAlgebra (vk := vk) e Q y W) A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  have _ : Algebra.Etale (monoidTermAlgebra (vk := vk) e Q y W) A := hEt
  have _ : IsFractionRing A K := TaylorMaps.isFractionRing_of_forall_eq_div A hCh.2.1
  have _ : Algebra.FormallyEtale A K := Algebra.FormallyEtale.of_isLocalization (M := nonZeroDivisors A)
  have _ : IsScalarTower (monoidTermAlgebra (vk := vk) e Q y W) A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : Algebra.FormallyEtale (monoidTermAlgebra (vk := vk) e Q y W) K := Algebra.FormallyEtale.comp _ A K
  refine ⟨fun T => ?_, fun τ τ' h0 h0' he hy hW => TaylorMaps.algHom_ext_of_formallyEtale (vk := vk) (e := e) (Q := Q) (y := y) (W := W) τ τ' h0 h0' he hy hW⟩
  obtain ⟨τ, h0, hτ⟩ := TaylorMaps.exists_extension_taylorMapIntegralCoeff hQ hLI T
  exact ⟨τ, TaylorMaps.isTaylorMap_of_eq_taylorMapIntegralCoeff hQ hLI T τ h0 hτ,
    fun hT f hf => TaylorMaps.hasCoeffsIn_of_eq_taylorMapIntegralCoeff hQ hLI A hPA hEt T hT τ h0 hτ f hf⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
