import Desingularization.SemistableReduction.SeriesFamilies.PrincipalCoverSpan
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

section
variable {L : Type u} [Field L] [Algebra k L] {σ : Type} {S : Subalgebra k L}

theorem hasCoeffsIn_mul {F G : MvPowerSeries σ L} (hF : HasCoeffsIn (S : Set L) F) (hG : HasCoeffsIn (S : Set L) G) :
    HasCoeffsIn (S : Set L) (F * G) := fun d => by
  classical
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ (fun x _ => S.mul_mem (hF _) (hG _))

theorem hasCoeffsIn_C {x : L} (hx : x ∈ S) : HasCoeffsIn (S : Set L) (C x : MvPowerSeries σ L) := fun d => by
  classical
  rw [coeff_C]
  split_ifs
  exacts [hx, S.zero_mem]

theorem hasCoeffsIn_one : HasCoeffsIn (S : Set L) (1 : MvPowerSeries σ L) := by
  rw [← map_one (C (σ := σ) (R := L))]
  exact hasCoeffsIn_C S.one_mem

theorem hasCoeffsIn_pow {F : MvPowerSeries σ L} (hF : HasCoeffsIn (S : Set L) F) (n : ℕ) :
    HasCoeffsIn (S : Set L) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF

end

theorem mapsToUnitMultiple_of_isPrincipal_on_chart (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hKp : CoeffPreservationProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {π : Desingularization.LogRegularModels.IdealSheaf k K}
    {p : LocalPresentation k K} {A₁ : Subalgebra k K} (hA₁ : Desingularization.LogRegularModels.IsAffineChart A₁) (hA₁X : Desingularization.LogRegularModels.spec A₁ ⊆ X) {g : K} (hg : g ∈ A₁)
    (hg0 : g ≠ 0) (hπ : ∀ R ∈ Desingularization.LogRegularModels.spec A₁, π R = Desingularization.LogRegularModels.spanIn R {g})
    (hst : ∀ R ∈ Desingularization.LogRegularModels.spec A₁, ∀ f ∈ Desingularization.LogRegularModels.pullback X π R, HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R (Desingularization.LogRegularModels.pullback X π R)) (p.τ f)) : MapsToUnitMultiple A₁ p.τ g := by
  refine ⟨C g⁻¹ * p.τ g, fun d => ?_, ?_, ?_⟩
  · refine hB.mem_local.mpr ?_
    intro R hR
    have hpt : IsPoint R := ⟨A₁, hA₁, hR⟩
    obtain ⟨hRl, hRn, -⟩ := hB.pt hpt
    have hAR : A₁ ≤ R := (hB.spec_iff.mp hR).2.1
    have hpull : Desingularization.LogRegularModels.pullback X π R = Desingularization.LogRegularModels.spanIn R {g} := by
      rw [pull_eq_spanIn hV hX (hA₁X hR) hRl, hπ R hR, spanIn_spanIn]
    have h1 := hst R hR g (by rw [hpull]; exact subset_spanIn R _ rfl)
    rw [hpull] at h1
    obtain ⟨u, hu, -, hτ⟩ := hKp.princ p.τ p.id0 hRn (hAR hg) hg0 h1
    have : C g⁻¹ * p.τ g = u := by
      rw [hτ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hg0, map_one, one_mul]
    rw [this]
    exact hu d
  · rw [map_mul, constantCoeff_C, p.id0, inv_mul_cancel₀ hg0]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hg0, map_one, one_mul]

theorem induces_liftPresentation (hDeformationExtension : DeformationExtensionProperties k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    (p : LocalPresentation k K) {A₀ : Subalgebra k K} (hK : PreservesCoeffs p.τ (A₀ : Set K)) (hT : p.T ∈ A₀) :
    Induces A₀ (i.comp A₀.val) p (liftPresentation hDeformationExtension i v N hQ p) := by
  refine ⟨rfl, fun a => rfl, ⟨hT, rfl⟩, fun f d => ⟨?_, ?_⟩⟩
  · exact hK f f.2 _
  · show coeff d ((liftPresentation hDeformationExtension i v N hQ p).τ (i f)) = i (coeff _ (p.τ f))
    rw [liftPresentation_expand_map]
    change i (coeff (d : Fin p.N →₀ ℕ) (p.τ f)) =
      i (coeff (Finsupp.equivMapDomain (finCongr (rfl : p.N = p.N)) (d : Fin p.N →₀ ℕ)) (p.τ f))
    rw [finCongr_refl]
    exact congrArg (fun e : Fin p.N →₀ ℕ => i (coeff e (p.τ f))) (Finsupp.equivMapDomain_refl _).symm

theorem adjoinVarsAndPowDivVars_le_cubeChartOfGenerator (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) :
    adjoinVarsAndPowDivVars i A g v N ≤ cubeChartOfGenerator i A g v N := le_normalize _

theorem map_mem_cubeChartOfGenerator (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) {a : K}
    (ha : a ∈ A) : i a ∈ cubeChartOfGenerator i A g v N :=
  adjoinVarsAndPowDivVars_le_cubeChartOfGenerator i A g v N (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩)))

end Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts
