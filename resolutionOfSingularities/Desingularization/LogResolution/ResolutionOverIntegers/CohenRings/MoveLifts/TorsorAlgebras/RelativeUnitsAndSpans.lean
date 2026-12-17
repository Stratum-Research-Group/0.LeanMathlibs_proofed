import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TubePointsSpectrum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TorusEigenvectors
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
universe u
open MvPowerSeries
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)
namespace TiltDictionary
theorem hasCoeffsIn_expansion_of_isGradedSubalgebra {kb : Type u} [Field kb] (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (D : MixedChartData A.F) (i : D.ι)
    (hInv : A.F.G.IsGradedSubalgebra (D.A i)) : ∀ f ∈ D.A i, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (D.A i : Set A.K) (D.tor.τ f) := by
  intro f hf
  have hf' : f ∈ ⨆ l, A.F.G.pc l ⊓ Subalgebra.toSubmodule (D.A i) := hInv hf
  refine Submodule.iSup_induction (motive := fun x => Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (D.A i : Set A.K) (D.tor.τ x)) _ hf' ?_ ?_ ?_
  · intro l x hx
    obtain ⟨c, hc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussNorm.isTorusEigenvector_of_mem_component A.F.G D.tor D.isTor hx.1
    intro d
    rw [hc, coeff_C_mul, coeff_map]
    exact mul_mem hx.2 (intCast_mem _ _)
  · intro d
    rw [map_zero, map_zero]
    exact zero_mem _
  · intro x y hx hy d
    rw [map_add, map_add]
    exact add_mem (hx d) (hy d)

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
theorem one_mem_span_of_mem_span_of_isUnitIn {R : Subalgebra Λ K} {S : Set K} {t : K}
    (ht : t ∈ Submodule.span R S) (hu : IsUnitIn R t) : (1 : K) ∈ Submodule.span R S := by
  obtain ⟨-, h0, hinv⟩ := hu
  have h := Submodule.smul_mem (Submodule.span R S) (⟨t⁻¹, hinv⟩ : R) ht
  rw [Subalgebra.smul_def, smul_eq_mul] at h
  rwa [show ((⟨t⁻¹, hinv⟩ : R) : K) * t = 1 from inv_mul_cancel₀ h0] at h

theorem isUnitIn_of_isUnit {R : Subalgebra Λ K} {x : R} (h : IsUnit x) : IsUnitIn R (x : K) := by
  obtain ⟨u, rfl⟩ := h
  have h1 : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := congrArg Subtype.val u.mul_inv
  refine ⟨(u : R).2, fun h => ?_, ?_⟩
  · rw [h, zero_mul] at h1; exact zero_ne_one h1
  · rw [inv_eq_of_mul_eq_one_right h1]; exact Subtype.prop _

theorem le_of_mem_spec {A R : Subalgebra Λ K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem one_not_mem_spanIn_of_subset_nonUnitsIn {R : Subalgebra Λ K} [IsLocalRing R] {S : Set K} (hS : S ⊆ nonUnitsIn R) : (1 : K) ∉ spanIn R S := by
  intro h
  have hle : Submodule.span R S ≤ Submodule.map (Algebra.linearMap R K) (IsLocalRing.maximalIdeal R) :=
    Submodule.span_le.2 fun x hx => ⟨⟨x, (hS hx).1⟩, fun hu => (hS hx).2 (isUnitIn_of_isUnit hu), rfl⟩
  obtain ⟨y, hy, h1⟩ := hle h
  exact hy ((Subtype.ext h1 : y = 1) ▸ isUnit_one)
end
theorem one_mem_spanIn_of_one_mem_span_of_le {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {A R : Subalgebra Λ K} (hAR : A ≤ R)
    (x : K) (h : (1 : A) ∈ Ideal.span {a : A | (a : K) = x}) : (1 : K) ∈ spanIn R {x} := by
  show (1 : K) ∈ (Submodule.span R {x} : Set K)
  have key : ∀ a : A, a ∈ Ideal.span {a : A | (a : K) = x} → (a : K) ∈ Submodule.span R {x} := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (by rw [Set.mem_singleton_iff]; exact hy)
    | zero => simp
    | add y z _ _ hy hz => simpa using add_mem hy hz
    | smul c y _ hy =>
      have := Submodule.smul_mem (Submodule.span R {x}) (⟨(c : K), hAR c.2⟩ : R) hy
      rw [Subalgebra.smul_def] at this
      simpa using this
  simpa using key 1 h

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
    {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
    {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem exists_one_not_mem_pullback_liftField (TD : TiltProductData Vp Λ kb red KV t j FV) {R₀ : Subalgebra Λ KV} (hR₀ : R₀ ∈ FV.X)
    (hsub : pullback FV.X FV.π R₀ ⊆ R₀) (h1 : (1 : KV) ∉ pullback FV.X FV.π R₀) :
    ∃ R ∈ TD.T.F.X, (1 : TD.Kh) ∉ pullback TD.T.F.X TD.T.F.π R := by
  obtain ⟨-, -, -, -, c4, -, -, -, c8, -, -, -, -, c15, -⟩ := TD.clauses
  obtain ⟨R, hR, hι, hnu⟩ := c4 R₀ hR₀
  refine ⟨R, hR, ?_⟩
  rw [c8 R hR R₀ hR₀ hι hnu]
  obtain ⟨q, hq, hRq⟩ := (c15 ▸ hR : R ∈ spec TD.AA)
  have hloc : IsLocalRing R := hRq ▸ NormalAffineChart.isLocalSubalgebra_iff.1 (NormalAffineChart.isLocalSubalgebra_localizationAt hq)
  refine one_not_mem_spanIn_of_subset_nonUnitsIn ?_
  rintro f ⟨g, hg, rfl⟩
  exact hnu g ⟨hsub hg, fun hu => h1 (one_mem_span_of_mem_span_of_isUnitIn hg hu)⟩

theorem card_tiltChart_pos_of_boundary {m : ℕ} (CD : Fin m → TiltChart TD ek)
    (hbd : ∃ R ∈ TD.T.F.X, (1 : TD.Kh) ∉ pullback TD.T.F.X TD.T.F.π R)
    (hxa : ∃ xa : TD.AAb, (xa : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i ∧
      (1 : TD.AAb) ∈ Ideal.span (insert xa (Set.range (fun a => (CD a).hb)))) : 0 < m := by
  by_contra hm
  obtain rfl : m = 0 := by omega
  obtain ⟨xa, hxa, h1⟩ := hxa
  rw [Set.range_eq_empty, insert_empty_eq] at h1
  have hx : xa = ∏ i, TD.XbA i ^ TD.α i := Subtype.ext (by rw [hxa]; simp)
  have hsb : Subsingleton (TD.AAb ⧸ Ideal.span {∏ i, TD.XbA i ^ TD.α i}) :=
    Ideal.Quotient.subsingleton_iff.2 ((Ideal.eq_top_iff_one _).2 (hx ▸ h1))
  have hIa := Ideal.Quotient.subsingleton_iff.1 TD.eκ.toEquiv.subsingleton
  obtain ⟨R, hR, hR1⟩ := hbd
  obtain ⟨-, -, -, -, -, -, c6, -, -, -, -, -, -, c15, -⟩ := TD.clauses
  apply hR1
  rw [c6 R hR]
  refine one_mem_spanIn_of_one_mem_span_of_le (le_of_mem_spec (c15 ▸ hR)) _ (Ideal.span_mono ?_ (hIa ▸ Submodule.mem_top))
  rintro _ rfl
  simp
end TiltDictionary
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
