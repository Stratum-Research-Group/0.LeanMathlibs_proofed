import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.JetGeneratorsFromBounds
import Desingularization.FunctorialResolution.FormalTubes.ArcConditions
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.JetCoversAndArcLifts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.NonZeroDivisorGenerators
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.ValuativeIdealBounds.Defs
import Desingularization.FunctorialResolution.ValuativeIdealBounds.NonZeroDivisorsAndSpans
import Desingularization.FunctorialResolution.ValuativeIdealBounds.NormsOfPowers
import Desingularization.FunctorialResolution.ValuativeIdealBounds.ValuativeGenerators
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.FractionRings
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

abbrev _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra {mc : ℕ} (cc : Fin mc → K) (b : K) : Subalgebra A K :=
  Algebra.adjoin A (Set.range (algebraMap A K) ∪ (fun n => n * Ring.inverse b) '' Set.range cc)

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.HasFractions (R : Subalgebra A K) : Prop :=
  ∀ y : K, ∃ r₁ r₂ : K, r₁ ∈ R ∧ r₂ ∈ R ∧ IsUnit r₂ ∧ y * r₂ = r₁

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.hasFractions_mono {R R' : Subalgebra A K} (h : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.HasFractions R) (hle : R ≤ R') : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.HasFractions R' := by
  intro y
  obtain ⟨r₁, r₂, h1, h2, hu, hy⟩ := h y
  exact ⟨r₁, r₂, hle h1, hle h2, hu, hy⟩

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra_fg {mc : ℕ} (cc : Fin mc → K) (b : K) : (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra (A := A) cc b).FG := by
  classical
  have hS : ((fun n => n * Ring.inverse b) '' Set.range cc).Finite := (Set.finite_range _).image _
  refine ⟨hS.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  apply le_antisymm (Algebra.adjoin_mono Set.subset_union_right)
  rw [Algebra.adjoin_le_iff]
  refine Set.union_subset ?_ Algebra.subset_adjoin
  rintro _ ⟨a, rfl⟩
  exact Subalgebra.algebraMap_mem _ a

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.mul_inverse_mem_centreAlgebra {mc : ℕ} (cc : Fin mc → K) (b : K) {x : K} (hx : x ∈ Submodule.span A (Set.range cc)) :
    x * Ring.inverse b ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra (A := A) cc b := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [Algebra.smul_def, mul_assoc]; exact mul_mem (Subalgebra.algebraMap_mem _ a) hx

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.pow_mul_inverse_mem_centreAlgebra {mc : ℕ} (cc : Fin mc → K) (b : K) : ∀ (n : ℕ) {x : K},
    x ∈ Submodule.span A (Set.range cc) ^ n → x * Ring.inverse b ^ n ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra (A := A) cc b
  | 0, x, hx => by
    rw [pow_zero, mul_one]
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨a, rfl⟩ := hx
    exact Subalgebra.algebraMap_mem _ a
  | n + 1, x, hx => by
    rw [pow_succ] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem y hy z hz =>
      have h := mul_mem (pow_mul_inverse_mem_centreAlgebra cc b n hy) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.mul_inverse_mem_centreAlgebra cc b hz)
      convert h using 1
      ring
    | add y _ z _ hy hz => rw [add_mul]; exact add_mem hy hz

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.mem_nonZeroDivisors_of_isUnit (R : Subalgebra A K) (r : K) (hr : r ∈ R) (hu : IsUnit r) :
    (⟨r, hr⟩ : R) ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  have h1 : (x : K) * r = 0 := congrArg Subtype.val hx
  refine Subtype.ext ?_
  have h2 : (x : K) = (x : K) * r * hu.unit⁻¹ := by
    rw [mul_assoc, show r * (hu.unit⁻¹ : Kˣ) = 1 from hu.mul_val_inv, mul_one]
  rw [h2, h1, zero_mul]; rfl

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.mem_nonZeroDivisors_of_hasFractions (R : Subalgebra A K) (hfr : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.HasFractions R) {x : R} (hx : x ∈ nonZeroDivisors R) :
    (x : K) ∈ nonZeroDivisors K := by
  refine _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.mem_nonZeroDivisors_of_forall_mul fun z hz => ?_
  have ⟨r₁, r₂, h1, h2, hu2, hy⟩ := hfr z
  have h3 : (⟨r₁, h1⟩ : R) * x = 0 := Subtype.ext (by
    show r₁ * (x : K) = 0
    rw [← hy, mul_right_comm, hz, zero_mul])
  have h4 : r₁ = 0 := congrArg Subtype.val ((mem_nonZeroDivisors_iff_right.1 hx) _ h3)
  have h5 : z = z * r₂ * hu2.unit⁻¹ := by
    rw [mul_assoc, show r₂ * (hu2.unit⁻¹ : Kˣ) = 1 from hu2.mul_val_inv, mul_one]
  rw [h5, hy, h4, zero_mul]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.isLocalization_of_hasFractions [IsArtinianRing K] (R : Subalgebra A K) (hfr : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.HasFractions R) :
    IsLocalization (nonZeroDivisors R) K := by
  have hunit : ∀ r : R, r ∈ nonZeroDivisors R → IsUnit (r : K) := fun r hr =>
    IsArtinianRing.isUnit_of_mem_nonZeroDivisors (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.mem_nonZeroDivisors_of_hasFractions R hfr hr)
  refine (isLocalization_iff _ _).2 ⟨fun y => hunit y y.2, fun z => ?_, fun {x y} h => ⟨1, by rw [Subtype.ext h]⟩⟩
  have ⟨r₁, r₂, h1, h2, hu2, hy⟩ := hfr z
  exact ⟨(⟨r₁, h1⟩, ⟨⟨r₂, h2⟩, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.mem_nonZeroDivisors_of_isUnit R r₂ h2 hu2⟩), hy⟩

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.hasFractions_centreAlgebra {𝔈 : Submodule A K} {IS : Ideal A} {mc : ℕ} {cc : Fin mc → K}
    (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (b : K) (hb : IsUnit b)
    {u : K} (hu𝔈 : u ∈ 𝔈) (hu : IsUnit u) {g : A} (hg : g ∈ IS) (hgu : IsUnit (algebraMap A K g))
    (hfr : ∀ y : K, ∃ (n : ℕ) (x₁ x₂ : K), x₁ ∈ 𝔈 ^ n ∧ x₂ ∈ 𝔈 ^ n ∧ IsUnit x₂ ∧ y * x₂ = x₁) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.HasFractions (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra (A := A) cc b) := by
  intro y
  have ⟨n, x₁, x₂, h1, h2, hu2, hy⟩ := hfr y
  have hgm : algebraMap A K g ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) IS := Submodule.mem_map_of_mem hg
  have hw : (u * algebraMap A K g) ^ n ∈ (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) ^ n :=
    Submodule.pow_mem_pow _ (Submodule.mul_mem_mul hu𝔈 hgm) n
  have hm : ∀ x ∈ 𝔈 ^ n, x * (u * algebraMap A K g) ^ n ∈ Submodule.span A (Set.range cc) ^ n := fun x hx => by
    rw [hspan, mul_pow]; exact Submodule.mul_mem_mul hx hw
  have hinv : IsUnit (Ring.inverse b) := by
    obtain ⟨v, rfl⟩ := hb; rw [Ring.inverse_unit]; exact v⁻¹.isUnit
  refine ⟨x₁ * (u * algebraMap A K g) ^ n * Ring.inverse b ^ n, x₂ * (u * algebraMap A K g) ^ n * Ring.inverse b ^ n,
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.pow_mul_inverse_mem_centreAlgebra cc b n (hm _ h1), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.pow_mul_inverse_mem_centreAlgebra cc b n (hm _ h2), (hu2.mul ((hu.mul hgu).pow n)).mul (hinv.pow n), ?_⟩
  rw [← hy]; ring

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.adjoin_le_integralClosureOfBlowupAlgebra (X G : Set K) (g : K) :
    Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G) ≤ (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra X G g : Subalgebra A K) := fun x hx =>
  isIntegral_algebraMap (R := Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)) (A := K)
    (x := (⟨x, hx⟩ : Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)))

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra_le_generatedAlgebra {mc : ℕ} (cc : Fin mc → K) {mn : Fin mc → ℕ} (nnG : ∀ i, Fin (mn i) → K) (i : Fin mc)
    (l : Fin (mn i)) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra (A := A) cc (cc i) ≤ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l := fun _ hx =>
  _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.adjoin_le_integralClosureOfBlowupAlgebra (A := A) _ _ _ (Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.adjoin_le_integralClosureOfBlowupAlgebra (A := A) _ _ _ hx)))

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.generatedAlgebra_fg (hFG : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IntegralClosureFiniteOverIntermediate.{u}) (k : Type u) [Field k] [PerfectField k] [Algebra k A]
    (hft : Algebra.FiniteType k A) (hred : IsReduced A) [IsArtinianRing K] (hRK : IsReduced K) {mc : ℕ}
    (cc : Fin mc → K) {mn : Fin mc → ℕ} (nnG : ∀ i, Fin (mn i) → K) (i : Fin mc) (l : Fin (mn i))
    (hfr : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.HasFractions (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra (A := A) cc (cc i))) : (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l).FG := by
  have hX : (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)).FG :=
    hFG k A K hft hred hRK (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra (A := A) cc (cc i)) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra_fg cc _) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.isLocalization_of_hasFractions _ hfr) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra (A := A) cc (cc i))
      (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra_fg cc _) le_rfl
  refine hFG k A K hft hred hRK (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra (A := A) cc (cc i)) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra_fg cc _) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.isLocalization_of_hasFractions _ hfr) _
    (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.adjoin_union_finite_fg (by rw [Algebra.adjoin_eq]; exact hX) ((Set.finite_range _).image _)) ?_
  exact fun x hx => Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.adjoin_le_integralClosureOfBlowupAlgebra (A := A) _ _ _ hx))

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.jet_generators_at_chart (hFG : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IntegralClosureFiniteOverIntermediate.{u}) (k : Type u) [Field k] [PerfectField k] [Algebra k A]
    (hft : Algebra.FiniteType k A) (hred : IsReduced A) [IsArtinianRing K] (hRK : IsReduced K)
    {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)]
    {S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m} {T6 : S.TubeCover} {hρ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation S.ρ} {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)}
    {ι Λ : Type} [Fintype ι] [Fintype Λ] {Ach : ι → Subalgebra k S.AmbientFunctionField} {ci cj : Λ → ι}
    {hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField} {k₀ d : ℕ}
    (hP : _root_.Desingularization.FunctorialResolution.JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d) {IS : Ideal A} (hIS : Q.baseIdeal = IS) {g : A} (hg : g ∈ IS)
    (hgu : IsUnit (algebraMap A K g)) {mc : ℕ} (cc : Fin mc → K) {mn : Fin mc → ℕ}
    (nnG : ∀ i, Fin (mn i) → K) (i : Fin mc) (l : Fin (mn i)) (hfr : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.HasFractions (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra (A := A) cc (cc i))) :
    ∃ (n : ℕ) (gen : Fin n → _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l),
      Ideal.span (Set.range gen) = _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) ∧ ∀ j, gen j ∈ nonZeroDivisors _ := by
  have := _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.isNoetherianRing_of_fg k hft _ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.generatedAlgebra_fg hFG k hft hred hRK cc nnG i l hfr)
  have : IsReduced K := hRK
  have : IsReduced (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) :=
    isReduced_of_injective (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l).val Subtype.val_injective
  have hgs : g ^ (k₀ * d) ∈ Q.baseIdeal ^ (k₀ * d) := by rw [hIS]; exact Ideal.pow_mem_pow hg _
  have hu : IsUnit (algebraMap A K (g ^ (k₀ * d))) := by rw [map_pow]; exact hgu.pow _
  exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.exists_nonZeroDivisor_generators _ (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.algebraMap_mem_valuativeIdeal_of_mem_pow hP _ hgs) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.mem_nonZeroDivisors_of_isUnit _ _ _ hu)

end

end

section

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jet_generators_of_gluing : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.JetGeneratorsExistOfBounds.{u} := by
  intro hFG hC k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hU1 hU2
    hD hFF hP mc cc hspan hcu mn nnG hN hX
  have hC' := hC k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc hspan
    hcu mn nnG hN hX
  have hA := hC'.1
  have hO := hC'.2
  have : IsArtinianRing K := hR.1
  have hRK : IsReduced K := hR.2.1
  have hIS : Q.baseIdeal = IS := hR.2.2.1.1
  obtain ⟨u, hu𝔈, hu⟩ := hR.2.2.2.2.1
  obtain ⟨g, hg, hgu⟩ := hR.2.2.2.2.2.1
  have hfr0 : ∀ i, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.HasFractions (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra (A := A) cc (cc i)) := fun i =>
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.hasFractions_centreAlgebra hspan (cc i) (hcu i) hu𝔈 hu hg hgu hR.2.2.2.2.2.2.2.2
  have hfr : ∀ i l, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.HasFractions (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) := fun i l => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.hasFractions_mono (hfr0 i) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra_le_generatedAlgebra cc nnG i l)
  have hgen : ∀ i l, ∃ (n : ℕ) (g : Fin n → _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l),
      Ideal.span (Set.range g) = _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) ∧ ∀ j, g j ∈ nonZeroDivisors _ :=
    fun i l => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.jet_generators_at_chart hFG k hft hred hRK hP hIS hg hgu cc nnG i l (hfr0 i)
  choose mJ gen hgspan hgnzd using hgen
  have hrange : ∀ i l, Set.range (fun j => (gen i l j : K)) = Subtype.val '' Set.range (gen i l) :=
    fun i l => Set.range_comp Subtype.val (gen i l)
  have hset : ∀ i l, {f : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l | (f : K) ∈ Set.range (fun j => (gen i l j : K))} =
      Set.range (gen i l) := by
    intro i l; ext f
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j, Subtype.ext hj⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
  refine ⟨mJ, fun i l j => (gen i l j : K), ⟨fun i l l' => ⟨(gen i l l').2, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.mem_nonZeroDivisors_of_hasFractions _ (hfr i l) (hgnzd i l l')⟩,
    ⟨k₀ * d, fun i l x hx => ?_⟩, fun i l i' l' => ?_⟩, fun i l f hf => ?_, ?_, fun il => ?_⟩
  · rw [hrange, _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.mem_span_image_val_iff _ _ ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l).algebraMap_mem x), hgspan]
    exact _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.algebraMap_mem_valuativeIdeal_of_mem_pow hP _ (by rw [hIS]; exact hx)
  · have h1 : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l ≤
        Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l') :=
      fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have h2 : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l' ≤
        Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l') :=
      fun x hx => Algebra.subset_adjoin (Or.inr hx)
    rw [hrange, hrange, ← _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.span_image_ideal_span _ _ h1, ← _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.span_image_ideal_span _ _ h2, hgspan, hgspan]
    exact hO i l i' l'
  · show f ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (Set.range fun j => (gen i l j : K)) ↔ _
    rw [hrange]
    refine (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.mem_span_image_val_iff (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (Set.range (gen i l)) hf).trans ?_
    rw [hgspan]
    exact Iff.rfl
  · intro il κ _ _ hκ P t P₀ hG hOv
    obtain ⟨i₀, y, hy, f, hf, hle⟩ := hA il.1 il.2 κ hκ P t P₀ hG hOv
    refine ⟨i₀, y, hy, le_antisymm (Real.sSup_le ?_ (pow_nonneg (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.normOnSet_nonneg _ _) _)) ?_⟩
    · rintro _ ⟨g, hg, rfl⟩
      rw [hset] at hg
      have hgJ : g ∈ _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG il.1 il.2) := by
        rw [← hgspan]; exact Ideal.subset_span hg
      exact hgJ κ hκ P t P₀ hG hOv i₀ y hy
    · refine hle.trans ?_
      rw [hset]
      rw [← hgspan] at hf
      exact _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.norm_le_sSup_of_mem_span P₀ _ hf
  · show _root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal (Ideal.span {f : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG il.1 il.2 |
        (f : K) ∈ Set.range (fun j => (gen il.1 il.2 j : K))}) = _
    rw [hset, hgspan]
    exact _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.integralClosure_valuativeIdeal_eq S Ach J d _

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.FractionRings
