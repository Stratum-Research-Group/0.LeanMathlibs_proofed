import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.UnitsWithCoeffs
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LaurentMonomialMembership
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.AdmissibleIdeal
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LocalResolutionHypotheses
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace MonomialCoefficients
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_radicalIn_of_radicalIn_eq {R : Subalgebra k K} {πR : Set K} {g m : K} (hg : g ∈ R)
    (hb : radicalIn R πR = radicalIn R {g}) (hm : πR ⊆ radicalIn R {m}) : g ∈ radicalIn R {m} := by
  have h1 : g ∈ radicalIn R πR := by
    rw [hb]; exact ⟨hg, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  obtain ⟨-, n, hn⟩ := h1
  have h2 : g ^ n ∈ radicalIn R {m} := MonomialPrincipalIdeals.spanIn_radicalIn_singleton_subset R m (Submodule.span_mono hm hn)
  obtain ⟨-, l, hl⟩ := h2
  exact ⟨hg, n * l, by rw [pow_mul]; exact hl⟩

theorem hasCoeffsIn_spanIn_of_mem_spanIn (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) {R : Subalgebra k K} {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) {T : Set K} (hT : ∀ m ∈ T, HasCoeffsIn (spanIn R {m}) (τ m)) :
    ∀ f ∈ spanIn R T, HasCoeffsIn (spanIn R T) (τ f) := by
  intro f hf
  change f ∈ Submodule.span R T at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    intro d; exact Submodule.span_mono (Set.singleton_subset_iff.2 hx) (hT x hx d)
  | zero => intro d; rw [map_zero, map_zero]; exact (Submodule.span R T).zero_mem
  | add x y _ _ hx hy =>
    intro d; rw [map_add, map_add]; exact (Submodule.span R T).add_mem (hx d) (hy d)
  | smul a x _ hx =>
    show HasCoeffsIn _ (τ ((a : K) * x))
    rw [map_mul]
    exact hSA.coefIn_mul (hR _ a.2) hx

theorem spanIn_coeffs_eq_spanIn (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) {R : Subalgebra k K} {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) {T : Set K}
    (hT : ∀ m ∈ T, HasCoeffsIn (spanIn R {m}) (τ m)) :
    spanIn R {g | ∃ f ∈ spanIn R T, ∃ d, g = coeff d (τ f)} = spanIn R T := by
  apply Set.Subset.antisymm
  · intro x hx
    have hle : Submodule.span R {g | ∃ f ∈ spanIn R T, ∃ d, g = coeff d (τ f)} ≤ Submodule.span R T := by
      rw [Submodule.span_le]
      rintro g ⟨f, hf, d, rfl⟩
      exact hasCoeffsIn_spanIn_of_mem_spanIn hSA τ hR hT f hf d
    exact hle hx
  · intro x hx
    apply Submodule.subset_span
    exact ⟨x, hx, 0, by rw [coeff_zero_eq_constantCoeff_apply, h0]⟩

theorem hasCoeffsIn_of_isLogTaylorTranslation (hTP : TaylorMapExistsUniqueAtPoint k) {R : Subalgebra k K} {π : IdealSheaf k K} (hpt : IsPoint R) (c : LogCoordinates R (π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hτ : IsLogTaylorTranslation c 1 τ) : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  obtain ⟨τ₀, h00, hτ₀, hk⟩ := (hTP K π R hpt c).1 1
  have e : τ = τ₀ := (hTP K π R hpt c).2 τ τ₀ h0 h00 (fun i => by rw [hτ.1 i, hτ₀.1 i])
    (fun i => by rw [hτ.2.1 i, hτ₀.2.1 i]) (fun i => by rw [hτ.2.2 i, hτ₀.2.2 i])
  subst e; exact hk R.one_mem

theorem hasCoeffsIn_spanIn_of_mem_monomials (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hTaylorPreservesMonomialDiv : TaylorMapPreservesMonomialDivisors k) {R : Subalgebra k K} {π : IdealSheaf k K}
    (hpt : IsPoint R) (c : LogCoordinates R (π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hτ : IsLogTaylorTranslation c 1 τ) (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f))
    {m : K} (hm : m ∈ monomials π R) : HasCoeffsIn (spanIn R {m}) (τ m) := by
  obtain ⟨a₀, ha₀, -, hb⟩ := c.bdry
  have hg : laurentMonomial c.e a₀ ∈ R := MonomialNonUnits.laurentMonomial_mem_of_mem_monoid c ha₀
  obtain ⟨U, hU, hτg⟩ := exists_map_laurentMonomial_eq_C_mul hSA R τ c.e Sum.inl (fun i => by rw [hτ.1 i, map_one, one_mul]) a₀
  have hcg : HasCoeffsIn (spanIn R {laurentMonomial c.e a₀}) (τ (laurentMonomial c.e a₀)) := by
    rw [hτg, mul_comm]; exact hSA.coefIn_mul hU (hasCoeffsIn_spanIn_C R _)
  exact hTaylorPreservesMonomialDiv K R hpt τ (laurentMonomial c.e a₀) m h0 hR hg (MonomialNonUnits.laurentMonomial_ne_zero c.e a₀) hcg hm.1 hm.2.1
    (mem_radicalIn_of_radicalIn_eq hg hb hm.2.2)

end MonomialCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.MonomialCoefficients

theorem monomialIdealSeen_of_taylorMap (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hPt : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties k)
    (hMod : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties k) (hTP : TaylorMapExistsUniqueAtPoint k) (hMonomialsMemMono : MonomialsMemMono k) (hTaylorPreservesMonomialDiv : TaylorMapPreservesMonomialDivisors k) (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k)
    (hPowerSeriesHomExtension : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) (hGs : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNormProperties k) : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.MonomialIdealSeen k := by
  intro K _ _ j F W R T hW hRW hgood hT
  have hpt : IsPoint R := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties.isPoint_of_mem (hMod.var hW).1 hRW
  have hmono : ∀ c : LogCoordinates R (pullback F.X F.π R),
      ∀ τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K, (∀ f, constantCoeff (τ f) = f) →
      IsLogTaylorTranslation c 1 τ → (∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) ∧ ∀ m ∈ T, HasCoeffsIn (spanIn R {m}) (τ m) :=
    fun c τ h0 hτ => ⟨hasCoeffsIn_of_isLogTaylorTranslation hTP hpt c τ h0 hτ,
      fun m hm => hasCoeffsIn_spanIn_of_mem_monomials hSA hTaylorPreservesMonomialDiv hpt c τ h0 hτ (hasCoeffsIn_of_isLogTaylorTranslation hTP hpt c τ h0 hτ) (hT hm)⟩
  refine ⟨?_, ?_⟩
  · intro B hBm
    obtain ⟨c, τ, h0, hτ, hBeq⟩ := hBm
    obtain ⟨hR, hTm⟩ := hmono c τ h0 hτ
    exact hBeq.trans (spanIn_coeffs_eq_spanIn hSA τ h0 hR hTm)
  · intro w _ hcen t ht hTt
    obtain ⟨c⟩ := hgood
    obtain ⟨τ, h0, hτ, -⟩ := (hTP K _ R hpt c).1 1
    obtain ⟨hR, hTm⟩ := hmono c τ h0 hτ
    refine ⟨c, τ, h0, hτ, fun f hf => ?_⟩
    have hsn := hGs.isNonarchimedeanMulSeminorm_of_hasCenter hcen
    have hTR : T ⊆ R := fun m hm => (hT hm).1
    show (⨆ d, w.v (coeff d (τ f))) ≤ t
    apply ciSup_le
    intro d
    exact (hGs.span_le hsn hTR ht hTt).1 _ (hasCoeffsIn_spanIn_of_mem_spanIn hSA τ hR hTm f hf d)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
