import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SaturationExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdjoinFractionsNoetherian

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_adjoinFractions (R : Subalgebra k K) (S : Set K) (g : K) : R ≤ adjoinFractions R S g :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem isNoetherianRing_adjoinFractions (R : Subalgebra k K) (S : Set K) (g : K) [IsNoetherianRing R]
    (hS : S.Finite) : IsNoetherianRing (adjoinFractions R S g) := by
  have : Finite S := hS.to_subtype
  let ι : R →+* adjoinFractions R S g := (Subalgebra.inclusion (le_adjoinFractions R S g)).toRingHom
  let φ : MvPolynomial S R →+* adjoinFractions R S g :=
    MvPolynomial.eval₂Hom ι (fun s => ⟨(s : K) / g, Algebra.subset_adjoin (Or.inr ⟨s, s.2, rfl⟩)⟩)
  refine isNoetherianRing_of_surjective (MvPolynomial S R) _ φ ?_
  rintro ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨s, hs, rfl⟩
    · exact ⟨MvPolynomial.C ⟨x, hx⟩, by simp [φ, ι]⟩
    · exact ⟨MvPolynomial.X ⟨s, hs⟩, by simp [φ]⟩
  | algebraMap c =>
    exact ⟨MvPolynomial.C (algebraMap k R c), by simp [φ, ι]; rfl⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    exact ⟨a * b, by rw [map_mul, ha, hb]; rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdjoinFractionsNoetherian

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdjoinFractionsNoetherian

theorem saturationBounded : SaturationBounded := by
  intro k K _ _ _ R S f g hR hS _ hf hg _
  have := isNoetherianRing_adjoinFractions R S g hS
  let f' : adjoinFractions R S g := ⟨f, le_adjoinFractions R S g hf⟩
  let g' : adjoinFractions R S g := ⟨g, le_adjoinFractions R S g hg⟩
  let I : ℕ →o Ideal (adjoinFractions R S g) :=
    ⟨fun n => Submodule.comap (LinearMap.mulLeft (adjoinFractions R S g) (g' ^ n)) (Ideal.span {f'}),
      monotone_nat_of_le_succ fun n x hx => by
        simp only [Submodule.mem_comap, LinearMap.mulLeft_apply] at hx ⊢
        have e : g' ^ (n + 1) * x = g' * (g' ^ n * x) := by ring
        rw [e]
        exact Ideal.mul_mem_left _ _ hx⟩
  obtain ⟨d, hd⟩ := (monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian (adjoinFractions R S g) (adjoinFractions R S g))) I
  refine ⟨d, fun r hr => ?_⟩
  obtain ⟨hr1, n, s, hs, hgs⟩ := hr
  have hn : (⟨r, hr1⟩ : adjoinFractions R S g) ∈ I n := by
    show (LinearMap.mulLeft (adjoinFractions R S g) (g' ^ n)) ⟨r, hr1⟩ ∈ Ideal.span {f'}
    rw [LinearMap.mulLeft_apply, Ideal.mem_span_singleton']
    refine ⟨⟨s, le_adjoinFractions R S g hs⟩, Subtype.ext ?_⟩
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, f', g']
    rw [hgs, mul_comm]
  have hd' : (⟨r, hr1⟩ : adjoinFractions R S g) ∈ I d := by
    rw [hd (max n d) (le_max_right _ _)]
    exact I.monotone (le_max_left _ _) hn
  have h2 : g' ^ d * ⟨r, hr1⟩ ∈ Ideal.span {f'} := hd'
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h2
  refine ⟨a, a.2, ?_⟩
  have h3 := congrArg Subtype.val ha
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, f', g'] at h3
  rw [← h3, mul_comm]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
