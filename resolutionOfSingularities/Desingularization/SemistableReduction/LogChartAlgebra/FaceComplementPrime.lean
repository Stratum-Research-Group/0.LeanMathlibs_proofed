import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralQuotientMultiples
import Desingularization.SemistableReduction.LogChartAlgebra.FaceGeneralization
import Desingularization.SemistableReduction.LogChartAlgebra.SeparatingTranscendenceBasis
import Desingularization.SemistableReduction.LogChartAlgebra.LocalToricStructure
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

namespace FacePrimes
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_localization_le {A : Subalgebra k K} {p q : Ideal A} (hp : p.IsPrime)
    (h : Desingularization.LogRegularModels.localizationAt A q ≤ Desingularization.LogRegularModels.localizationAt A p) : p ≤ q := by
  intro x hx
  by_contra hxq
  have u := isUnitIn_localizationAt hxq
  exact FaceProjection.not_isUnitIn_localizationAt_of_mem hp hx ⟨h u.1, u.2.1, h u.2.2⟩

theorem map_mem_of_not_isUnit_localization {P A : Subalgebra k K} (f : P →+* A) (hf : ∀ x, (f x : K) = x) (p : Ideal A) (x : P) (m : K)
    (hx : (x : K) = m) (hcond : ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) m) : f x ∈ p := by
  by_contra h
  have u := isUnitIn_localizationAt h
  rw [hf, hx] at u
  exact hcond u

theorem coe_algebraMap_inclusion {P A : Subalgebra k K} (h : P ≤ A) (x : P) :
    ((@algebraMap P A _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra x : A) : K) = x := rfl

theorem coe_codRestrict_apply {R : Type*} [Ring R] (f : R →+* K) (s : Subalgebra k K) (h : ∀ x, f x ∈ s) (x : R) :
    ((f.codRestrict s h x : s) : K) = f x := rfl
end FacePrimes

theorem radicalOfFaceComplementIsPrime_of_logChartFace (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hGC : ExistsLogChartNearPoint k)
    (hCF : LogChartFaceGeneralization k) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.RadicalOfFaceComplementIsPrime k := by
  intro K _ _ π R hR C F hFQ hface
  obtain ⟨A₀, hA₀, hRA₀⟩ := hR
  have hRpt : IsPoint R := ⟨A₀, hA₀, hRA₀⟩
  obtain ⟨a₀, ha₀, hord, -⟩ := C.bdry
  have hmR := SeparatingBases.prod_zpow_mem_of_mem_monoid C ha₀
  obtain ⟨f, hfA, hfR, hmf⟩ := hB.spread hRA₀ (Set.finite_singleton _) (Set.singleton_subset_iff.mpr hmR)
  obtain ⟨hA1, hspec⟩ := hB.away_chart hA₀ hfA hfR.2.1
  have hRA1 : R ∈ Desingularization.LogRegularModels.spec (away A₀ f) := by rw [hspec]; exact ⟨hRA₀, hfR⟩
  let π' : Desingularization.LogRegularModels.IdealSheaf k K := fun R' => Desingularization.LogRegularModels.spanIn R' {((∏ i, C.e i ^ a₀ i : Kˣ) : K)}
  let C' : Desingularization.LogRegularModels.LogCoordinates R (π' R) := { C with bdry := ⟨a₀, ha₀, hord, SeparatingBases.rad_spanIn_singleton R _⟩ }
  obtain ⟨s, hsA, hsR, a₁, hL⟩ :=
    hGC K π' (away A₀ f) R hA1 hRA1 ⟨_, Set.finite_singleton _, hmf, fun _ _ => rfl⟩ C'
  obtain ⟨-, hspec2⟩ := hB.away_chart hA1 hsA hsR.2.1
  have hRA : R ∈ Desingularization.LogRegularModels.spec (away (away A₀ f) s) := by rw [hspec2]; exact ⟨hRA1, hsR⟩
  set A := away (away A₀ f) s with hAdef
  obtain ⟨-, -, -, -, ⟨hPA, hE⟩, hind, -⟩ := hL
  clear_value A
  clear hAdef hspec2
  obtain ⟨q₀, hq₀, hRq⟩ := hRA
  have hPA' : monomialSubalgebra (k := k) C.e C.Q C.y C.W ≤ A := hPA
  have hE' : IsEtaleInclusion (monomialSubalgebra (k := k) C.e C.Q C.y C.W) A hPA' := hE
  have hind' : LinearIndependent k (FaceProjection.monomialFamily C.e C.Q C.y C.W) := hind
  clear hE hPA hind
  have hRn : ∀ x : K, IsIntegral (Desingularization.LogRegularModels.localizationAt A q₀) x → x ∈ Desingularization.LogRegularModels.localizationAt A q₀ := by
    rw [← hRq]; exact (hB.pt hRpt).2.1
  subst hRq
  set P := monomialSubalgebra (k := k) C.e C.Q C.y C.W with hPdef
  letI : Algebra P A := (Subalgebra.inclusion hPA').toRingHom.toAlgebra
  haveI : Algebra.Etale P A := hE'
  set pF := RingHom.ker (FaceProjection.faceProjectionRingHom hind' hFQ hface) with hpFdef
  haveI : pF.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ a (ha : a ∈ C.Q), (⟨laurentMonomial C.e a, FaceProjection.laurentMonomial_mem_monomialSubalgebra k C.e C.Q C.y C.W ha⟩ : P) ∈ pF ↔ a ∉ F := by
    intro a ha
    rw [RingHom.mem_ker]
    have h := FaceProjection.faceProjection_monomialFamily_eq_or hind' F (⟨a, ha⟩, 0)
    have h1 : FaceProjection.monomialFamily C.e C.Q C.y C.W (⟨a, ha⟩, 0) = laurentMonomial C.e a := by simp [FaceProjection.monomialFamily]
    rw [h1] at h
    show FaceProjection.faceProjection hind' F (laurentMonomial C.e a) = 0 ↔ a ∉ F
    rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h3]; exact ⟨fun h => absurd h (FaceProjection.laurentMonomial_ne_zero C.e a), fun h => absurd h2 h⟩
    · rw [h3]; exact ⟨fun _ => h2, fun _ => rfl⟩
  have hspan : pF ≤ Ideal.span (FaceProjection.nonFaceMonomials k C.e C.Q C.y C.W F) := by
    intro x hx
    have h0 : FaceProjection.faceProjection hind' F (x : K) = 0 := hx
    have h := FaceProjection.sub_faceProjection_mem_map_span_nonFaceMonomials hind' (F := F) (FaceProjection.mem_span_monomialFamily_of_mem k C.e C.Q C.y C.W x.2)
    rw [h0, sub_zero] at h
    obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.1 h
    have : z = x := Subtype.ext hzx
    subst this; exact hz
  have key : ∀ p : Ideal A, (∀ a ∈ C.Q, a ∉ F → ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (laurentMonomial C.e a)) →
      pF ≤ p.comap (algebraMap P A) := by
    intro p hcond
    refine hspan.trans (Ideal.span_le.2 ?_)
    rintro x ⟨a, ha, haF, hx⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    exact FacePrimes.map_mem_of_not_isUnit_localization (algebraMap P A) (fun x => FacePrimes.coe_algebraMap_inclusion hPA' x) p x _ hx (hcond a ha haF)
  have hnonU : ∀ a ∈ C.Q, a ∉ F → ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A q₀) (laurentMonomial C.e a) := by
    intro a ha haF hU
    have h0 : a ≠ 0 := fun h => haF (h ▸ F.zero_mem)
    have : laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A q₀) := by
      rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
    exact this.2 hU
  have : (q₀.comap (algebraMap P A)).IsPrime := Ideal.IsPrime.comap _
  have : q₀.LiesOver (q₀.comap (algebraMap P A)) := ⟨rfl⟩
  obtain ⟨𝔭, h𝔭q, h𝔭, h𝔭l⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := pF) q₀ (key q₀ hnonU)
  have h𝔭' : 𝔭.comap (algebraMap P A) = pF := h𝔭l.over.symm
  have hjRmem : ∀ z : P ⧸ pF, RingHom.kerLift (FaceProjection.faceProjectionRingHom hind' hFQ hface) z ∈ Desingularization.LogRegularModels.localizationAt A q₀ := by
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.kerLift_mk]
    exact le_localizationAt A q₀ (hPA' (FacePrimes.faceProjectionRingHom_mem_monomialSubalgebra hind' hFQ hface p))
  let jR : P ⧸ pF →+* Desingularization.LogRegularModels.localizationAt A q₀ := (RingHom.kerLift (FaceProjection.faceProjectionRingHom hind' hFQ hface)).codRestrict (Desingularization.LogRegularModels.localizationAt A q₀) hjRmem
  have hN := FacePrimes.exists_mul_eq_of_isIntegral_quotient (P := P) (A := A) (R' := Desingularization.LogRegularModels.localizationAt A q₀) (K := K) (algebraMap A K)
    (algebraMap (Desingularization.LogRegularModels.localizationAt A q₀) K) q₀ pF jR (fun a b h => RingHom.kerLift_injective _ (by
      have e : ∀ z : P ⧸ pF, ((algebraMap (Desingularization.LogRegularModels.localizationAt A q₀) K).comp jR) z = RingHom.kerLift (FaceProjection.faceProjectionRingHom hind' hFQ hface) z :=
        fun z => FacePrimes.coe_codRestrict_apply (RingHom.kerLift (FaceProjection.faceProjectionRingHom hind' hFQ hface)) (Desingularization.LogRegularModels.localizationAt A q₀) hjRmem z
      exact (e a).symm.trans (h.trans (e b))))
    (fun p => ⟨FacePrimes.faceProjectionEndo hind' hFQ hface p,
      Ideal.Quotient.eq.2 (FacePrimes.faceProjectionEndo_sub_mem_ker hind' hFQ hface p), by
        show ((jR (Ideal.Quotient.mk pF p) : Desingularization.LogRegularModels.localizationAt A q₀) : K) =
          ((algebraMap P A (FacePrimes.faceProjectionEndo hind' hFQ hface p) : A) : K)
        rw [FacePrimes.coe_codRestrict_apply, RingHom.kerLift_mk, FacePrimes.coe_algebraMap_inclusion hPA', FacePrimes.coe_faceProjectionEndo]⟩)
    (fun z hz => ⟨⟨z, hRn z hz⟩, rfl⟩)
    (fun r => by
      obtain ⟨a, b, hb, he⟩ := (mem_localizationAt_iff hq₀).1 r.2
      exact ⟨a, b, hb, by show (r : K) * b = a; rw [he, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]⟩)
    Subtype.val_injective
  have huni : ∀ p₁ : Ideal A, p₁.IsPrime → p₁ ≤ q₀ → p₁.comap (algebraMap P A) = pF → p₁ = 𝔭 :=
    fun p₁ _ h₁ h₁' => FacePrimes.eq_of_le_of_comap_eq pF q₀ p₁ 𝔭 h₁ h𝔭q h₁' h𝔭' hN
  refine ⟨Desingularization.LogRegularModels.localizationAt A 𝔭, hB.mid ⟨𝔭, h𝔭, rfl⟩ (le_localizationAt A q₀) (FaceProjection.localizationAt_antitone h𝔭q), ?_⟩
  intro R' hR'
  obtain ⟨p₁, hp₁, rfl⟩ := hB.trans ⟨q₀, hq₀, rfl⟩ hR'
  have hle' : Desingularization.LogRegularModels.localizationAt A q₀ ≤ Desingularization.LogRegularModels.localizationAt A p₁ := by
    obtain ⟨p, -, he⟩ := hR'; rw [he]; exact le_localizationAt _ p
  have hp₁q : p₁ ≤ q₀ := FacePrimes.le_of_localization_le hp₁ hle'
  constructor
  · intro hcond
    have : (p₁.comap (algebraMap P A)).IsPrime := Ideal.IsPrime.comap _
    have : p₁.LiesOver (p₁.comap (algebraMap P A)) := ⟨rfl⟩
    obtain ⟨𝔮, h𝔮p, h𝔮, h𝔮l⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := pF) p₁ (key p₁ hcond)
    have h := huni 𝔮 h𝔮 (h𝔮p.trans hp₁q) h𝔮l.over.symm
    rw [h] at h𝔮p
    exact FaceProjection.localizationAt_antitone h𝔮p
  · intro hle a ha haF hU
    have hU' : Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A 𝔭) (laurentMonomial C.e a) := ⟨hle hU.1, hU.2.1, hle hU.2.2⟩
    have hm : (⟨laurentMonomial C.e a, FaceProjection.laurentMonomial_mem_monomialSubalgebra k C.e C.Q C.y C.W ha⟩ : P) ∈ 𝔭.comap (algebraMap P A) := by
      rw [h𝔭']; exact (hmem a ha).2 haF
    have hn := FaceProjection.not_isUnitIn_localizationAt_of_mem h𝔭 (Ideal.mem_comap.1 hm)
    rw [FacePrimes.coe_algebraMap_inclusion hPA'] at hn
    exact hn hU'
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
