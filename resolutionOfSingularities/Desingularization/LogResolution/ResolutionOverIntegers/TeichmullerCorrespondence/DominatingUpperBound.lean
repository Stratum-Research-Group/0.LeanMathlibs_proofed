import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ExtendedIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] [FaithfulSMul Λ K] [FaithfulSMul Λ K'] {jj jj' : ℕ}

theorem exists_dominating_upper_bound_of_le (F : EquivariantBoundaryVariety Λ K jj) (F' : EquivariantBoundaryVariety Λ K' jj') (hT : IsLocallyProductAffineTorusGraded F.G F'.G F.X F'.X)
    {R1 R : Subalgebra Λ K} (hR1 : R1 ∈ F.X) (hR : R ∈ F.X) (hle : R1 ≤ R)
    {R1' R' : Subalgebra Λ K'} (hR1' : R1' ∈ F'.X) (hR' : R' ∈ F'.X)
    (hd1 : Dominates (comapBase R1') R1) (hd : Dominates (comapBase R') R) :
    ∃ G ∈ F'.X, Dominates (comapBase G) R ∧ R1' ≤ G ∧ R' ≤ G := by
  obtain ⟨Ach, e₁, e₂, z, -, -, hAX, hz, -, hR1C, hCeq⟩ := hT R1' hR1'
  have hCeq' : spec (laurentChart Ach z) = {R'' | R'' ∈ F'.X ∧ ∀ a ∈ Ach, algebraMap K K' a ∈ R''} := hCeq
  have hR1C' : R1' ∈ spec (laurentChart Ach z) := hR1C
  have hCX : ∀ R'' ∈ spec (laurentChart Ach z), R'' ∈ F'.X := fun R'' h => by
    rw [hCeq'] at h; exact h.1
  have hloc1 := isLocalSubalgebra_comapBase (K := K) (isLocalSubalgebra_of_mem F'.var hR1')
  have hAD : Ach ≤ comapBase R1' := fun a ha => (NormalAffineChart.le_of_mem_spec hR1C') (algebraMap_mem_laurentChart Ach z ha)
  obtain ⟨R0, ⟨hR0, hd0⟩, -⟩ := NormalAffineChart.existsUnique_mem_spec_dominates hloc1 hAD
  have e0 : R0 = R1 := eq_of_dominates F.var (hAX hR0) hR1 hloc1 hd0 hd1
  subst e0
  have hAR1 : Ach ≤ R0 := NormalAffineChart.le_of_mem_spec hR0
  have hAR : Ach ≤ R := hAR1.trans hle
  have hRsp : R ∈ spec Ach := mem_spec_of_le F.var hAX hR hAR
  have hRloc := isLocalSubalgebra_of_mem F.var hR
  have hRA := (NormalAffineChart.mem_spec_iff.1 hRsp).2
  have hp : (NormalAffineChart.comapMaximalIdeal hAR hRloc).IsPrime := NormalAffineChart.comapMaximalIdeal_isPrime hAR hRloc
  have hQ := extendedIdeal_isPrime hz (NormalAffineChart.comapMaximalIdeal hAR hRloc)
  have hb : ∀ b : Ach, IsUnitIn R b →
      IsUnitIn (localizationAt (laurentChart Ach z) (extendedIdeal hz (NormalAffineChart.comapMaximalIdeal hAR hRloc))) (algebraMap K K' (b : K)) := fun b hbu =>
    isUnitIn_localizationAt (b := algebraMapLaurentChart Ach z b) (fun hq => ((NormalAffineChart.mem_comapMaximalIdeal_iff hAR hRloc b).1 ((algebraMapLaurentChart_mem_extendedIdeal_iff hz _ b).1 hq)) hbu)
  have hsub : R ≤ comapBase (localizationAt (laurentChart Ach z) (extendedIdeal hz (NormalAffineChart.comapMaximalIdeal hAR hRloc))) := by
    intro x hx
    obtain ⟨a, ha, b, hb', hbu, rfl⟩ := hRA.2 x hx
    show algebraMap K K' (a / b) ∈ localizationAt (laurentChart Ach z) (extendedIdeal hz (NormalAffineChart.comapMaximalIdeal hAR hRloc))
    rw [map_div₀, div_eq_mul_inv]
    exact mul_mem (Algebra.subset_adjoin (Or.inl (algebraMap_mem_laurentChart Ach z ha))) (hb ⟨b, hb'⟩ hbu).2.2
  have hbelow : ∀ {R2 : Subalgebra Λ K} {R'' : Subalgebra Λ K'}, R'' ∈ spec (laurentChart Ach z) → Ach ≤ R2 →
      R2 ≤ R → Dominates (comapBase R'') R2 → R'' ≤ localizationAt (laurentChart Ach z) (extendedIdeal hz (NormalAffineChart.comapMaximalIdeal hAR hRloc)) := by
    intro R2 R'' hsp hA2 h2 hd2
    obtain ⟨P, hP, rfl⟩ := hsp
    refine localizationAt_le_of_le (extendedIdeal_le hz _ hP (fun a ha => ?_))
    by_contra hPa
    have hu : IsUnitIn (localizationAt (laurentChart Ach z) P) (algebraMap K K' (a : K)) := isUnitIn_localizationAt hPa
    have hnR : ¬ IsUnitIn R a := (NormalAffineChart.mem_comapMaximalIdeal_iff hAR hRloc a).1 ha
    have hn2 : (a : K) ∈ nonUnitsIn R2 := ⟨hA2 a.2, fun h => hnR (NormalAffineChart.IsUnitIn.mono h2 h)⟩
    exact (algebraMap_mem_nonUnitsIn_of_mem_comapBase (hd2.2 hn2)).2 hu
  refine ⟨localizationAt (laurentChart Ach z) (extendedIdeal hz (NormalAffineChart.comapMaximalIdeal hAR hRloc)), hCX _ ⟨_, hQ, rfl⟩, ⟨hsub, ?_⟩,
    hbelow hR1C' hAR1 hle hd1, ?_⟩
  · rintro x ⟨hxR, hxn⟩
    obtain ⟨a, ha, b, hb', hbu, rfl⟩ := hRA.2 _ hxR
    have haU : ¬ IsUnitIn R a := fun hau => hxn (by rw [div_eq_mul_inv]; exact NormalAffineChart.IsUnitIn.mul hau (NormalAffineChart.IsUnitIn.inv hbu))
    have haQ : algebraMapLaurentChart Ach z ⟨a, ha⟩ ∈ extendedIdeal hz (NormalAffineChart.comapMaximalIdeal hAR hRloc) :=
      (algebraMapLaurentChart_mem_extendedIdeal_iff hz _ _).2 ((NormalAffineChart.mem_comapMaximalIdeal_iff hAR hRloc _).2 haU)
    have hna := AwayLocalization.not_isUnitIn_localizationAt_of_mem hQ haQ
    refine ⟨hsub hxR, fun hu => hna ?_⟩
    have hu' := (isUnitIn_comapBase_iff (R' := localizationAt (laurentChart Ach z) (extendedIdeal hz (NormalAffineChart.comapMaximalIdeal hAR hRloc)))).1 hu
    have := NormalAffineChart.IsUnitIn.mul hu' (hb ⟨b, hb'⟩ hbu)
    rwa [← map_mul, div_mul_cancel₀ _ hbu.2.1] at this
  · refine hbelow ?_ hAR le_rfl hd
    rw [hCeq']
    exact ⟨hR', fun a ha => hd.1 (hAR ha)⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal
