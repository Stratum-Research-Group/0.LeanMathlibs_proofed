import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RadiusTorsorChartCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.RadiusTorsorToricCharts
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorMonomialFactorization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid

universe u

variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ}
  {ee mt : ℕ} {sb : Fin ee → k} {t : Fin mt → k} {ph : k →+* k}

theorem exists_unit_mul_pow_of_mem_spec_torsorChart (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal k) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartIsLogRegular k)
    (hToricBaseChange : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartBaseChange k) (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hpu : ¬ IsUnit (p : k)) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A R : Subalgebra k K}
    (hRA : R ∈ spec A) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) {g : K} (hgR : g ∈ R)
    (hpg : (p : K) ∈ spanIn R {g}) (htg : ∀ i, algebraMap k K (t i) ∈ spanIn R {g}) (C : LogCoordinates R (spanIn R {g})) (hgn : ¬ IsUnitIn R g)
    {m₁ m₂ : K} (hm₁ : m₁ ∈ R) (hm₁0 : m₁ ≠ 0) (hm₁g : spanIn R {g} ⊆ radicalIn R {m₁})
    (hm₂ : m₂ ∈ R) (hm₂0 : m₂ ≠ 0) (hm₂g : spanIn R {g} ⊆ radicalIn R {m₂}) {r : ℕ} (hr : 0 < r)
    {K' : Type u} [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] {T : K'}
    (htr : Transcendental K T) (hadj : IntermediateField.adjoin K {T} = ⊤) {R' : Subalgebra k K'}
    (hR' : R' ∈ spec (radiusTorsorChart A m₁ m₂ r T)) (hdom : Dominates (comapBase R') R) :
    ∀ m ∈ R', m ≠ 0 → algebraMap K K' g ∈ radicalIn R' {m} →
      ∃ e, IsUnitIn R' e ∧ ∃ (f : K) (b : ℤ), m = e * algebraMap K K' f * T ^ b := by
  have : FaithfulSMul k K' := CubeExtension.faithfulSMul_extensionField (K := K)
  have hloc := (hB.spec_iff.1 hRA).2
  obtain ⟨a₁, ha₁, w₁, hw₁, hm₁e⟩ := C.mono m₁ hm₁ hm₁0 hm₁g
  obtain ⟨a₂, ha₂, w₂, hw₂, hm₂e⟩ := C.mono m₂ hm₂ hm₂0 hm₂g
  change m₁ = w₁ * unitMonomial C.e a₁ at hm₁e
  change m₂ = w₂ * unitMonomial C.e a₂ at hm₂e
  obtain ⟨rp, hrpR, hpr⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 hpg
  have hwU : IsUnitIn R (w₂ / w₁) := isUnitIn_div hw₂ hw₁
  classical
  obtain ⟨d, hdA, hdU, hsub⟩ := exists_isUnitIn_subset_away hB hloc {g, rp, w₂ / w₁, (w₂ / w₁)⁻¹} (by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hgR, hrpR, hwU.1, hwU.2.2])
  have hgA₀ : g ∈ away A d := hsub (by simp)
  have hrA₀ : rp ∈ away A d := hsub (by simp)
  have hwA₀ : w₂ / w₁ ∈ away A d := hsub (by simp)
  have hw'A₀ : (w₂ / w₁)⁻¹ ∈ away A d := hsub (by simp)
  obtain ⟨hA₀, hspec₀⟩ := hB.away_chart hA hdA hdU.2.1
  have hRA₀ : R ∈ spec (away A d) := by rw [hspec₀]; exact ⟨hRA, hdU⟩
  let π : IdealSheaf k K := fun R'' => spanIn R'' {g}
  have hpπ : ∀ R'' ∈ spec (away A d), (p : K) ∈ π R'' := by
    intro R'' hR''
    have hle : away A d ≤ R'' := (hB.spec_iff.1 hR'').2.1
    exact (MinimalExponents.mem_spanIn_singleton_iff (R := R'')).2 ⟨rp, hle hrA₀, hpr⟩
  have h1 : (1 : K) ∉ π R := fun h => hgn (isUnitIn_of_one_mem_radicalIn hgR (one_mem_radicalIn_of_one_mem_spanIn h))
  obtain ⟨s, hsA, hsU, α, ⟨T₀⟩, hsp0⟩ := LocalToricForm.exists_away_subalgebraToricChart_of_principal hB hE hW0 hpu hA₀ hRA₀ hgR rfl hpg htg h1 C
  obtain ⟨hA₁, hspec₁⟩ := hB.away_chart hA₀ hsA hsU.2.1
  set A₁ := away (away A d) s with hA₁def
  have hRA₁ : R ∈ spec A₁ := by rw [hspec₁]; exact ⟨hRA₀, hsU⟩
  have hloc₁ := (hB.spec_iff.1 hRA₁).2
  have hAA₁ : A ≤ A₁ := (AwayLocalization.le_away A d).trans (AwayLocalization.le_away _ s)
  have hwA₁ : w₂ / w₁ ∈ A₁ := AwayLocalization.le_away _ s hwA₀
  have hw'A₁ : (w₂ / w₁)⁻¹ ∈ A₁ := AwayLocalization.le_away _ s hw'A₀
  have hmem : ∀ a ∈ C.Q, unitMonomial C.e a ∈ A₁ := fun a ha => T₀.emem a ha
  have hαR : unitMonomial C.e α ∈ R := hloc₁.1 (hmem α T₀.αint.1)
  have hsp : spanIn R {g} = spanIn R {unitMonomial C.e α} := hsp0
  obtain ⟨u₁, hu₁, hgu⟩ : ∃ u₁ ∈ R, g = u₁ * unitMonomial C.e α := by
    have : g ∈ spanIn R {g} := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).2 ⟨1, R.one_mem, (one_mul g).symm⟩
    rw [hsp] at this; exact (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 this
  obtain ⟨u₂, hu₂, hαu⟩ : ∃ u₂ ∈ R, unitMonomial C.e α = u₂ * g := by
    have : unitMonomial C.e α ∈ spanIn R {unitMonomial C.e α} :=
      (MinimalExponents.mem_spanIn_singleton_iff (R := R)).2 ⟨1, R.one_mem, (one_mul _).symm⟩
    rw [← hsp] at this; exact (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 this
  have hg0 : g ≠ 0 := by
    intro h0; exact unitMonomial_ne_zero C.e α (by rw [hαu, h0, mul_zero])
  have hu12 : u₁ * u₂ = 1 := by
    have : g = (u₁ * u₂) * g := by rw [mul_assoc, ← hαu, ← hgu]
    exact mul_right_cancel₀ hg0 (this.symm.trans (one_mul g).symm)
  have huU : IsUnitIn R u₁ := ⟨hu₁, left_ne_zero_of_mul_eq_one hu12,
    by rw [inv_eq_of_mul_eq_one_right hu12]; exact hu₂⟩
  have hαn : ¬ IsUnitIn R (unitMonomial C.e α) := fun hU => hgn (by rw [hgu]; exact LogRegularLocus.isUnitIn_mul huU hU)
  have hT0 : T ≠ 0 := CubeVariety.ne_zero_of_transcendental htr
  set Tu : K'ˣ := Units.mk0 T hT0 with hTu
  have hTuv : (Tu : K') = T := rfl
  set v : Fin (C.r + 1) → ℤ := r • lastBasisVector C.r - extendByZero C.r (a₁ - a₂) with hv
  set A' := Algebra.adjoin k (((mapToExtensionField (K' := K') A₁ : Subalgebra k K') : Set K') ∪
    {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid C.Q v), f = unitMonomial (cubeMonomials C.e Tu) q}) with hA'def
  obtain ⟨-, ⟨T'⟩, hnorm⟩ := hToricBaseChange p κ red ee mt sb t ph hW0 K A₁ C.Q C.e α hpu hA₁ T₀ 1 K' (fun _ => Tu)
    (by rw [algebraicIndependent_unique_type_iff]; exact htr)
    (by
      have : (Set.range fun _ : Fin 1 => ((Tu : K'ˣ) : K')) = {T} := by
        ext x; simp [hTuv, eq_comm]
      rw [this, hadj])
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid C.Q v)) (isToric_saturation_adjoinLineMonoid T₀.toric T₀.αint hr (a₁ - a₂)) (fun q hq => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ (extendByZero_mem_adjoinLineMonoid hq))
    (isInterior_saturation_adjoinLineMonoid T₀.αint v) (cubeMonomials C.e Tu) rfl A' rfl
  have hA'eq := hnorm (adjoinLineMonoid C.Q v) (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _) (fun q hq => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.1 hq)
  rw [adjoin_line_eq_adjoin_unit_inv hmem hwA₁ hw'A₁ hwU.2.1 Tu v] at hA'eq
  have hukey : algebraMap K K' (w₂ / w₁) * unitMonomial (cubeMonomials C.e Tu) v = algebraMap K K' (m₂ / m₁) * T ^ r := by
    rw [hv, unitMonomial_cubeMonomials_sub_extendByZero, hTuv, unitMonomial_sub, hm₁e, hm₂e]
    have := unitMonomial_ne_zero C.e a₁; have := unitMonomial_ne_zero C.e a₂; have := hw₁.2.1
    have h1' : algebraMap K K' (unitMonomial C.e a₁) ≠ 0 := by simpa using unitMonomial_ne_zero C.e a₁
    have h2' : algebraMap K K' (unitMonomial C.e a₂) ≠ 0 := by simpa using unitMonomial_ne_zero C.e a₂
    have h3' : algebraMap K K' w₁ ≠ 0 := by simpa using hw₁.2.1
    simp only [map_div₀, map_mul]
    field_simp
  rw [hukey] at hA'eq
  have hN'R' : radiusTorsorChart A m₁ m₂ r T ≤ R' := (hB.spec_iff.1 hR').2.1
  have hRint := mem_of_isIntegral_of_mem_spec_normalization hR'
  have hA'R' : A' ≤ R' := by
    rw [hA'eq]
    refine CubeVariety.normalization_le (Algebra.adjoin_le ?_) hRint
    rintro x (hx | hx | hx)
    · obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hdom.1 (hloc₁.1 hz)
    · rw [hx]; exact hN'R' (le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inl rfl))))
    · rw [Set.mem_singleton_iff.1 hx]; exact hN'R' (le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr rfl))))
  have hNA' : radiusTorsorChart A m₁ m₂ r T ≤ A' := by
    rw [hA'eq]
    exact RadiusTorsor.normalization_mono (Algebra.adjoin_mono (Set.union_subset_union_left _
      (Subalgebra.map_mono hAA₁)))
  have hR'A' : R' ∈ spec A' := hB.mid hR' hNA' hA'R'
  have hmαR' : algebraMap K K' (unitMonomial C.e α) ∈ R' :=
    hA'R' (Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField (hmem α T₀.αint.1))))
  have hnon : unitMonomial (cubeMonomials C.e Tu) (Fin.append α 0) ∈ nonUnitsIn R' := by
    rw [← extendByZero_eq_append, unitMonomial_cubeMonomials_extendByZero]
    refine ⟨hmαR', fun hU => ?_⟩
    have hd : IsUnitIn (comapBase R') (unitMonomial C.e α) := ⟨hmαR', unitMonomial_ne_zero C.e α, by
      show algebraMap K K' (unitMonomial C.e α)⁻¹ ∈ R'; rw [map_inv₀]; exact hU.2.2⟩
    exact (hdom.2 ⟨hαR, hαn⟩).2 hd
  obtain ⟨C'', hC''⟩ := hG p κ red ee mt sb t ph hW0 K' (fun _ => ({unitMonomial (cubeMonomials C.e Tu) (Fin.append α 0)} : Set K')) A'
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid C.Q v)) (cubeMonomials C.e Tu) (Fin.append α 0) hpu T' (fun _ _ => rfl) R' hR'A' hnon
  have hx : unitMonomial (cubeMonomials C.e Tu) (Fin.append α 0) = algebraMap K K' (unitMonomial C.e α) := by
    rw [← extendByZero_eq_append, unitMonomial_cubeMonomials_extendByZero]
  intro m hmR hm0 hgm
  have hxm : ({unitMonomial (cubeMonomials C.e Tu) (Fin.append α 0)} : Set K') ⊆ radicalIn R' {m} := by
    rw [Set.singleton_subset_iff, hx, hαu, map_mul]
    obtain ⟨hgR', n, hn⟩ := hgm
    refine ⟨R'.mul_mem (hdom.1 hu₂) hgR', n, ?_⟩
    rw [mul_pow]
    obtain ⟨c, hc, hce⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := R')).1 hn
    exact (MinimalExponents.mem_spanIn_singleton_iff (R := R')).2 ⟨algebraMap K K' u₂ ^ n * c,
      R'.mul_mem (R'.pow_mem (hdom.1 hu₂) n) hc, by rw [hce, mul_assoc]⟩
  obtain ⟨a, ha, w, hw, hmw⟩ := C''.mono m hmR hm0 hxm
  obtain ⟨q, -, w', hw', hq⟩ := hC'' a ha
  refine ⟨w * w', LogRegularLocus.isUnitIn_mul hw hw', unitMonomial C.e (fun i => q (Fin.castAdd 1 i)),
    q (Fin.natAdd C.r 0), ?_⟩
  have hqa : unitMonomial (cubeMonomials C.e Tu) q = algebraMap K K' (unitMonomial C.e (fun i => q (Fin.castAdd 1 i))) *
      T ^ (q (Fin.natAdd C.r 0)) := by
    conv_lhs => rw [← Fin.append_castAdd_natAdd (f := q)]
    rw [unitMonomial_cubeMonomials_append, hTuv]
  change m = w * unitMonomial C''.e a at hmw
  rw [hmw, hq, hqa]; ring

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorMonomialFactorization
