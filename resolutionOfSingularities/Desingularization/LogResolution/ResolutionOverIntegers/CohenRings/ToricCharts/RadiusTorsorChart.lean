import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.CubeSubalgebraToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RadiusTorsorChartCoordinates
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RadiusTorsorChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (SubalgebraToricChart ExistsToricChartOfPrincipal ToricChartBaseChange)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CubeMonomialCharts
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ee mt : ℕ} {sb : Fin ee → Λ} {t : Fin mt → Λ} {ph : Λ →+* Λ}

theorem exists_toricChart_at_boundaryPoint (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hE : ExistsToricChartOfPrincipal Λ) {K : Type u} [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] {A R : Subalgebra Λ K} {g : K} (hpu : ¬ IsUnit (p : Λ)) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A)
    (hRA : R ∈ spec A) (hgR : g ∈ R) (hpg : (p : K) ∈ spanIn R {g}) (htg : ∀ i, algebraMap Λ K (t i) ∈ spanIn R {g})
    (C : LogCoordinates R (spanIn R {g})) (hgn : ¬ IsUnitIn R g) :
    ∃ A₁ : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₁ ∧ R ∈ spec A₁ ∧ A ≤ A₁ ∧ ∃ α : Fin C.r → ℤ,
      Nonempty (SubalgebraToricChart p A₁ C.Q C.e α) ∧ spanIn R {g} = spanIn R {unitMonomial C.e α} := by
  have hB : ChartAxioms Λ := haveI := hW.noeth; chartAxioms_of_isNoetherianRing Λ
  have hloc := (hB.spec_iff.1 hRA).2
  obtain ⟨r, hrR, hpr⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 hpg
  obtain ⟨a₁, ha₁, b₁, hb₁, hb₁U, hg1⟩ := hloc.2 g hgR
  obtain ⟨a₂, ha₂, b₂, hb₂, hb₂U, hr2⟩ := hloc.2 r hrR
  choose rt hrt hrte using fun i => (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 (htg i)
  choose ta hta tb htb htbU hrt2 using fun i => hloc.2 (rt i) (hrt i)
  have hD : (∏ i, tb i) ∈ A := prod_mem fun i _ => htb i
  have hDU : IsUnitIn R (∏ i, tb i) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CubeMonomialCharts.isUnitIn_prod htbU
  have hdA : b₁ * b₂ * ∏ i, tb i ∈ A := A.mul_mem (A.mul_mem hb₁ hb₂) hD
  have hdU : IsUnitIn R (b₁ * b₂ * ∏ i, tb i) := LogRegularLocus.isUnitIn_mul (LogRegularLocus.isUnitIn_mul hb₁U hb₂U) hDU
  set d := b₁ * b₂ * ∏ i, tb i with hd
  obtain ⟨hA₀, hspec₀⟩ := hB.away_chart hA hdA hdU.2.1
  have hgA₀ : g ∈ away A d := by
    rw [hg1]; exact div_mem_away ha₁ (A.mul_mem hb₂ hD) (mul_assoc _ _ _).symm hdU.2.1
  have hrA₀ : r ∈ away A d := by
    rw [hr2]; exact div_mem_away ha₂ (A.mul_mem hb₁ hD) (by rw [hd]; ring) hdU.2.1
  have htA₀ : ∀ i, rt i ∈ away A d := by
    intro i
    rw [hrt2 i]
    refine div_mem_away (hta i) (A.mul_mem (A.mul_mem hb₁ hb₂) (prod_mem fun j _ => htb j))
      (c := b₁ * b₂ * ∏ j ∈ Finset.univ.erase i, tb j) ?_ hdU.2.1
    rw [hd, ← Finset.mul_prod_erase Finset.univ tb (Finset.mem_univ i)]; ring
  have hRA₀ : R ∈ spec (away A d) := by rw [hspec₀]; exact ⟨hRA, hdU⟩
  let π : IdealSheaf Λ K := fun R'' => spanIn R'' {g}
  have hpπ : ∀ R'' ∈ spec (away A d), (p : K) ∈ π R'' := by
    intro R'' hR''
    have hle : away A d ≤ R'' := (hB.spec_iff.1 hR'').2.1
    exact (MinimalExponents.mem_spanIn_singleton_iff (R := R'')).2 ⟨r, hle hrA₀, hpr⟩
  have htπ : ∀ R'' ∈ spec (away A d), ∀ i, algebraMap Λ K (t i) ∈ π R'' := by
    intro R'' hR'' i
    have hle : away A d ≤ R'' := (hB.spec_iff.1 hR'').2.1
    exact (MinimalExponents.mem_spanIn_singleton_iff (R := R'')).2 ⟨rt i, hle (htA₀ i), hrte i⟩
  have h1 : (1 : K) ∉ π R := fun h => hgn (isUnitIn_of_one_mem_radicalIn hgR (one_mem_radicalIn_of_one_mem_spanIn h))
  obtain ⟨s, hsA, hsU, α, ⟨T, -⟩, hprin⟩ := hE p κ red ee mt sb t ph hW K π (away A d) R {g} hpu hA₀ hRA₀
    (Set.finite_singleton g) ⟨Set.singleton_subset_iff.2 hgA₀, fun _ _ => rfl⟩ hpπ htπ h1 ⟨g, rfl⟩ C
  obtain ⟨hA₁, hspec₁⟩ := hB.away_chart hA₀ hsA hsU.2.1
  have hRA₁ : R ∈ spec (away (away A d) s) := by rw [hspec₁]; exact ⟨hRA₀, hsU⟩
  exact ⟨_, hA₁, hRA₁, (AwayLocalization.le_away A d).trans (AwayLocalization.le_away _ s), α, ⟨T⟩, hprin R hRA₁⟩

theorem exists_toricChart_mem_spec_radiusTorsorChart (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hToricBaseChange : ToricChartBaseChange Λ) {K : Type u} [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] {A R A₁ : Subalgebra Λ K} {n : ℕ} {Q : AddSubmonoid (Fin n → ℤ)} {e : Fin n → Kˣ}
    {α : Fin n → ℤ} (hpu : ¬ IsUnit (p : Λ)) (hA₁ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₁) (Tc : SubalgebraToricChart p A₁ Q e α)
    (hRA₁ : R ∈ spec A₁) (hAA₁ : A ≤ A₁) {m₁ m₂ w₁ w₂ : K} {a₁ a₂ : Fin n → ℤ} (hm₁e : m₁ = w₁ * unitMonomial e a₁)
    (hm₂e : m₂ = w₂ * unitMonomial e a₂) (hw₁0 : w₁ ≠ 0) (hwA₁ : w₂ / w₁ ∈ A₁) (hw'A₁ : (w₂ / w₁)⁻¹ ∈ A₁)
    (hw0 : w₂ / w₁ ≠ 0) {r : ℕ} (hr : 0 < r)
    {K' : Type u} [Field K'] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K'] {T : K'} (Tu : K'ˣ)
    (hTu : (Tu : K') = T) (htr : Transcendental K T) (hadj : IntermediateField.adjoin K {T} = ⊤)
    {R' : Subalgebra Λ K'} (hR' : R' ∈ spec (radiusTorsorChart A m₁ m₂ r T)) (hdom : Dominates (comapBase R') R) :
    ∃ A' : Subalgebra Λ K', A' = Algebra.adjoin Λ (((mapToExtensionField (K' := K') A₁ : Subalgebra Λ K') : Set K') ∪
        {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid Q (r • lastBasisVector n - extendByZero n (a₁ - a₂))), f = unitMonomial (cubeMonomials e Tu) q}) ∧
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A' ∧
      Nonempty (SubalgebraToricChart p A' (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid Q (r • lastBasisVector n - extendByZero n (a₁ - a₂)))) (cubeMonomials e Tu) (Fin.append α 0)) ∧
      R' ∈ spec A' := by
  have hB : ChartAxioms Λ := haveI := hW.noeth; chartAxioms_of_isNoetherianRing Λ
  have : FaithfulSMul Λ K' := CubeExtension.faithfulSMul_extensionField (K := K)
  have hloc₁ := (hB.spec_iff.1 hRA₁).2
  have hmem : ∀ a ∈ Q, unitMonomial e a ∈ A₁ := fun a ha => Tc.emem a ha
  set v : Fin (n + 1) → ℤ := r • lastBasisVector n - extendByZero n (a₁ - a₂) with hv
  obtain ⟨hA'ch, ⟨T'⟩, hnorm⟩ := hToricBaseChange p κ red ee mt sb t ph hW K A₁ Q e α hpu hA₁ Tc 1 K' (fun _ => Tu)
    (by rw [algebraicIndependent_unique_type_iff, hTu]; exact htr)
    (by
      have : (Set.range fun _ : Fin 1 => ((Tu : K'ˣ) : K')) = {T} := by
        ext x; simp [hTu, eq_comm]
      rw [this, hadj])
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid Q v)) (isToric_saturation_adjoinLineMonoid Tc.toric Tc.αint hr (a₁ - a₂)) (fun q hq => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ (extendByZero_mem_adjoinLineMonoid hq))
    (isInterior_saturation_adjoinLineMonoid Tc.αint v) (cubeMonomials e Tu) rfl _ rfl
  refine ⟨_, rfl, hA'ch, ⟨T'⟩, ?_⟩
  have hA'eq := hnorm (adjoinLineMonoid Q v) (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _) (fun q hq => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.1 hq)
  rw [adjoin_line_eq_adjoin_unit_inv hmem hwA₁ hw'A₁ hw0 Tu v] at hA'eq
  have hukey : algebraMap K K' (w₂ / w₁) * unitMonomial (cubeMonomials e Tu) v = algebraMap K K' (m₂ / m₁) * T ^ r := by
    rw [hv, unitMonomial_cubeMonomials_sub_extendByZero, hTu, unitMonomial_sub, hm₁e, hm₂e]
    have := unitMonomial_ne_zero e a₁; have := unitMonomial_ne_zero e a₂
    have h1' : algebraMap K K' (unitMonomial e a₁) ≠ 0 := by simpa using unitMonomial_ne_zero e a₁
    have h2' : algebraMap K K' (unitMonomial e a₂) ≠ 0 := by simpa using unitMonomial_ne_zero e a₂
    have h3' : algebraMap K K' w₁ ≠ 0 := by simpa using hw₁0
    simp only [map_div₀, map_mul]
    field_simp
  rw [hukey] at hA'eq
  have hN'R' : radiusTorsorChart A m₁ m₂ r T ≤ R' := (hB.spec_iff.1 hR').2.1
  have hRint := mem_of_isIntegral_of_mem_spec_normalization hR'
  have hA'R' : Algebra.adjoin Λ (((mapToExtensionField (K' := K') A₁ : Subalgebra Λ K') : Set K') ∪
      {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid Q v), f = unitMonomial (cubeMonomials e Tu) q}) ≤ R' := by
    rw [hA'eq]
    refine CubeVariety.normalization_le (Algebra.adjoin_le ?_) hRint
    rintro x (hx | hx | hx)
    · obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hdom.1 (hloc₁.1 hz)
    · rw [hx]; exact hN'R' (le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inl rfl))))
    · rw [Set.mem_singleton_iff.1 hx]; exact hN'R' (le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr rfl))))
  have hNA' : radiusTorsorChart A m₁ m₂ r T ≤ Algebra.adjoin Λ (((mapToExtensionField (K' := K') A₁ : Subalgebra Λ K') : Set K') ∪
      {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid Q v), f = unitMonomial (cubeMonomials e Tu) q}) := by
    rw [hA'eq]
    exact RadiusTorsor.normalization_mono (Algebra.adjoin_mono (Set.union_subset_union_left _
      (Subalgebra.map_mono hAA₁)))
  exact hB.mid hR' hNA' hA'R'

theorem exists_toricChart_radiusTorsorChart_at_boundaryPoint (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ) {K : Type u} [Field K]
    [Algebra Λ K] [FaithfulSMul Λ K] {A R : Subalgebra Λ K} (hRA : R ∈ spec A) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) {g : K}
    (hpu : ¬ IsUnit (p : Λ)) (hgR : g ∈ R) (hpg : (p : K) ∈ spanIn R {g})
    (htg : ∀ i, algebraMap Λ K (t i) ∈ spanIn R {g}) (C : LogCoordinates R (spanIn R {g})) (hgn : ¬ IsUnitIn R g)
    {m₁ m₂ : K} (hm₁ : m₁ ∈ R) (hm₁0 : m₁ ≠ 0) (hm₁g : spanIn R {g} ⊆ radicalIn R {m₁})
    (hm₂ : m₂ ∈ R) (hm₂0 : m₂ ≠ 0) (hm₂g : spanIn R {g} ⊆ radicalIn R {m₂}) {r : ℕ} (hr : 0 < r)
    {K' : Type u} [Field K'] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K'] {T : K'} (Tu : K'ˣ)
    (hTu : (Tu : K') = T) (htr : Transcendental K T) (hadj : IntermediateField.adjoin K {T} = ⊤)
    {R' : Subalgebra Λ K'} (hR' : R' ∈ spec (radiusTorsorChart A m₁ m₂ r T)) (hdom : Dominates (comapBase R') R) :
    ∃ (A₁ : Subalgebra Λ K) (α : Fin C.r → ℤ) (u₁ : K) (v : Fin (C.r + 1) → ℤ) (A' : Subalgebra Λ K'),
      R ∈ spec A₁ ∧ Nonempty (SubalgebraToricChart p A₁ C.Q C.e α) ∧ IsUnitIn R u₁ ∧ g = u₁ * unitMonomial C.e α ∧
      A' = Algebra.adjoin Λ (((mapToExtensionField (K' := K') A₁ : Subalgebra Λ K') : Set K') ∪
        {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid C.Q v), f = unitMonomial (cubeMonomials C.e Tu) q}) ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A' ∧
      Nonempty (SubalgebraToricChart p A' (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid C.Q v)) (cubeMonomials C.e Tu) (Fin.append α 0)) ∧ R' ∈ spec A' := by
  have hB : ChartAxioms Λ := haveI := hW.noeth; chartAxioms_of_isNoetherianRing Λ
  have hloc := (hB.spec_iff.1 hRA).2
  obtain ⟨a₁, -, w₁, hw₁, hm₁e⟩ := C.mono m₁ hm₁ hm₁0 hm₁g
  obtain ⟨a₂, -, w₂, hw₂, hm₂e⟩ := C.mono m₂ hm₂ hm₂0 hm₂g
  change m₁ = w₁ * unitMonomial C.e a₁ at hm₁e
  change m₂ = w₂ * unitMonomial C.e a₂ at hm₂e
  have hwU : IsUnitIn R (w₂ / w₁) := isUnitIn_div hw₂ hw₁
  classical
  obtain ⟨d, hdA, hdU, hsub⟩ := exists_isUnitIn_subset_away hB hloc {w₂ / w₁, (w₂ / w₁)⁻¹} (by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    exacts [hwU.1, hwU.2.2])
  obtain ⟨hA₀, hspec₀⟩ := hB.away_chart hA hdA hdU.2.1
  have hRA₀ : R ∈ spec (away A d) := by rw [hspec₀]; exact ⟨hRA, hdU⟩
  obtain ⟨A₁, hA₁, hRA₁, hA₀A₁, α, ⟨Tc⟩, hsp⟩ := exists_toricChart_at_boundaryPoint hW hE hpu hA₀ hRA₀ hgR hpg htg C hgn
  have hAA₁ : A ≤ A₁ := (AwayLocalization.le_away A d).trans hA₀A₁
  obtain ⟨A', hA'def, hA'ch, hT', hR'A'⟩ := exists_toricChart_mem_spec_radiusTorsorChart hW hToricBaseChange hpu hA₁ Tc hRA₁ hAA₁ hm₁e hm₂e hw₁.2.1
    (hA₀A₁ (hsub (by simp))) (hA₀A₁ (hsub (by simp))) hwU.2.1 hr Tu hTu htr hadj hR' hdom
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
  exact ⟨A₁, α, u₁, _, A', hRA₁, ⟨Tc⟩, huU, hgu, hA'def, hA'ch, hT', hR'A'⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RadiusTorsorChart
